#!/usr/bin/env python3
"""Finite regression checks for the nested restart construction (Python 3.8+).

Uses only the standard library. The checks sample local invariants and small
automata. They neither implement the decider nor prove the unbounded results.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement

if not __debug__:
    raise SystemExit("Assertions must be enabled. Run without -O.")


def components(nodes, edges):
    """Strong components by two iterative depth-first passes."""
    f, r = defaultdict(list), defaultdict(list)
    for a, b in edges:
        f[a].append(b)
        r[b].append(a)
    seen, order = set(), []
    for a in nodes:
        stack = [(a, False)]
        while stack:
            u, done = stack.pop()
            if done:
                order.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u, True))
                stack.extend((v, False) for v in f[u])
    seen.clear()
    out = {}
    for a in reversed(order):
        if a in seen:
            continue
        stack = [a]
        while stack:
            u = stack.pop()
            if u not in seen:
                seen.add(u)
                out[u] = a
                stack.extend(r[u])
    return out


# Three types of event at a ceiling, plus neither. The count of disjoint
# complete pieces is computed independently by dynamic programming.
def check_switches():
    cases = 0
    for length in range(9):
        for word in product(range(4), repeat=length):
            mode, changes = None, 0
            last_mark = {}
            best = [0]
            for i, event in enumerate(word):
                old = mode
                if event == 3:
                    mode = 'single'
                elif event == 1:
                    mode = 'source'
                elif event == 2:
                    mode = 'target'
                elif mode in (None, 'single'):
                    mode = 'target'
                tick = old is not None and (old != mode or old == 'single')
                changes += tick
                if old is None or tick:
                    # Equal paired states would have the same event type.
                    # Check the half-open interval, excluding the new mark.
                    if event in last_mark:
                        hits = 0
                        for symbol in word[last_mark[event]:i]:
                            hits |= symbol
                        assert hits == 3
                    last_mark[event] = i
                count = best[-1]
                mask = 0
                for k in range(i, -1, -1):
                    mask |= word[k]
                    if mask == 3:
                        count = max(count, best[k] + 1)
                best.append(count)
            assert changes <= 3 * best[-1] + 2
            cases += 1
    print("Disjoint intervals and greedy changes:", cases)


# Explicit automaton at a small cap. T represents M(h,d), with b fixed.
# None means fresh. In a split the control is (ticks, active summand, substate).
# In a loop it is (ticks, body substate). The finite control of a dead leaf
# cannot move again without a tick or an ancestor restart.
def monitor_graph(h, b, d, cap):
    @lru_cache(None)
    def moves(a, j, state, p):
        if a < 0 or j < b or p > a:
            return frozenset()
        result = set()
        if j % 2 or a % 2 == 0:
            if j % 2 or p == a:
                result.add((j, None))
            aa, jj = (a, j - 1) if j % 2 else (a - 1, j)
            c, s = (0, None) if state is None else state
            for tick in range(2):
                if c + tick <= cap:
                    for e, z in moves(aa, jj, None if tick else s, p):
                        result.add((e, (c + tick, z)))
        else:
            c, mode, s = (0, -1, None) if state is None else state
            for tick in range(2):
                if c + tick > cap:
                    continue
                for m in range(3):
                    if not tick and mode not in (-1, m):
                        continue
                    if m == 2:
                        if tick or mode == -1:
                            result.add((b, (c + tick, m, None)))
                        continue
                    aa, jj = (a - 1, j) if m == 0 else (a, j - 1)
                    for e, z in moves(aa, jj, None if tick else s, p):
                        result.add((e, (c + tick, m, z)))
        return frozenset(result)

    todo, seen, edges = [None], {None}, []
    while todo:
        s = todo.pop()
        for p in range(h + 1):
            for e, z in moves(h, d, s, p):
                assert b <= e <= d
                edges.append((s, z, p, e))
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
    moves.cache_clear()
    return seen, edges


def check_soundness():
    graphs = states = arcs = 0
    for h, b, d, n in product(range(5), (1, 2), range(1, 5), range(2)):
        if b > d:
            continue
        nodes, edges = monitor_graph(h, b, d, n)
        graphs += 1
        states += len(nodes)
        arcs += len(edges)
        # A counterexample lasso exists iff one restricted strong component
        # has internal edges realizing both offending maxima.
        for pmax in range(1, h + 1, 2):
            for emax in range(2, d + 1, 2):
                small = [e for e in edges if e[2] <= pmax and e[3] <= emax]
                tag = components(nodes, ((x, y) for x, y, _, _ in small))
                ptag, etag = set(), set()
                for x, y, p, e in small:
                    if tag[x] != tag[y]:
                        continue
                    if p == pmax:
                        ptag.add(tag[x])
                    if e == emax:
                        etag.add(tag[x])
                assert not (ptag & etag), (h, b, d, n, pmax, emax)
    print("Monitor soundness (graphs, states, edges):", graphs, states, arcs)


def check_counted():
    total = 0
    for n in range(17):
        for m in range(n + 2):
            retained = set()
            for k in range(n + 1):
                if m > k + 1:
                    continue
                new = min(k, m)
                retained.add(new)
                if new != k:
                    assert new == m and m < k
                assert m <= new + 1
                for real in range(k, n + 1):
                    assert new <= real
                    if real < n:
                        assert m <= new + 1 <= real + 1 <= n
                    if m == n + 1:
                        assert new == real == n
                total += 1
            assert retained <= {m - 1, m}
    print("Counted-restart arrivals:", total)


# For two segments the secondary body can continue in waiting (R).
# For three segments either survivor transfers to the waiting body (W).
# With shared=True, G (waiting) and Z (active) are the same smaller graph.
# With shared=False, the two-segment comparison uses a fresh W for Z.
def check_phases(carry, shared=False):
    assert not shared or carry
    alpha = 4
    # The largest value stands for infinity. Equal coordinates are allowed.
    rank = [tuple(reversed(p)) for p in
            combinations_with_replacement(range(alpha + 2), 4 if carry else 5)]
    graph, nodes, switches = set(), set(), set()
    covered = set()
    total = 0
    for width in (1, 2):
        # Distinguish the actual arrival, and only retain the three tests on
        # the other position. Include domains of size less than width.
        for old in [None] + list(range(alpha)):
            others = {None} if width == 1 else {None} | {(q[1], q[2]) for q in rank}
            for other, r in product(others, rank):
                v0, vb, vh, vl = r[0], r[1], r[2], r[-1]
                vu = r[3]  # The S guarantee is at L_w for two segments.
                vals = [(vb, vh)] + ([] if other is None else [other])
                full = len(vals) == width
                good = full and max(x for x, _ in vals) < alpha
                drop = old is not None and full and max(x for x, _ in vals) < old
                stop = old is not None and full and min(x for _, x in vals) > old
                assert not (drop and stop)
                if old is None or stop or drop:
                    start = good
                    beta = max(x for x, _ in vals) if good else None
                else:
                    start = False
                    beta = old
                if drop:
                    assert beta < old
                if beta is None:
                    assert sum(x < alpha for x, _ in vals) < width
                else:
                    assert sum(x < beta for x, _ in vals) < width
                    assert sum(y > beta for _, y in vals) < width
                if v0 < alpha:
                    if start:
                        assert vb <= beta
                    elif beta is None:
                        assert vb < alpha
                    elif vh > beta:
                        assert vb < alpha
                    else:
                        assert vh <= beta
                # For each preceding component test both kinds of arrival
                # using only its numerical contract on the chosen edge.
                if old is None:
                    pre = {'G': (vb < alpha, v0 < alpha)}
                    if not shared:
                        pre['W'] = ((vh if carry else vl) < alpha, v0 < alpha)
                    if carry:
                        pre['R'] = (vl < alpha, v0 < alpha)
                else:
                    pre = {'P': (vh <= old, v0 < old),
                           'Y': (vb < old, v0 < old),
                           'Z': (vb < alpha, v0 < alpha),
                           'S': (vu <= old, v0 < old)}
                for src, pair in pre.items():
                    for reset, permit in enumerate(pair):
                        if not permit:
                            continue
                        assert vl < alpha and (not reset or v0 < alpha)
                        if stop:
                            assert src in ('S', 'Z')
                            assert src != 'S' or not reset
                            covered.add('end')
                        if start:
                            assert vb <= beta
                            dst = 'P'
                            covered.add('drop' if drop else 'start')
                            if stop:
                                assert old < beta
                                covered.add('reactivated')
                        elif beta is None:
                            if stop:
                                if carry and src == 'S':
                                    assert not reset and vl <= old
                                    dst = 'R'
                                    if vh >= alpha:
                                        covered.add('no_fresh_entry')
                                elif shared:
                                    # The old Z edge lands in G. It continues
                                    # in the same graph even if v0 >= alpha.
                                    assert src == 'Z' and vb < alpha
                                    dst = 'G'
                                    covered.add('shared_restart' if reset else 'shared_ordinary')
                                    if v0 >= alpha:
                                        assert not reset
                                        covered.add('shared_no_fresh_entry')
                                else:
                                    assert (vb if carry else vu) < alpha
                                    dst = 'W'
                                covered.add('retired')
                            elif reset or src == 'G':
                                assert vb < alpha
                                assert not reset or v0 < alpha
                                dst = 'G'
                            else:
                                assert src in ('W', 'R')
                                dst = src
                        elif src == 'Z':
                            if vh > beta:
                                assert vb < alpha
                                dst = 'Z'
                            else:
                                assert vh <= beta
                                dst = 'S'
                                covered.add('shadow')
                        elif reset or src == 'Y':
                            assert vb < beta and (not reset or v0 < beta)
                            dst = 'Y'
                        else:
                            dst = src
                        a, b = (old, src), (beta, dst)
                        nodes.update((a, b))
                        graph.add((a, b))
                        if a != b or start or stop or drop:
                            switches.add((a, b))
                        total += 1
    cc = components(nodes, graph)
    assert all(cc[a] != cc[b] for a, b in switches)
    expected = {'end', 'retired', 'start', 'drop', 'shadow', 'reactivated'}
    if shared:
        expected.update({'shared_ordinary', 'shared_restart', 'shared_no_fresh_entry'})
        assert all(label != 'W' for _, label in nodes)
    if carry:
        expected.add('no_fresh_entry')
    assert covered == expected
    variant = '2 segments, shared graph' if shared else ('2 segments' if carry else '3 segments')
    print("Rank transfers and edges (%s):" % variant, total, len(graph))


# Profiles of a counter are 0 = idle, 1 = increment, 2 = reset.
# Use all matrices on two states with arbitrary subsets of these profiles.
def check_stabilization():
    mul = [[0] * 8 for _ in range(8)]
    for a, b in product(range(8), repeat=2):
        for i, j in product(range(3), repeat=2):
            if a & (1 << i) and b & (1 << j):
                mul[a][b] |= 1 << max(i, j)

    def times(x, y):
        a, b, c, d = x
        i, j, k, l = y
        return (mul[a][i] | mul[b][k], mul[a][j] | mul[b][l],
                mul[c][i] | mul[d][k], mul[c][j] | mul[d][l])

    def sharp(f):
        diag = (f[0] & 5, 0, 0, f[3] & 5)
        return times(times(f, diag), f)

    matrices = list(product(range(8), repeat=4))
    idem = [x for x in matrices if times(x, x) == x]
    stable = {x for x in idem if x == sharp(x)}
    for f in idem:
        z = sharp(f)
        assert all(a & b == a for a, b in zip(z, f))
        assert times(z, z) == times(f, z) == times(z, f) == z
        if f != z:
            # The right ideal shrinks. Together with z in fMf this certifies
            # strict two-sided ideal descent by the size argument in the text.
            assert not any(times(z, m) == f for m in matrices)
    # Saturate by elementary left/right edge multiplications with sparse
    # generators. Only the resulting components are checked for mixed stability.
    gen = [m for m in matrices if sum(bool(x) for x in m) <= 2]
    edges = ((m, target) for m in matrices for a in gen
             for target in (times(m, a), times(a, m)))
    cc = components(matrices, edges)
    assert {cc[f] for f in stable}.isdisjoint({cc[f] for f in idem if f not in stable})
    # Every sufficiently long path below a small cap across identical
    # idempotent matrices must be represented by the shortened summary.
    # Here a reset is a single atomic operation and priorities are omitted.
    checks = 0
    for f, n, start in product(idem, range(3), (0, 1)):
        v = {(start, 0, 0)}
        threshold = 2 * (n + 1)
        z = sharp(f)
        for length in range(1, threshold + 3):
            v = {(t, (0 if op == 2 else c + op), max(p, op))
                 for s, c, p in v for t in range(2) for op in range(3)
                 if f[2 * s + t] & (1 << op) and (op != 1 or c < n)}
            if length in (threshold, threshold + 2):
                for t, c, p in v:
                    assert z[2 * start + t] & (1 << p)
                    checks += 1
    print("Matrices, idempotents, stable idempotents, path profiles:",
          len(matrices), len(idem), len(stable), checks)


def check_emissions():
    """Test entrywise inclusion and ideal descent with priorities present."""
    # Edges are (source, destination, priority code, counter operation).
    # Zero priority code denotes the empty path. Use small generated monoids
    # so all two-sided ideals can be computed without sparse generators.
    unit = frozenset([(0, 0, 0, 0), (1, 1, 0, 0)])
    swap = frozenset([(0, 1, 1, 0), (1, 0, 1, 0)])
    inc = frozenset([(0, 0, 2, 1), (1, 1, 1, 0)])
    reset = frozenset([(0, 0, 1, 0), (1, 1, 1, 2)])
    branch = frozenset([(0, 0, 1, 0), (0, 1, 2, 1), (1, 1, 1, 0)])

    @lru_cache(None)
    def mul(x, y):
        return frozenset((s, t, max(p, q), max(a, b))
                         for s, i, p, a in x for j, t, q, b in y if i == j)

    def sharp(f):
        good = frozenset(e for e in f if e[0] == e[1] and e[3] != 1)
        return mul(mul(f, good), f)

    cases = returns = absorptions = 0
    for generators in ((swap, inc, reset), (inc, reset, branch), (swap, inc, branch)):
        monoid = {unit, *generators}
        while True:
            more = {mul(x, y) for x, y in product(monoid, repeat=2)}
            more.update(sharp(x) for x in monoid if mul(x, x) == x)
            if more <= monoid:
                break
            monoid |= more
        ideals = {x: frozenset(mul(p, b) for p in {mul(a, x) for a in monoid}
                               for b in monoid) for x in monoid}
        stable = {}
        for f in monoid:
            if mul(f, f) != f:
                continue
            g = sharp(f)
            assert stable.setdefault(ideals[f], g == f) == (g == f)
            if f == g:
                continue
            assert g <= f and ideals[g] < ideals[f]
            for u, v in product(monoid, repeat=2):
                x = mul(mul(u, f), v)
                if ideals[x] == ideals[f]:
                    y = mul(mul(u, g), v)
                    assert y <= x and ideals[y] < ideals[x]
                    cases += 1
        # Two members of a class without idempotents cannot have
        # their product in that same class.
        for x, y in product(monoid, repeat=2):
            if ideals[x] not in stable and ideals[x] == ideals[y]:
                assert ideals[mul(x, y)] != ideals[x]
        # Recover a whole intervening product from its pending product
        # and its first block. Enumerate all continuations, including 1.
        for x, a in product(monoid, repeat=2):
            if ideals[x] != ideals[a]:
                continue
            options = {mul(a, z) for z in monoid}
            possible = {f for f in options if ideals[f] == ideals[x] and mul(x, f) == x}
            assert len(possible) <= 1
            if possible:
                f, = possible
                assert mul(f, f) == f
                returns += 1
        # A cut placed inside a factor has an outside context on
        # each side. Test both cancellations in the generated monoid.
        for f in monoid:
            if mul(f, f) != f or sharp(f) != f:
                continue
            good = frozenset(e for e in f if e[0] == e[1] and e[3] != 1)
            left, right = set(), set()
            for a in monoid:
                if ideals[a] != ideals[f]:
                    continue
                for t in monoid:
                    p, q = mul(t, a), mul(a, t)
                    if ideals[p] == ideals[f] and mul(p, f) == p:
                        assert mul(a, f) == a
                        left.add(a)
                    if ideals[q] == ideals[f] and mul(f, q) == q:
                        assert mul(f, a) == a
                        right.add(a)
            for a, b in product(left, right):
                assert mul(mul(a, f), b) == mul(mul(a, good), b)
                absorptions += 1
        mul.cache_clear()
    assert cases and returns and absorptions
    print("Stable products at interior cuts:", absorptions)
    print("Unique return products:", returns)
    print("Emissions in generated profile monoids:", cases)


def check_merge_example():
    # Restricted histories of a Defender policy. A turn X -> D_0 chooses
    # a chain requiring n more increments before the next restart.
    for n in (1, 2, 3, 8, 32):
        def next_moves(q, c):
            if q == "X":
                return [("X", c, False), ("Y" if c == 0 else 0, c, False)]
            if q == "Y" or q == n:
                return [("Z", 0, True)]
            if q == "Z":
                return [("X", c + 1, False)]
            return [(q + 1, c + 1, False)]

        root = ("X", 0)
        edges, seen, todo = [], {root}, [root]
        while todo:
            x = todo.pop()
            for t, d, reset in next_moves(*x):
                if d > n:
                    continue
                y = (t, d)
                edges.append((x, y, reset))
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        cc = components(seen, ((a, b) for a, b, _ in edges))
        assert not any(cc[a] == cc[b] and reset for a, b, reset in edges)
        low = {q: min(c for s, c in seen if q == s) for q, _ in seen}
        projected = [(x[0], y[0], reset) for x, y, reset in edges if x[1] == low[x[0]]]
        cc = components(low, ((a, b) for a, b, _ in projected))
        assert any(cc[a] == cc[b] and reset for a, b, reset in projected)
        assert {('X', 'Y', False), ('Y', 'Z', True), ('Z', 'X', False)} <= set(projected)
    print("Spurious restart after minimum-count merging: 5 caps checked")


def check_voluntary_ticks():
    """Follow the policy for R_2(C(R_1(empty))) and its minimum-count replies."""
    # Reply lists are independent of the tick flag. None is a terminal
    # Defender win. Only the policy below consults the flag.
    actions = {"X": ("wait", "request"), "Y": ("restart",), "Z": ("return",)}
    replies = {"wait": ("X",), "request": ("Y", None),
               "restart": ("Z",), "return": ("X", None)}

    def reply(c, action, tick):
        if action == "request" and c + tick > 0:
            return None
        if action == "return" and not tick:
            return None
        return replies[action][0]

    for cap in range(1, 65):
        # Track whether the outer restart has occurred, even after a return.
        pending = [("X", 0, False)]
        seen = set(pending)
        while pending:
            x, c, restarted = pending.pop()
            for action in actions[x]:
                outer = action == "restart"
                for tick in ((0,) if outer or c == cap else (0, 1)):
                    y = reply(c, action, tick)
                    assert y in replies[action]
                    if y is None:
                        continue
                    assert not (outer and restarted)
                    dest = (y, 0 if outer else c + tick, restarted or outer)
                    if dest not in seen:
                        seen.add(dest)
                        pending.append(dest)
        assert seen == ({("X", c, False) for c in range(cap + 1)}
                        | {("X", c, True) for c in range(1, cap + 1)}
                        | {("Y", 0, False), ("Z", 0, True)})
        # Unticked waiting realizes (X,0) at every depth. At Y and Z all
        # histories have count zero. Borrow only the reply, never the count.
        assert reply(0, "wait", 0) == "X"
        for start in (0, 1):
            x, c = "X", start
            for action, tick in (("request", 0), ("restart", 0), ("return", 1)):
                assert action in actions[x] and c + tick <= cap
                x = reply(0, action, tick)
                c = 0 if action == "restart" else c + tick
            assert (x, c) == ("X", 1)
    print("Voluntary ticks and the projected restart cycle: caps 1 through 64")


def check_guided_cycles():
    """Exercise the prescribed online choices on simple paired cycles."""
    def advance(h, b, d, control, p, t):
        assert 0 <= p <= h and b <= t <= d
        if d % 2 or h % 2 == 0:
            if (d % 2 and t == d) or (d % 2 == 0 and p == h):
                return d, None
            if d % 2:
                return advance(h, b, d - 1, control, p, t)
            return advance(h - 1, b, d, control, p, t)
        c, old, sub = (0, None, None) if control is None else control
        if p == h and t == d:
            mode = 2
        elif p == h:
            mode = 1
        elif t == d:
            mode = 0
        else:
            mode = old if old in (0, 1) else 0
        if old is not None and (mode != old or mode == 2):
            c += 1
            sub = None
        assert c <= cap
        if mode == 2:
            return b, (c, mode, None)
        x, y = (h - 1, d) if mode == 0 else (h, d - 1)
        e, nxt = advance(x, b, y, sub, p, t)
        return e, (c, mode, nxt)

    total = 0
    for b, d in ((1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4)):
        letters = list(product(range(5), range(b, d + 1)))
        for period in range(1, 4):
            # Take the phase as the paired state. Within one invocation
            # no marked phase can recur on these accepting cycles.
            cap = period - 1
            for word in product(letters, repeat=period):
                if any(max(coordinate) % 2 for coordinate in zip(*word)):
                    continue
                history, outputs, s, i = {}, [], None, 0
                while (i, s) not in history:
                    history[i, s] = len(outputs)
                    e, s = advance(4, b, d, s, *word[i])
                    outputs.append(e)
                    i = (i + 1) % period
                assert max(outputs[history[i, s]:]) % 2 == 0
                total += 1
    print("Guided paired cycles:", total)


def check_cost_pieces():
    """For one coordinate use extremal increment strings at unit block cost."""
    checks = 0
    for r in range(1, 24):
        previous = 1 + r * (r - 1) // 2
        limit = previous + r
        assert limit <= 2 ** r and 1 + limit <= 3 ** r
        # An extremal piece has no reset, or has the allowed initial
        # increments and a suffix attaining the previous cost bound.
        ordinary = ("I" * r, "I" * r + "R" + "I" * previous)
        for first, length, last in product(("I", "IRI"), range(6), ordinary):
            for middle in ("", ordinary[1]):
                word = first + middle * length + last
                lengths = [len(x) for x in word.split("R")]
                assert lengths[0] <= r + 1 and max(lengths) <= limit
                checks += 1
    print("Reset-free stretches across stable pieces:", checks)


def check_guard():
    """Compare the priority bands with the logical guard on short periods."""
    count = 0
    events = tuple(product(range(3), (False, True), (1, 2, 3)))
    for stable in product((False, True), repeat=3):
        for length in range(1, 4):
            for period in product(events, repeat=length):
                j = max(i for i, _, _ in period)
                success = any(hit for i, hit, _ in period if i == j)
                rejects = max(code for _, _, code in period) % 2 == 0
                expected = stable[j] and (success or rejects)
                memory = [0] * 3
                # After the first period, every recurrent stage has cleared.
                for _ in range(2):
                    peak = 0
                    for i, hit, code in period:
                        memory = [max(v, code) for v in memory]
                        offset = (4 if hit else memory[i]) if stable[i] else 1
                        peak = max(peak, 6 * i + offset)
                        memory[:i+1] = [0] * (i+1)
                assert (peak % 2 == 0) == expected
                count += 1
    print("Guarded priority periods:", count)


def threshold_components(u, edges, heights, infinity):
    """Component tests at the supplied heights, with isolated excluded vertices."""
    tags = {h: components(range(len(u)), [(x, y) for x, y in edges
                                          if max(u[x], u[y]) <= h]) for h in heights}
    barrier = {(x, y): min((h for h in heights if max(u[x], u[y]) <= h
                            and tags[h][x] == tags[h][y]), default=infinity)
               for x, y in edges}
    return tags, barrier


def check_threshold_gap():
    """Büchi winning sets for the four-state example, with both children required."""
    a, b, x, y = range(4)
    u = (1, 5, 0, 2)
    rows = ((b, b), (x, x), (x, y), (x, x))
    edges = {(v, w) for v, row in enumerate(rows) for w in row}
    odd = sorted({p for p in u if p % 2})
    infinity = float("inf")
    levels = odd + [infinity]
    states = {(v, r) for v, p in enumerate(u) for r in levels if p < r}
    accepting = {(v, min(r for r in levels if p < r))
                 for v, p in enumerate(u) if p % 2 == 0}

    def winning(barrier):
        # Choose a legal threshold for each child before the branch is chosen.
        def pre(target):
            return {(v, r) for v, r in states
                    if all(any((w, t) in target and t <= max(r, barrier[v, w])
                               for t in levels) for w in rows[v])}

        # Greatest fixed point of reaching an accepting state with a
        # successor row in the previous approximation.
        region = states
        while True:
            reach = accepting & pre(region)
            while True:
                more = reach | pre(reach)
                if more == reach:
                    break
                reach = more
            if reach == region:
                return region
            assert reach < region
            region = reach

    # The negative control changes only the minimum, keeping the same levels.
    _, restricted = threshold_components(u, edges, odd, infinity)
    _, broad = threshold_components(u, edges, range(1, max(u) + 1, 2), infinity)
    assert restricted[x, y] == 5 and broad[x, y] == 3
    good, bad = winning(restricted), winning(broad)
    assert (a, infinity) in good and good == states and len(good) == 8
    assert not bad
    print("Four-state threshold example (winning states, restricted and broad):",
          len(good), len(bad))


def check_split():
    """Compare SCC tests with walks in binary graphs and audit the thresholds.

    There are two ordinary vertices, each with a binary row and an optional
    exit row to a permanent good sink. All vertices may be starting points.
    The exit rows cannot occur on returning walks. The threshold check
    deliberately ignores sibling obligations when looking for a bad branch.
    """
    count = [0, 0, 0, 0]
    co = [0, 0]
    for row in product(tuple(product(range(3), repeat=2)), repeat=2):
        edges = [(x, y) for x in range(2) for y in row[x] if y != 2]
        for u in product(range(4), repeat=2):
            odd = sorted({c for c in u if c % 2})
            infinity = 4
            thresholds = odd + [infinity]
            tags, barrier = threshold_components(u, edges, odd, infinity)
            states = [(x, r) for x in range(2) for r in thresholds if r > u[x]]
            marks = {(x, min(r for r in thresholds if r > u[x]))
                     for x in range(2) if u[x] % 2 == 0}
            lifts = [((x, r), (y, t)) for x, r in states for y, t in states
                     if (x, y) in barrier and t <= max(r, barrier[x, y])]
            for h in odd:
                small = [(a, b) for a, b in lifts if max(u[a[0]], u[b[0]]) <= h]
                cc = components(states, small)
                cyclic = {cc[a] for a, b in small if cc[a] == cc[b]}
                assert not (cyclic & {cc[a] for a in marks}
                            & {cc[a] for a in states if u[a[0]] == h})

            for p in product(range(3), repeat=2):
                # First implementation: close paths under single-edge
                # extensions, retaining both maxima and the first direction.
                walks = defaultdict(set)
                for x, direction in product(range(2), repeat=2):
                    todo = [(row[x][direction], p[x], u[x])]
                    seen = set()
                    while todo:
                        y, a, b = todo.pop()
                        if y == 2 or (y, a, b) in seen:
                            continue
                        seen.add((y, a, b))
                        if x == y:
                            walks[x, direction].add((a, b))
                        todo.extend((z, max(a, p[y]), max(b, u[y])) for z in row[y])
                bad = any(a % 2 == 0 and b % 2 for w in walks.values() for a, b in w)
                split = any(a % 2 == 0 and b <= h and h % 2
                            for x, d in product(range(2), repeat=2)
                            for a, b in walks[x, d] for _, h in walks[x, 1-d])
                # Second implementation: two nested component tests. Only
                # the continuing child is subject to the positive ceiling.
                first = second = False
                for h, a in product(odd, (0, 2)):
                    small = [(x, y) for x, y in edges
                             if max(p[x], p[y]) <= a and max(u[x], u[y]) <= h]
                    cc = components(range(2), small)
                    for x, y in small:
                        if cc[x] != cc[y] or not any(cc[z] == cc[x] and p[z] == a
                                                   for z in range(2)):
                            continue
                        if any(cc[z] == cc[x] and u[z] == h for z in range(2)):
                            first = True
                        if (all(z != 2 and tags[h][x] == tags[h][z] for z in row[x])
                                and any(tags[h][x] == tags[h][z] and u[z] == h
                                        for z in range(2))):
                            second = True
                assert (first, second) == (bad, split)
                count[2 * first + second] += 1

                # Co-Buchi: the two loops can use the same direction.
                loops = [walks[x, 0] | walks[x, 1] for x in range(2)]
                nested = any(a % 2 == 0 and c <= a and d % 2 for w in loops
                             for a, _ in w for c, d in w)
                forbidden = False
                for e in (0, 2):
                    vertices = [x for x in range(2) if p[x] <= e]
                    cc = components(vertices, [(x, y) for x, y in edges
                                               if x in vertices and y in vertices])
                    for z in vertices:
                        if p[z] != e:
                            continue
                        group = [x for x in vertices if cc[x] == cc[z]]
                        for h in odd:
                            sub = [(x, y) for x, y in edges if x in group and y in group
                                   and max(u[x], u[y]) <= h]
                            low = components(group, sub)
                            if any(u[x] == h and low[x] == low[y] for x, y in sub):
                                forbidden = True
                assert nested == forbidden
                co[int(forbidden)] += 1
    assert all(count) and all(co)
    print("Co-Buchi tests (allowed, forbidden):", *co)
    print("Walk and component tests (neither, split, containment, both):", *count)


def check_transmission():
    """Check the two row choices against all admissible old child values."""
    tests = 0
    levels = (1, 3, 5, 7)  # 7 stands for infinity
    for u in range(6):
        least = min(t for t in levels if t > u)
        for r, upper in product(levels, repeat=2):
            if not u < r <= upper:
                continue
            mark = u % 2 == 0 and r == least
            chosen = least if mark else upper
            assert r <= chosen <= upper
            for barriers in product(levels, repeat=3):
                new = tuple(max(chosen, b) for b in barriers)
                old = tuple(max(r, b) for b in barriers)
                for children in product(levels, repeat=3):
                    if all(a <= b for a, b in zip(children, old)):
                        assert all(a <= b for a, b in zip(children, new))
                        tests += 1
    print("Bound transmissions on three-child rows:", tests)


def check_intervals():
    """Compare the component recursion with unrestricted cyclic vertex sets.

    The second test enumerates subsets and checks reachability by path
    extension. These are finite pattern tests, not a search over separators.
    """
    totals = [0, 0]
    def exercise(rows, p, u, diagonal=False):
        n = len(rows)
        whole = frozenset(range(n))
        edges = {(x, y) for x, row in enumerate(rows) for y in row}

        @lru_cache(None)
        def families(S, sign, brute):
            colour = (p, u)[sign]
            selected = set()
            if brute:
                for mask in range(1, 1 << n):
                    A = frozenset(x for x in whole if (mask >> x) & 1)
                    if not A <= S or max(colour[x] for x in A) % 2 != sign:
                        continue
                    reach = {x: set(rows[x]) & A for x in A}
                    for _ in range(len(A)):
                        reach = {x: ys.union(*(reach[y] for y in ys))
                                 for x, ys in reach.items()}
                    if all(ys == A for ys in reach.values()):
                        selected.add(A)
            else:
                for h in set(colour):
                    if h % 2 != sign:
                        continue
                    V = {x for x in S if colour[x] <= h}
                    same = components(V, [(x, y) for x, y in edges if x in V and y in V])
                    for x in V:
                        if colour[x] == h:
                            A = frozenset(y for y in V if same[x] == same[y])
                            if len(A) > 1 or (x, x) in edges:
                                selected.add(A)
            return selected

        @lru_cache(None)
        def bad(i, t, S, brute):
            if t < i:
                return True
            if t % 2:
                return any(bad(i, t - 1, A, brute) for A in families(S, 0, brute))
            if t == i:
                return bool(families(S, 1, brute))
            for C in families(S, 1, brute):
                for A in families(C, 0, brute):
                    if brute:
                        split = any(y in A and z in C for x in A
                                    for y, z in (rows[x], rows[x][::-1]))
                    else:
                        split = any(set(rows[x]) <= C and set(rows[x]) & A for x in A)
                    if split and bad(i, t - 2, A, brute):
                        return True
            return False

        for i in (0, 1):
            prev = True
            for t in range(i, n + 2):
                verdict = bad(i, t, whole, False)
                assert verdict == bad(i, t, whole, True)
                assert prev or not verdict
                if diagonal:
                    # Odd bottom needs only a positive cycle at level one.
                    assert verdict == (t + 1 - 2 * i < n), (n, i, t, verdict)
                totals[int(verdict)] += 1
                prev = verdict
        families.cache_clear()
        bad.cache_clear()

    for rows in product(tuple(combinations_with_replacement(range(3), 2)), repeat=3):
        for p in ((0, 1, 2), (1, 0, 3), (2, 3, 0)):
            for u in ((0, 1, 3), (1, 2, 3), (3, 1, 0), p):
                exercise(rows, p, u)
    # A common split at zero, with a chain of nested alternating maxima.
    for n in range(2, 8):
        rows = [(0, 1)] + [(x - 1, min(n - 1, x + 1)) for x in range(1, n)]
        exercise(rows, tuple(range(n)), tuple(range(n)), True)
    assert all(totals)
    print("Interval pattern tests (absent, present):", *totals)


def main():
    check_switches()
    check_soundness()
    check_guided_cycles()
    check_counted()
    check_phases(carry=True, shared=True)
    check_phases(carry=True)
    check_phases(carry=False)
    check_stabilization()
    check_emissions()
    check_merge_example()
    check_voluntary_ticks()
    check_cost_pieces()
    check_guard()
    check_split()
    check_threshold_gap()
    check_transmission()
    check_intervals()
    print("PASS: finite checks only. The unbounded inductions are mathematical.")


if __name__ == "__main__":
    main()
