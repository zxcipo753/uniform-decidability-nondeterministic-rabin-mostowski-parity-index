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
                changes += old is not None and (old != mode or old == 'single')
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
# G is the smaller graph in waiting. P,Y,Z,S are the active components.
def check_phases(carry):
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
                    pre = {'G': (vb < alpha, v0 < alpha),
                           'W': ((vh if carry else vl) < alpha, v0 < alpha)}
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
                        elif beta is None:
                            if stop:
                                if carry and src == 'S':
                                    assert not reset and vl <= old
                                    dst = 'R'
                                    if vh >= alpha:
                                        covered.add('no_fresh_entry')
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
    expected = {'end', 'retired', 'start', 'drop', 'shadow'}
    if carry:
        expected.add('no_fresh_entry')
    assert covered == expected
    print("Rank transfers and edges (%d segments):" % (2 if carry else 3),
          total, len(graph))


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
        for _ in range(2 * (n + 1)):
            v = {(t, (0 if op == 2 else c + op), max(p, op))
                 for s, c, p in v for t in range(2) for op in range(3)
                 if f[2 * s + t] & (1 << op) and (op != 1 or c < n)}
        z = sharp(f)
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

    cases = 0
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
        mul.cache_clear()
    assert cases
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


def main():
    check_switches()
    check_soundness()
    check_guided_cycles()
    check_counted()
    check_phases(carry=True)
    check_phases(carry=False)
    check_stabilization()
    check_emissions()
    check_merge_example()
    print("PASS: finite checks only. The unbounded inductions are mathematical.")


if __name__ == "__main__":
    main()
