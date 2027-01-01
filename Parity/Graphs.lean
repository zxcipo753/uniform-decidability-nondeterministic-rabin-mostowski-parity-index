module
public import Parity.Terms
public import Parity.Machine

@[expose] public section
namespace Parity

-- X may include the tree node. R includes padding for entries never queried.
-- ok rules out invalid replies and original terminal losses for Defender.
-- A legal response with no successor is a terminal victory for Defender.
structure Arena (X A R : Type) where
  offer : X → A → Prop
  ok : X → A → R → Prop
  dest : X → A → R → Option X

variable {X A R I : Type}

structure Table (X R I : Type) (T : Term A) where
  entry : X → I
  act : X → I → A → Offer T → R × I

structure Defends (E : Arena X A R) {T : Term A} (n : ℕ) (G : Table X R I T)
    (start test : X → Prop) (inv : X → I → Memory T → Prop) : Prop where
  init : ∀ x, start x → inv x (G.entry x) (fresh T)
  reply : ∀ x i q a m, inv x i q → E.offer x a → enabled n a T q m →
    E.ok x a (G.act x i a m).1 ∧
    ∀ y, E.dest x a (G.act x i a m).1 = some y →
      test y ∧ inv y (G.act x i a m).2 (advance T q m)
  infinite : ∀ (x : ℕ → X) (i : ℕ → I) (q : ℕ → Memory T) (a : ℕ → A) (m : ℕ → Offer T),
    inv (x 0) (i 0) (q 0) →
    (∀ j, E.offer (x j) (a j) ∧ enabled n (a j) T (q j) (m j) ∧
      E.dest (x j) (a j) (G.act (x j) (i j) (a j) (m j)).1 = some (x (j+1)) ∧
      i (j+1) = (G.act (x j) (i j) (a j) (m j)).2 ∧
      q (j+1) = advance T (q j) (m j)) →
    ¬ Wins (fun j => output T (m j))

variable {T : Term A} {E : Arena X A R} {G : Table X R I T} {n : ℕ}
  {S U : X → Prop} {V : X → I → Memory T → Prop}

def simulation (T : Term A) (V : X → I → Memory T → Prop) (x : X) (i : I) (q : Memory T) :=
  ∃ w, V x i w ∧ ahead T q w

theorem simulated_defense (h : Defends E n G S U V) :
    Defends E n G S U (simulation T V) := by
  constructor
  · exact fun x z => ⟨_,h.init x z,ahead_refl ..⟩
  · rintro x i q a m ⟨w,v,sim⟩ off leg
    obtain ⟨l,r⟩ := extend_witness sim leg
    obtain ⟨ok,step⟩ := h.reply x i w a m v off l
    exact ⟨ok,fun y e => ⟨(step y e).1,_,(step y e).2,r⟩⟩
  · rintro x i q a m ⟨w,v,sim⟩ path
    let r := replayState T w m
    have witness : ∀ j, ahead T (q j) (r j) := by
      intro j
      induction j with
      | zero => exact sim
      | succ j ih =>
        rw [(path j).2.2.2.2]
        exact (extend_witness ih (path j).2.1).2
    exact h.infinite x i r a m v fun j =>
      ⟨(path j).1,(extend_witness (witness j) (path j).2.1).1,
       (path j).2.2.1,(path j).2.2.2.1,rfl⟩

theorem play_invariant (h : Defends E n G S U V)
    (x : ℕ → X) (i : ℕ → I) (q : ℕ → Memory T) (a : ℕ → A) (m : ℕ → Offer T)
    (init : V (x 0) (i 0) (q 0))
    (play : ∀ j, E.offer (x j) (a j) ∧ enabled n (a j) T (q j) (m j) ∧
      E.dest (x j) (a j) (G.act (x j) (i j) (a j) (m j)).1 = some (x (j+1)) ∧
      i (j+1) = (G.act (x j) (i j) (a j) (m j)).2 ∧
      q (j+1) = advance T (q j) (m j)) : ∀ j, V (x j) (i j) (q j) := by
  intro j
  induction j with
  | zero => exact init
  | succ j ih =>
    obtain ⟨o,l,d,b,c⟩ := play j
    rw [b,c]
    exact ((h.reply _ _ _ _ _ ih o l).2 _ d).2

def index (m : ℕ) (slot : Bool) := if slot then m else m-1

def route (m k : ℕ) (base next : I) : Bool × I :=
  (decide (m ≤ k), if k > m then base else next)

theorem route_index {m k : ℕ} (e : m ≤ k+1) (base next : I) :
    index m (route m k base next).1 = min m k := by
  simp only [route,index,decide_eq_true_eq]
  split <;> omega

def counted (M : X → ℕ) (F : ℕ → Table X R I T) (E : Arena X A R) :
    Table X R (Bool × I) (.count T) where
  entry x := (true,(F 0).entry x)
  act x i a m :=
    let k := index (M x) i.1 + m.1.toNat
    let j := if m.1 then (F k).entry x else i.2
    let r := (F k).act x j a m.2
    (r.1, (E.dest x a r.1).elim i (fun y => route (M y) k ((F (M y)).entry y) r.2))

def retained (T : Term A) (n : ℕ) (M : X → ℕ) (J : ℕ → X → I → Memory T → Prop)
    (x : X) (i : Bool × I) (q : Memory (.count T)) :=
  let l := index (M x) i.1
  l ≤ q.1 ∧ q.1 ≤ n ∧ simulation T (J l) x i.2 q.2

def BodyFamily (E : Arena X A R) (n : ℕ) (M : X → ℕ)
    (F : ℕ → Table X R I T) (J : ℕ → X → I → Memory T → Prop) :=
  ∀ k ≤ n, Defends E n (F k) (fun x => M x ≤ k) (fun y => M y ≤ k+1) (J k)

variable {M : X → ℕ} {F : ℕ → Table X R I T} {J : ℕ → X → I → Memory T → Prop}

theorem route_retains (h : BodyFamily E n M F J)
    {y : X} {k c : ℕ} {j : I} {q : Memory T} (kc : k ≤ c) (cn : c ≤ n)
    (my : M y ≤ k+1) (ok : simulation T (J k) y j q) :
    retained T n M J y (route (M y) k ((F (M y)).entry y) j) (c,q) := by
  unfold retained
  rw [route_index my]
  refine ⟨by change min (M y) k ≤ c; omega,cn,?_⟩
  by_cases e : k > M y
  · rw [min_eq_left (by omega)]
    have init := (h (M y) (by omega)).init y le_rfl
    simp only [route,e,↓reduceIte]
    exact ⟨_,init,fresh_ahead ..⟩
  · rw [min_eq_right (by omega)]
    simpa only [route,e,↓reduceIte] using ok


theorem counted_reply (h : BodyFamily E n M F J)
    (x : X) (i : Bool × I) (q : Memory (.count T)) (a : A) (m : Offer (.count T))
    (inv : retained T n M J x i q) (off : E.offer x a) (leg : enabled n a (.count T) q m) :
    E.ok x a ((counted M F E).act x i a m).1 ∧
    ∀ y, E.dest x a ((counted M F E).act x i a m).1 = some y →
      retained T n M J y ((counted M F E).act x i a m).2 (advance (.count T) q m) := by
  obtain ⟨u,v,s⟩ := inv
  let l := index (M x) i.1
  change l ≤ q.1 at u
  change Bool × Offer T at m
  obtain ⟨b,j⟩ := m
  cases b
  · have R := (simulated_defense (h l (u.trans v))).reply x i.2 q.2 a j s off leg
    refine ⟨R.1,fun y e => ?_⟩
    change E.dest x a ((F l).act x i.2 a j).1 = some y at e
    let r := (F l).act x i.2 a j
    change retained T n M J y ((E.dest x a r.1).elim i
      (fun z => route (M z) l ((F (M z)).entry z) r.2)) (q.1, advance T q.2 j)
    change E.dest x a r.1 = some y at e
    rw [e]
    exact route_retains h u v (R.2 y e).1 (R.2 y e).2
  · have z : q.1 < n ∧ enabled n a T (fresh T) j := leg
    have ml : M x ≤ l+1 := by unfold l index; split <;> omega
    have c := simulated_defense (h (l+1) (by omega))
    have R := c.reply x _ _ a j (c.init x ml) off z.2
    refine ⟨R.1,fun y e => ?_⟩
    let r := (F (l+1)).act x ((F (l+1)).entry x) a j
    change E.dest x a r.1 = some y at e
    change retained T n M J y ((E.dest x a r.1).elim i
      (fun w => route (M w) (l+1) ((F (M w)).entry w) r.2))
      (q.1+1,advance T (fresh T) j)
    rw [e]
    exact route_retains h (Nat.succ_le_succ u) z.1 (R.2 y e).1 (R.2 y e).2

theorem counted_defense (h : BodyFamily E n M F J) :
    Defends E n (counted M F E) (fun x => M x = 0) (fun _ => True) (retained T n M J) := by
  constructor
  · intro x e
    change M x = 0 at e
    change M x ≤ 0 ∧ 0 ≤ n ∧ simulation T (J (M x)) x ((F 0).entry x) (fresh T)
    rw [e]
    exact ⟨le_rfl,Nat.zero_le _,(simulated_defense (h 0 (Nat.zero_le _))).init x e.le⟩
  · intro x i q a m inv off leg
    have r := counted_reply h x i q a m inv off leg
    exact ⟨r.1,fun y e => ⟨trivial,r.2 y e⟩⟩
  · intro x i q a m init play win
    have inv : ∀ j, retained T n M J (x j) (i j) (q j) := by
      intro j
      induction j with
      | zero => exact init
      | succ j ih =>
        obtain ⟨o,l,d,b,c⟩ := play j
        rw [b,c]
        exact (counted_reply h _ _ _ _ _ ih o l).2 _ d
    let l := fun j => index (M (x j)) (i j).1
    have bd : ∀ j, l j ≤ n := fun j => (inv j).1.trans (inv j).2.1
    have counts : ∀ j, (q (j+1)).1 = (q j).1 + (m j).1.toNat := by
      intro j
      rw [(play j).2.2.2.2,advance]
      cases e : (m j).1 <;> simp
    obtain ⟨k,_,eq⟩ := steady (u := fun j => (q j).1) (a := 0) (n := n)
      (fun j _ => (inv j).2.1) (fun j _ => by rw [counts]; omega)
    have tick : ∀ j ≥ k, (m j).1 = false := by
      intro j hj
      have e := eq j hj
      rw [counts] at e
      cases z : (m j).1 <;> simp [z] at e ⊢
    let r := fun j => (F (l j)).act (x j) (i j).2 (a j) (m j).2
    have tail : ∀ j ≥ k,
        E.dest (x j) (a j) (r j).1 = some (x (j+1)) ∧
        i (j+1) = route (M (x (j+1))) (l j) ((F (M (x (j+1)))).entry (x (j+1))) (r j).2 ∧
        enabled n (a j) T (q j).2 (m j).2 ∧
        (q (j+1)).2 = advance T (q j).2 (m j).2 ∧ M (x (j+1)) ≤ l j + 1 := by
      intro j hj
      obtain ⟨o,g,d,b,c⟩ := play j
      simp only [counted,enabled,advance,tick j hj,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] at g d b c
      change E.dest (x j) (a j) (r j).1 = some (x (j+1)) at d
      change i (j+1) = (E.dest (x j) (a j) (r j).1).elim _ _ at b
      rw [d] at b
      change enabled n (a j) T (q j).2 (m j).2 at g
      have s := (simulated_defense (h (l j) (bd j))).reply _ _ _ _ _ (inv j).2.2 o g
      exact ⟨d,b,g,by rw [c],(s.2 _ d).1⟩
    have ix : ∀ j ≥ k, l (j+1) = min (M (x (j+1))) (l j) := by
      intro j hj
      obtain ⟨_,b,_,_,e⟩ := tail j hj
      unfold l
      rw [b,route_index e]
    obtain ⟨w,kw,same⟩ := steady (u := fun j => n-l j) (a := k) (n := n)
      (fun _ _ => Nat.sub_le ..) (fun j hj => by rw [ix j hj]; omega)
    have fixed : ∀ j ≥ w, l j = l w := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have := same j hj
        have := bd j
        have := bd (j+1)
        omega
    apply (simulated_defense (h (l w) (bd w))).infinite (fun j => x (w+j))
      (fun j => (i (w+j)).2) (fun j => (q (w+j)).2) (fun j => a (w+j)) (fun j => (m (w+j)).2)
      (inv w).2.2
    · intro j
      obtain ⟨d,b,g,c,_⟩ := tail (w+j) (by omega)
      have e := ix (w+j) (by omega)
      have f := fixed (w+j) (by omega)
      have z := fixed (w+j+1) (by omega)
      have ne : ¬ l (w+j) > M (x (w+j+1)) := by omega
      refine ⟨(play (w+j)).1,g,?_,?_,c⟩
      · unfold r at d
        rw [f] at d
        exact d
      · rw [← Nat.add_assoc,b]
        rw [f] at ne
        simp only [route,ne,↓reduceIte,r,f]
    · apply (wins_tail (p := fun j => output (.count T) (m j)) w ?_).mp win
      intro j hj
      rw [Nat.add_sub_of_le hj]
      rfl

end Parity
