module
public import Parity.Shorten
public import Parity.Trees
public import Parity.History

@[expose] public section
namespace Parity

variable {Q C Z : Type} {r n : ℕ} {p q : Q} {x y : C → ℕ}
  {W : List (Letter Q C r)} {u : Label C r} {w : ℕ → (Letter Q C r)} {a : ℕ}

def OccursAt (w : ℕ → (Letter Q C r)) (a : ℕ) (W : List (Letter Q C r)) :=
  ∀ i (h : i < W.length), w (a+i) = W[i]

abbrev Snapshot (Q C : Type) := Q × (C → ℕ)

def WordStep (n : ℕ) (a : (Letter Q C r)) (s : Snapshot Q C) (l : Label C r) (t : Snapshot Q C) :=
  (∀ c, s.2 c ≤ n) ∧ a.edge s.1 t.1 l ∧ t.2 = updateAll l s.2

theorem travel_stream (path : Travel n W p x q y u) (word : OccursAt w a W) :
    ∃ (z : ℕ → Snapshot Q C) (l : ℕ → Label C r), z 0 = (p,x) ∧ z W.length = (q,y) ∧
      (∀ i < W.length, WordStep n (w (a+i)) (z i) (l i) (z (i+1)) ∧ (l i).1 ≤ u.1) ∧
      (u.1.val = 0 ∨ ∃ i < W.length, (l i).1 = u.1) := by
  induction path generalizing a with
  | @nil y t _ => exact ⟨fun _ => (y,t),fun _ => ⊥,rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),Or.inl rfl⟩
  | @cons f W p q t x y l v b e _ ih =>
    have tail : OccursAt w (a+1) W := by
      intro i h
      rw [show a+1+i = a+(i+1) by omega]
      exact word (i+1) (by simpa)
    obtain ⟨z,g,first,last,ok,peak⟩ := ih tail
    refine ⟨prepend (p,x) z,prepend l g,rfl,last,?_,?_⟩
    · rintro (_|i) h
      · have start : w a = f := word 0 (by simp)
        change WordStep n (w a) (p,x) l (z 0) ∧ l.1 ≤ l.1 ⊔ v.1
        rw [start,first]
        exact ⟨⟨b,e,rfl⟩,le_sup_left⟩
      · obtain ⟨s,k⟩ := ok i (Nat.lt_of_succ_lt_succ h)
        rw [show a+(i+1) = a+1+i by omega]
        exact ⟨s,k.trans le_sup_right⟩
    · change (max l.1 v.1).val = 0 ∨ ∃ i < W.length+1, (prepend l g i).1 = max l.1 v.1
      by_cases le : v.1 ≤ l.1
      · exact Or.inr ⟨0,Nat.zero_lt_succ _,(max_eq_left le).symm⟩
      rcases peak with eq|⟨i,h,t⟩
      · omega
      · exact Or.inr ⟨i+1,Nat.succ_lt_succ h,t.trans (max_eq_right (le_of_not_ge le)).symm⟩

def Window (c : ℕ → ℕ) (i j : ℕ) := c j ≤ i ∧ i < c (j+1)

variable {c : ℕ → ℕ}

theorem windows (zero : c 0 = 0) (inc : ∀ i, c (i+1) < c (i+2)) :
    Monotone c ∧ (∀ j, j ≤ c (j+1)) ∧ ∃ f : ℕ → ℕ, ∀ i, Window c i (f i) := by
  have mon : Monotone c := by
    intro i j le
    induction j,le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply ih.trans
      cases j with
      | zero => rw [zero]; exact Nat.zero_le _
      | succ j => exact (inc j).le
  have bd : ∀ j, j ≤ c (j+1) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact ih.trans_lt (inc j)
  have ex : ∀ i, ∃ j, i < c (j+1) := fun i => ⟨i+1,bd (i+1)⟩
  refine ⟨mon,bd,fun i => Nat.find (ex i),fun i => ⟨?_,Nat.find_spec (ex i)⟩⟩
  change c (Nat.find (ex i)) ≤ i
  cases e : Nat.find (ex i) with
  | zero => rw [zero]; exact Nat.zero_le _
  | succ j => exact le_of_not_gt (Nat.find_min (ex i) (show j < Nat.find (ex i) by omega))

theorem window_unique (mon : Monotone c) {i j k : ℕ} (x : Window c i j)
    (y : Window c i k) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (x.2.not_ge ((mon h).trans y.1))
  · exact h
  · exact False.elim (y.2.not_ge ((mon h).trans x.1))

def stitch (c f : ℕ → ℕ) (z : ℕ → ℕ → Z) (i : ℕ) := z (f i) (i-c (f i))

theorem stitch_at (mon : Monotone c) {f : ℕ → ℕ} (sel : ∀ i, Window c i (f i))
    (z : ℕ → ℕ → Z) (i j : ℕ) (h : Window c i j) :
    stitch c f z i = z j (i-c j) := by
  unfold stitch
  rw [window_unique mon (sel i) h]

theorem stitch_closed (mon : Monotone c) (inc : ∀ i, c (i+1) < c (i+2))
    {f : ℕ → ℕ} (sel : ∀ i, Window c i (f i))
    (z : ℕ → ℕ → Z) (link : ∀ j, z j (c (j+1)-c j) = z (j+1) 0)
    (i j : ℕ) (lo : c j ≤ i) (hi : i ≤ c (j+1)) :
    stitch c f z i = z j (i-c j) := by
  rcases hi.lt_or_eq with h|rfl
  · exact stitch_at mon sel z i j ⟨lo,h⟩
  rw [stitch_at mon sel z _ (j+1) ⟨le_rfl,inc j⟩,link,Nat.sub_self]

theorem bounded_peak (v : ℕ → ℕ) (h : ∀ i, v i ≤ n) : ∃ k, Peak v k := by
  induction n generalizing v with
  | zero => exact ⟨0,⟨0,fun i _ => h i⟩,fun i => ⟨i,le_rfl,Nat.eq_zero_of_le_zero (h i)⟩⟩
  | succ n ih =>
    by_cases f : Often (fun i => v i = n+1)
    · exact ⟨_,⟨0,fun i _ => h i⟩,f⟩
    obtain ⟨k,after⟩ := no_often f
    have bd : ∀ i, v (k+i) ≤ n := fun i => by
      have := after (k+i) (by omega)
      have := h (k+i)
      omega
    obtain ⟨b,⟨l,top⟩,many⟩ := ih (fun i => v (k+i)) bd
    refine ⟨b,⟨k+l,fun i hi => ?_⟩,fun i => ?_⟩
    · have u := top (i-k) (by omega)
      change v (k+(i-k)) ≤ b at u
      rwa [Nat.add_sub_of_le (by omega : k ≤ i)] at u
    · obtain ⟨j,hj,e⟩ := many i
      exact ⟨k+j,by omega,e⟩

end Parity
