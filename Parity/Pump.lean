module
public import Parity.Trees

@[expose] public section
namespace Parity

variable {D S Q R : Type} {i j : ℕ}

def cursor (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if cursor i j n + 1 = j then i else cursor i j n + 1

theorem cursor_bounds (h : i < j) (n : ℕ) :
    cursor i j n < j ∧ min i n ≤ cursor i j n := by
  induction n with
  | zero => simp [cursor]; omega
  | succ n ih => rw [cursor]; split <;> omega

theorem cursor_hit (h : i < j) {m : ℕ} (lo : i ≤ m) (hi : m < j) :
    Often (fun n => cursor i j n = m) := by
  have walk : ∀ a k, cursor i j a + k < j →
      cursor i j (a+k) = cursor i j a + k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      intro e
      rw [← Nat.add_assoc,cursor,ih (by omega)]
      split <;> omega
  intro a
  let k := j - 1 - cursor i j a
  have b := (cursor_bounds h a).1
  have e : cursor i j (a+k+1) = i := by
    rw [cursor,walk a k (by unfold k; omega)]
    split
    · rfl
    · unfold k at *
      omega
  refine ⟨a+k+1+(m-i), by omega, ?_⟩
  change cursor i j (a+k+1+(m-i)) = m
  rw [walk _ _ (by omega)]
  omega

theorem cursor_peak (h : i < j) (p : ℕ → ℕ) (m : ℕ)
    (le : ∀ n, i ≤ n → n < j → p n ≤ m) (hit : ∃ n, i ≤ n ∧ n < j ∧ p n = m) :
    Peak (fun n => p (cursor i j n)) m := by
  refine ⟨⟨i, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨u,v⟩ := cursor_bounds h n
    exact le _ (by omega) u
  · obtain ⟨k, l, r, e⟩ := hit
    intro a
    obtain ⟨n, hn, f⟩ := cursor_hit h l r a
    exact ⟨n, hn, by simp only [f,e]⟩

def nodes (δ : ℕ → D) : ℕ → List D
  | 0 => []
  | n+1 => δ n :: nodes δ n

theorem nodes_branch (δ : ℕ → D) : Branch (nodes δ) :=
  ⟨rfl, fun n => ⟨δ n, rfl⟩⟩

theorem branch_length {u : ℕ → List D} (c : Branch u) (n : ℕ) : (u n).length = n := by
  induction n with
  | zero => rw [c.1]; rfl
  | succ n ih =>
    obtain ⟨d, e⟩ := c.2 n
    simp [e,ih]

open Classical in
noncomputable def graft (v w : ℕ → List D) : List D → List D
  | [] => w 0
  | d :: x => if d :: x = v (x.length + 1) then w (x.length + 1) else d :: graft v w x

theorem graft_spine {v : ℕ → List D} (c : Branch v) (w : ℕ → List D) (n : ℕ) :
    graft v w (v n) = w n := by
  cases n with
  | zero => rw [c.1,graft]
  | succ n =>
    obtain ⟨d, e⟩ := c.2 n
    rw [e,graft,branch_length c,ite_eq_left e.symm]

theorem graft_edges {u : ℕ → List D} (_c : Branch u) (δ : ℕ → D)
    (a : ∀ n, u (n+1) = δ n :: u n) (z : List D → Q) (e : z (u j) = z (u i))
    (x : List D) (d : D) :
    let v := nodes (δ ∘ cursor i j)
    let w := u ∘ cursor i j
    z (graft v w (d :: x)) = z (d :: graft v w x) := by
  intro v w
  rw [graft]
  split
  · rename_i f
    have g : d = δ (cursor i j x.length) ∧ x = v x.length := List.cons.inj f
    rw [show graft v w x = w x.length from
        congrArg (graft v w) g.2 |>.trans (graft_spine (nodes_branch _) w _),g.1]
    simp only [w,Function.comp_apply,← a]
    rw [cursor]
    split
    · rename_i b
      rw [b,e]
    · rfl
  · rfl

theorem graft_win {v : ℕ → List D} (c : Branch v) (w : ℕ → List D)
    (p : List D → ℕ) (win : AllWin p) (a : Wins (fun n => p (w n))) :
    AllWin (p ∘ graft v w) := by
  intro u b
  by_cases h : ∀ i, u i = v i
  · simpa only [Function.comp_apply,h,graft_spine c] using a
  · obtain ⟨m, hm⟩ := not_forall.mp h
    have off : ∀ i ≥ m, u i ≠ v i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hm
      | succ k _ ih =>
        obtain ⟨d, f⟩ := b.2 k
        obtain ⟨l, g⟩ := c.2 k
        rw [f,g]
        exact fun e => ih (List.cons.inj e).2
    let r := fun n => graft v w (u (m+n))
    have t : Chain r := by
      intro n
      obtain ⟨d, f⟩ := b.2 (m+n)
      refine ⟨d, ?_⟩
      simp only [r,← Nat.add_assoc,f,graft,branch_length b]
      rw [ite_eq_right (by rw [← f, branch_length b]; exact off (m+n+1) (by omega))]
    apply (wins_tail (q := fun n => p (r n)) m ?_).mpr (chain_win win t)
    intro i hi
    simp [r,Nat.add_sub_of_le hi]

def Hit (p : ℕ → ℕ) (h l r : ℕ) := ∃ n, l ≤ n ∧ n < r ∧ p n = h

def Block (p t : ℕ → ℕ) (h d l r : ℕ) :=
  (∀ n, l ≤ n → n < r → p n ≤ h ∧ t n ≤ d) ∧ Hit p h l r ∧ Hit t d l r

theorem pump_contradiction {A : TreeAut D S Q} {B : TreeAut D S R}
    {g : GuideFn D S Q R} (guide : Guide A B g)
    {T : List D → S} {x : List D → Q} {y : List D → R}
    (rx : Run A T x) (ry : Run B T y) (wy : AllWin (B.color ∘ y)) (gd : Guided g T x y)
    {u : ℕ → List D} (br : Branch u) {h d : ℕ} (odd : h % 2 = 1) (even : d % 2 = 0)
    (lt : i < j) (same : (x (u j), y (u j)) = (x (u i), y (u i)))
    (piece : Block (fun n => A.color (x (u n))) (fun n => B.color (y (u n))) h d i j) :
    False := by
  choose δ a using br.2
  let v := nodes (δ ∘ cursor i j)
  let w := u ∘ cursor i j
  let f := graft v w
  have root : f [] = [] := br.1
  have cv : Branch v := nodes_branch _
  have ex : ∀ l c, x (f (c :: l)) = x (c :: f l) :=
    graft_edges br δ a x (Prod.mk.inj same).1
  have ey : ∀ l c, y (f (c :: l)) = y (c :: f l) :=
    graft_edges br δ a y (Prod.mk.inj same).2
  have newRun : Run B (T ∘ f) (y ∘ f) := by
    refine ⟨by simpa [root] using ry.1, fun l => ?_⟩
    simp only [Function.comp_apply,ey]
    exact ry.2 _
  have newGuide : Guided g (T ∘ f) (x ∘ f) (y ∘ f) := by
    intro l c
    simp only [Function.comp_apply,ex,ey]
    exact gd _ _
  obtain ⟨bounds, ph, td⟩ := piece
  have tpeak := cursor_peak lt _ d (fun n l r => (bounds n l r).2) td
  have ppeak := cursor_peak lt _ h (fun n l r => (bounds n l r).1) ph
  have newWin := graft_win cv w _ wy ⟨d, even, tpeak⟩
  have ok := (guide _ _ _ newRun newWin (by simp [root,rx.1]) newGuide).2 v cv
  simp only [Function.comp_apply,f,graft_spine cv] at ok
  obtain ⟨k, ek, pk⟩ := ok
  have : k = h := peak_unique pk ppeak
  omega

def Ceiling (p t : ℕ → ℕ) (h d l r : ℕ) :=
  ∀ n, l ≤ n → n < r → p n ≤ h ∧ t n ≤ d

def Packed (p t : ℕ → ℕ) (h d a b k : ℕ) :=
  ∃ l r : ℕ → ℕ, (∀ n < k, a ≤ l n ∧ r n ≤ b ∧ Hit p h (l n) (r n) ∧ Hit t d (l n) (r n)) ∧
    ∀ n m, n < m → m < k → r n ≤ l m

def Sparse (p t : ℕ → ℕ) (s : ℕ) :=
  ∀ h d a b k, h % 2 = 1 → d % 2 = 0 → Ceiling p t h d a b → Packed p t h d a b k → k ≤ s

theorem packed_zero (p t : ℕ → ℕ) (h d a b : ℕ) : Packed p t h d a b 0 :=
  ⟨id, id, fun _ e => by omega, fun _ _ _ e => by omega⟩

theorem packed_add {p t : ℕ → ℕ} {h d a b c k : ℕ}
    (z : Packed p t h d a b k) (ab : a ≤ b) (bc : b ≤ c)
    (u : Hit p h b c) (v : Hit t d b c) : Packed p t h d a c (k+1) := by
  obtain ⟨l,r,f,g⟩ := z
  refine ⟨fun n => if n = k then b else l n, fun n => if n = k then c else r n, ?_, ?_⟩
  · intro n hn
    by_cases e : n = k
    · simp only [e,↓reduceIte]
      exact ⟨ab, le_rfl, u, v⟩
    · simp only [e,↓reduceIte]
      obtain ⟨x,y,w⟩ := f n (by omega)
      exact ⟨x, y.trans bc, w⟩
  · intro n m nm mk
    have ne : n ≠ k := by omega
    simp only [ne,↓reduceIte]
    split
    · exact (f n (by omega)).2.1
    · exact g n m nm (by omega)

theorem simultaneous_pumping [Fintype Q] [Fintype R] {A : TreeAut D S Q} {B : TreeAut D S R}
    {g : GuideFn D S Q R} (guide : Guide A B g)
    {T : List D → S} {x : List D → Q} {y : List D → R}
    (rx : Run A T x) (ry : Run B T y) (wy : AllWin (B.color ∘ y)) (gd : Guided g T x y)
    {u : ℕ → List D} (br : Branch u) :
    Sparse (fun n => A.color (x (u n))) (fun n => B.color (y (u n)))
      (Fintype.card Q * Fintype.card R) := by
  rintro h d a b k odd even bound ⟨l,r,f,sep⟩
  by_contra! bad
  let pair := fun n : Fin k => (x (u (l n.val)), y (u (l n.val)))
  have size : Fintype.card (Q × R) < Fintype.card (Fin k) := by simpa using bad
  obtain ⟨n,m,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair size
  suffices ∀ i j : Fin k, i < j → pair j = pair i → False by
    rcases lt_or_gt_of_ne ne with e|e
    · exact this n m e eq.symm
    · exact this m n e eq
  intro i j lt e
  obtain ⟨ai,_,⟨p,lp,rp,ep⟩,⟨t,lt',rt,et⟩⟩ := f i i.isLt
  obtain ⟨_,jb,⟨z,lz,rz,_⟩,_⟩ := f j j.isLt
  have s := sep i j lt j.isLt
  apply pump_contradiction guide rx ry wy gd br odd even (i := l i) (j := l j) (by omega) e
  exact ⟨fun n hn hn' => bound n (by omega) (by omega), ⟨p,lp,by omega,ep⟩, ⟨t,lt',by omega,et⟩⟩

end Parity
