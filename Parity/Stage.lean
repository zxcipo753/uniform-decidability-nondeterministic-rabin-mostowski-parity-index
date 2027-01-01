module
public import Parity.Factors

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

abbrev Bank (G : Type) := G × (G → G → G → FactorMemory G)

def bank (l : W) : Bank M :=
  (value l,fun x f y => scanWord (factorReader x f y) (seq l))

def add (b : Bank M) (a : M) : Bank M :=
  (b.1 * a,fun x f y => (factorReader x f y).step (b.2 x f y) a)

theorem add_spec (l : W) (a : Parcel Q C r) : bank (l++[a]) = add (bank l) a.2 := by
  simp [bank,join_value,value_one,seq,scan_snoc,add]

def Can (b : Bank M) (x f y : M) :=
  f*f = f ∧ Below b.1 f ∧ Below f b.1 ∧ (factorReader x f y).accept (b.2 x f y) = true

instance (b : Bank M) (x f y : M) : Decidable (Can b x f y) := by unfold Can; infer_instance

def emit (m : ℕ) (b : Bank M) (d : Request M) : Option M :=
  if size b.1 < m then some b.1 else
  match d with
  | none => none
  | some (x,f,y) =>
    if unstable b.1 ∧ Can b x f y then some (x * bitsSharp noInc f * y) else none

variable {l : Batch Q C r} {n m : ℕ} {d : Request (B Q C r)} {z : B Q C r}

def Fits (m : ℕ) (l : W) := Small m l ∧ (l ≠ [] → m ≤ size (value l))

theorem empty_fits (m : ℕ) : Fits m ([] : W) := ⟨by simp [Small],by simp⟩

theorem adding {a : Parcel Q C r} (sm : Small m l) (sz : size a.2 ≤ m) :
    Small m (l++[a]) := by
  intro b h
  rcases List.mem_append.mp h with h|h
  · exact sm _ h
  · rwa [List.mem_singleton.mp h]

theorem retained (sm : Small m l) (e : emit m (bank l) d = none) : Fits m l := by
  refine ⟨sm,fun _ => le_of_not_gt (fun lt => ?_)⟩
  rw [emit.eq_def,ite_eq_left (show size (bank l).1 < m from lt)] at e
  cases e

theorem cases_emit (e : emit m (bank l) d = some z) :
    (size (value l) < m ∧ z = value l) ∨
    (m ≤ size (value l) ∧ unstable (value l) ∧
      ∃ x f y, Ready l x f y ∧ z = x * bitsSharp noInc f * y) := by
  rw [emit.eq_def] at e
  split at e
  · exact Or.inl ⟨by assumption,(Option.some.inj e).symm⟩
  rename_i ge
  right
  refine ⟨le_of_not_gt ge,?_⟩
  rcases d with _|⟨x,f,y⟩
  · cases e
  dsimp only at e
  split at e
  · rename_i h
    exact ⟨h.1,x,f,y,h.2,(Option.some.inj e).symm⟩
  cases e

theorem descends (sm : Small m l) (ne : l ≠ []) (e : emit m (bank l) d = some z) :
    size z < m := by
  rcases cases_emit e with ⟨h,rfl⟩|⟨_,u,x,f,y,h,rfl⟩
  · exact h
  have cut := strict_drop u h.2.1 h.2.2.1 h.1
  have outer : Below (x * bitsSharp noInc f * y) (bitsSharp noInc f) := ⟨x,y,rfl⟩
  exact (smaller outer).trans_lt (cut.trans_le (bound_value sm ne))

-- A long pending list in an unstable class admits a legal online action.
def Guards (m n : ℕ) (l : W) (d : Request M) :=
  match emit m (bank l) d with
  | none => unstable (value l) → l.length ≤ limit Q C r n
  | some z => Covers n (word l) (unpack z)

theorem guarded (sm : Small m l) (v : Valid (Covers n) l) :
    ∃ d, Guards m n l d := by
  by_cases h : size (value l) < m
  · exact ⟨none,by rw [Guards,emit,ite_eq_left (show size (bank l).1 < m from h)]; exact cover_batch v⟩
  have no : ¬ size (bank l).1 < m := h
  by_cases stop : unstable (value l) ∧ limit Q C r n < l.length
  · obtain ⟨x,f,y,t,c⟩ := long_cover sm (le_of_not_gt h) v stop.2
    refine ⟨some (x,f,y),?_⟩
    rw [Guards,emit,ite_eq_right no]
    rw [ite_eq_left (show unstable (bank l).1 ∧ Can (bank l) x f y from ⟨stop.1,t⟩)]
    exact c
  exact ⟨none,by rw [Guards,emit,ite_eq_right no]; exact fun u => le_of_not_gt (fun z => stop ⟨u,z⟩)⟩

noncomputable def cost (Q C : Type) (r k n : ℕ) :=
  (heightFactor Q C r + 3*(k+1)+1)*n

theorem retain_cost {k : ℕ} (ok : Fits m l) (v : Valid (Realizes n) l)
    (bd : unstable (value l) → l.length ≤ k) {t : W} (sub : ∃ a b, l = a++t++b) :
    Realizes (cost Q C r k n) (word t) (unpack (value t)) := by
  by_cases e : l ≠ [] ∧ ¬ unstable (value l)
  · apply realize_up (stable_batch ok.1 (ok.2 e.1) e.2 v sub)
    exact Nat.mul_le_mul_right _ (by omega : heightFactor Q C r ≤ heightFactor Q C r + 3*(k+1)+1)
  have len : l.length ≤ k := by
    by_cases j : l = []
    · simp [j]
    exact bd (by by_contra z; exact e ⟨j,z⟩)
  obtain ⟨a,b,rfl⟩ := sub
  apply realize_up (realize_batch (n := n) (fun w h => v w (by simp [h])))
  unfold cost
  simp only [List.length_append] at len
  exact Nat.mul_le_mul_right _ (by omega)

theorem emit_cost {a : Parcel Q C r} {k : ℕ} (ok : Fits m l) (sz : size a.2 ≤ m)
    (v : Valid (Realizes n) l) (bd : unstable (value l) → l.length ≤ k)
    (va : Realizes n a.1 (unpack a.2)) (e : emit m (bank (l++[a])) d = some z) :
    Realizes (cost Q C r k n) (word (l++[a])) (unpack z) := by
  rcases cases_emit e with ⟨_,rfl⟩|⟨le,u,x,f,y,h,rfl⟩
  · rw [join_word,word_one,join_value,value_one,times]
    by_cases st : l ≠ [] ∧ ¬ unstable (value l)
    · have t := stable_batch ok.1 (ok.2 st.1) st.2 v (t := l) ⟨[],[],by simp⟩
      exact realize_up (product_realizes t va) (by unfold cost; rw [Nat.succ_mul,Nat.add_mul (heightFactor Q C r)]; omega)
    have len : l.length ≤ k := by
      by_cases j : l = []
      · simp [j]
      exact bd (by by_contra z; exact st ⟨j,z⟩)
    apply realize_up (product_realizes (realize_batch v) va)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega : l.length+1 ≤ heightFactor Q C r + 3*(k+1)+1)
  have len : l.length ≤ k := by
    by_cases j : l = []
    · simp [j]
    have c := factor_class (adding ok.1 sz) le ⟨[],[a],by simp⟩ j
    exact bd (unstable_of_same c.1 c.2 u)
  have val : Valid (Realizes n) (l++[a]) := by
    intro b t
    rcases List.mem_append.mp t with m|m
    · exact v b m
    · rwa [List.mem_singleton.mp m]
  apply realize_up (short_cost h val)
  rw [← Nat.mul_assoc,List.length_append,List.length_singleton]
  exact Nat.mul_le_mul_right _ (by omega : 3*(l.length+1) ≤ heightFactor Q C r + 3*(k+1)+1)

end Pipeline
end Parity
