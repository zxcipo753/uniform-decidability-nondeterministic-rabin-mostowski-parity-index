module
public import Parity.Rabin

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {Z A : Type}

def FairPairs (P : Pairs A ℕ) (S : Finset ℕ) (a : ℕ → A) :=
  ∃ i ∈ S, Often (fun j => P.green i (a j) = true) ∧
    ∃ b, ∀ j ≥ b, P.red i (a j) = false

def SafeGraph (P : Pairs A ℕ) (S : Finset ℕ) (E : Z → A → Z → Prop) :=
  ∀ (z : ℕ → Z) (a : ℕ → A), (∀ i, E (z i) (a i) (z (i+1))) → FairPairs P S a

-- Count progress through a set of outstanding red events. An edge may
-- be ignored or discharge one event. The last discharge renews the set.
abbrev Pending (S : Finset ℕ) := {U : Finset ℕ // U ⊆ S ∧ U.Nonempty}

def discharge (S : Finset ℕ) (ne : S.Nonempty) (U : Pending S) (i : ℕ) : Pending S :=
  if h : (U.val.erase i).Nonempty then
    ⟨U.val.erase i,Finset.Subset.trans (Finset.erase_subset _ _) U.property.1,h⟩
  else ⟨S,Finset.Subset.rfl,ne⟩

variable {S : Finset ℕ} {P : Pairs A ℕ} {E : Z → A → Z → Prop}

theorem discharges_stop (ne : S.Nonempty) {i : ℕ} (mem : i ∈ S)
    (u : ℕ → Pending S) (b : ℕ → Bool) (k : ℕ)
    (path : ∀ j ≥ k, (b j = false ∧ u (j+1) = u j) ∨
        (b j = true ∧ ∃ d ∈ (u j).val, d ≠ i ∧ u (j+1) = discharge S ne (u j) d)) :
    ¬ Often (fun j => b j = true) := by
  let score := fun j => (u j).val.card + if i ∈ (u j).val then 0 else S.card
  have down : ∀ j ≥ k, score (j+1) ≤ score j ∧ (b j = true → score (j+1) < score j) := by
    intro j le
    rcases path j le with ⟨h,e⟩|⟨h,d,md,di,e⟩
    · simp [score,e,h]
    suffices score (j+1) < score j from ⟨this.le,fun _ => this⟩
    have pos : 0 < (u j).val.card := Finset.card_pos.mpr (u j).property.2
    have card := Finset.card_erase_of_mem md
    dsimp only [score]
    rw [e,discharge]
    split
    · have e : i ∈ (u j).val.erase d ↔ i ∈ (u j).val :=
        ⟨fun h => (Finset.mem_erase.mp h).2,fun h => Finset.mem_erase.mpr ⟨di.symm,h⟩⟩
      simp only [e]
      omega
    · rename_i emp
      have no : i ∉ (u j).val := fun x => emp ⟨i,Finset.mem_erase.mpr ⟨di.symm,x⟩⟩
      simp [no,pos]
  intro many
  obtain ⟨v,⟨j,le,eq⟩,lo⟩ := wellFounded_lt.has_min
    {v : ℕ | ∃ j ≥ k, score j = v} ⟨score k,k,le_rfl,rfl⟩
  obtain ⟨t,jt,h⟩ := many j
  have dec : score t ≤ score j := by
    clear h
    induction t,jt using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact (down t (le.trans ht)).1.trans ih
  exact lo (score (t+1)) ⟨_,by omega,rfl⟩ ((down t (by omega)).2 h |>.trans_le (by omega))

theorem red_rank (safe : SafeGraph P S E) (ne : S.Nonempty) :
    ∃ r : Z → Pending S → Ordinal.{0}, ∀ z a y, E z a y →
      ∀ U, r y U ≤ r z U ∧ ∀ i ∈ U.val, P.red i a = true →
        r y (discharge S ne U i) < r z U := by
  let F := fun (x y : Z × Pending S) (b : Bool) =>
    ∃ a, E x.1 a y.1 ∧ ((b = false ∧ y.2 = x.2) ∨
      (b = true ∧ ∃ i ∈ x.2.val, P.red i a = true ∧ y.2 = discharge S ne x.2 i))
  have wf : WellFounded (desc F) := by
    apply restart_wf
    intro z b path
    choose a e step using path
    obtain ⟨i,m,_,k,absent⟩ := safe (fun j => (z j).1) a e
    apply discharges_stop ne m (fun j => (z j).2) b k
    intro j h
    rcases step j with u|⟨v,d,t,r,p⟩
    · exact Or.inl u
    exact Or.inr ⟨v,d,t,(fun eq => by subst d; rw [absent j h] at r; cases r),p⟩
  obtain ⟨r,hr⟩ := restart_height F wf
  exact ⟨fun x t => r (x,t),fun z a y e U =>
    ⟨(hr (z,U) (y,U) false ⟨a,e,Or.inl ⟨rfl,rfl⟩⟩).1,fun i h red =>
      (hr (z,U) (y,discharge S ne U i) true ⟨a,e,Or.inr ⟨rfl,i,h,red,rfl⟩⟩).2 rfl⟩⟩

theorem settles {Y : Type 1} [LinearOrder Y] [WellFoundedLT Y] (f : ℕ → Y)
    (le : ∀ i, f (i+1) ≤ f i) : ∃ b, ∀ j ≥ b, f j = f b := by
  obtain ⟨_,⟨b,rfl⟩,m⟩ := wellFounded_lt.has_min (Set.range f) ⟨f 0,0,rfl⟩
  refine ⟨b,fun j h => le_antisymm ?_ (le_of_not_gt (m _ ⟨j,rfl⟩))⟩
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (le j).trans ih

end Pipeline
end Parity
