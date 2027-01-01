module
public import Parity.Routing

@[expose] public section
namespace Parity
open scoped Classical
open Site Parity.Part

variable {X A R I K D Q : Type} {T : Term A} {g : A → Prop} {e n b w N : ℕ}
  {E : Arena X A R} {U : Rule X} {α top : Rank} {L : Site → Rule X}
  {live : X → Site → Prop}

theorem assemble_used [Nonempty R] [Nonempty I] (wiring : Wiring E α U L live)
    (supply : ∀ s, (∃ x, live x s) → Nonempty (Component E g e T n I (L s))) :
    Nonempty (Component E g e T n (Fin 6 × I) U) := by
  let L' := fun s => if ∃ x, live x s then L s else
    (⟨fun _ => False,fun _ _ => False,fun _ _ => False⟩ : Rule X)
  have agree : ∀ x s, live x s → L' s = L s := fun x s h => ite_eq_left ⟨x,h⟩
  have parts : ∀ s, Nonempty (Component E g e T n I (L' s)) := by
    intro s
    unfold L'
    split
    · rename_i h
      exact supply s h
    · exact ⟨⟨⟨fun _ => Classical.arbitrary I,fun _ _ _ _ => Classical.arbitrary _⟩,
        fun _ _ _ => False,fun _ h => False.elim h,
        fun _ _ _ _ _ h => False.elim h,fun _ _ _ _ _ h => False.elim h⟩⟩
  apply join_components (L := L') (live := live) (α := α) (fun s => (parts s).some)
  refine ⟨wiring.unique,?_,?_⟩
  · intro x h
    obtain ⟨s,v,u⟩ := wiring.beginAt x h
    exact ⟨s,v,by rw [agree _ _ v]; exact u⟩
  · intro x s a z y r l d h
    rw [agree _ _ l] at h
    have t := wiring.transfer _ _ _ _ _ _ l d h
    refine ⟨t.1,fun k => ?_⟩
    obtain ⟨j,v,c,same,new⟩ := t.2 k
    refine ⟨j,v,c,?_⟩
    rw [agree _ _ l,agree _ _ v]
    exact ⟨same,new⟩

def Cells (K : Type) : ℕ → Type
  | 0 => Unit
  | w+1 => Fin 6 × K × Cells K w

def cellCount (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | w+1 => 6 * (k * cellCount k w)

theorem cells_available [Nonempty K] (w : ℕ) : Nonempty (Cells K w) := by
  induction w with
  | zero => exact ⟨()⟩
  | succ w ih => exact ⟨0,Classical.arbitrary K,ih.some⟩

theorem cells_size [Fintype K] (w : ℕ) :
    ∃ f : Fintype (Cells K w), @Fintype.card _ f = cellCount (Fintype.card K) w := by
  induction w with
  | zero => exact ⟨inferInstanceAs (Fintype Unit),rfl⟩
  | succ w ih =>
    obtain ⟨f,h⟩ := ih
    rw [Cells,cellCount]
    exact ⟨inferInstance,by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,h]⟩

def reachCap (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => reachCap b w + b + 1 + b + 1 + b + 1

def levelsAt (r : X → ℕ → Rank) (mono : ∀ x, Antitone (r x)) (b w : ℕ) (x : X) : Levels :=
  let k := reachCap b w
  ⟨r x 0,r x k,r x (k+b+1),r x (k+b+1+b+1),r x (reachCap b (w+1)),
   mono x (Nat.zero_le _),mono x (by omega),mono x (by omega),
   mono x (by rw [reachCap]; unfold k; omega)⟩

def Supply (E : Arena X A R) (g : A → Prop) (e : ℕ) (T : Term A) (n b N : ℕ)
    (K : Type) (r : X → ℕ → Rank) (top : Rank) :=
  ∀ (s : Bool) (θ : Rank), θ ≤ top →
  (s = false → θ < top) → ∀ k, k+b+1 ≤ N →
    Nonempty (Component E g e T n K
      (bodyRule (fun x => r x 0) (fun x => r x k) (fun x => r x (k+b+1)) s θ))

def Regional (E : Arena X A R) (g : A → Prop) (e : ℕ) (T : Term A) (n b w : ℕ)
    (K : Type) (r : X → ℕ → Rank) (P : X → Prop) (α : Rank) :=
  Nonempty (Component E g e T n (Cells K w)
    (regionRule P (fun x => r x 0) (fun x => r x (reachCap b w)) α))

theorem regional_defense [Nonempty R] [Nonempty K] [Fintype Q]
    {E : Arena (Place D Q) A R} {r : Place D Q → ℕ → Rank}
    (layers : Layered E) (mono : ∀ x, Antitone (r x))
    (bodies : Supply E g e T n b N K r top) (room : reachCap b w ≤ N)
    {P : Place D Q → Prop} (small : Thin w P) (bound : α ≤ top) :
    Regional E g e T n b w K r P α := by
  induction w generalizing P α with
  | zero =>
    have empty : ∀ x, ¬ P x := by
      rintro ⟨v,q⟩ h
      exact (Nat.not_lt.mpr (small v)) (Finset.card_pos.mpr ⟨q,row_mem.mpr h⟩)
    exact ⟨⟨⟨fun _ => (),fun _ _ _ _ => (Classical.arbitrary R,())⟩,
      fun _ _ _ => False,fun x h => False.elim (empty x h.1),
      fun _ _ _ _ _ h => False.elim h,fun _ _ _ _ _ h => False.elim h⟩⟩
  | succ w ih =>
    let V := levelsAt r mono b w
    let k := reachCap b w
    have space : k+b+1+b+1+b+1 ≤ N := room
    obtain ⟨f,ok,link⟩ := assign_phases layers small V α
    let : Nonempty (Cells K w) := cells_available w
    have smaller : ∀ F : Place D Q → Prop, ∀ a ≤ top,
        Nonempty (Component E g e T n (K × Cells K w)
          (regionRule (trim w F) (fun x => r x 0) (fun x => r x k) a)) := by
      intro F a l
      obtain ⟨c⟩ := ih (show k ≤ N by omega) (trim_thin w F) l
      exact ⟨enlarge c (fun i => (Classical.arbitrary K,i)) Prod.snd (fun _ => rfl)⟩
    have liftBody : ∀ U, Nonempty (Component E g e T n K U) →
        Nonempty (Component E g e T n (K × Cells K w) U) := by
      rintro U ⟨c⟩
      exact ⟨enlarge c (fun i => (i,Classical.arbitrary _)) Prod.fst (fun _ => rfl)⟩
    apply assemble_used (I := K × Cells K w) (install ok link)
    rintro s ⟨x,_,eq⟩
    have h := ok x.1
    rw [eq] at h
    cases s with
    | waiting => exact smaller (belowAt P V α) α bound
    | extra =>
      exact liftBody _ (bodies true α bound (by simp) (k+b+1+b+1) space)
    | active a p =>
      have lt := h.1.trans_le bound
      cases p with
      | primary =>
        exact liftBody _ (bodies false a lt.le (fun _ => lt) k (by omega))
      | secondary =>
        exact liftBody _ (bodies false a lt.le (fun _ => lt) (k+b+1) (by omega))
      | lower => exact smaller (belowAt P V a) a lt.le
      | higher => exact smaller (aboveAt P V a) α bound

end Parity
