module
public import Parity.Even

@[expose] public section
namespace Parity

variable {X A R D Q : Type} {T : Term A} {E : Arena X A R} {n N w : ℕ} {x : X}

abbrev OfferHistory (X : Type) (T : Term A) := List (X × A × Offer T)
abbrev Strategy (X R : Type) (T : Term A) := OfferHistory X T → X → A → Offer T → R

-- Replies and controls are determined by the past offers and the strategy.
inductive Reached (E : Arena X A R) (N : ℕ) (T : Term A) (σ : Strategy X R T)
    (x : X) : X → OfferHistory X T → Memory T → Prop where
  | start : Reached E N T σ x x [] (fresh T)
  | step {y h q a m z} (old : Reached E N T σ x y h q)
    (o : E.offer y a) (l : enabled N a T q m) (d : E.dest y a (σ h y a m) = some z) :
    Reached E N T σ x z ((y,a,m)::h) (advance T q m)

def Stops (E : Arena X A R) (N : ℕ) (T : Term A) (σ : Strategy X R T)
    (x : X) (h : OfferHistory X T) (q : Memory T) :=
  ∀ (y : ℕ → X) (p : ℕ → OfferHistory X T) (u : ℕ → Memory T) (a : ℕ → A) (m : ℕ → Offer T),
    y 0 = x → p 0 = h → u 0 = q →
    (∀ j, E.offer (y j) (a j) ∧ enabled N (a j) T (u j) (m j) ∧
      E.dest (y j) (a j) (σ (p j) (y j) (a j) (m j)) = some (y (j+1)) ∧
      p (j+1) = (y j,a j,m j)::p j ∧ u (j+1) = advance T (u j) (m j)) →
    ¬ Wins (fun j => output T (m j))

def HistoryWin (E : Arena X A R) (T : Term A) (N : ℕ) (x : X) :=
  ∃ σ : Strategy X R T, (∀ y h q a m, Reached E N T σ x y h q → E.offer y a →
    enabled N a T q m → E.ok y a (σ h y a m)) ∧ Stops E N T σ x [] (fresh T)

def prepend {I : Type} (v : I) (s : ℕ → I) : ℕ → I
  | 0 => v
  | j+1 => s j

theorem stops_residual {σ : Strategy X R T} {y h q}
    (init : Stops E N T σ x [] (fresh T)) (u : Reached E N T σ x y h q) :
    Stops E N T σ y h q := by
  induction u with
  | start => exact init
  | @step y h q a m z _ o l d ih =>
    intro v p u b r ev ep eu path win
    apply ih (prepend y v) (prepend h p) (prepend q u) (prepend a b) (prepend m r)
      rfl rfl rfl
    · rintro (_|j)
      · exact ⟨o,l,d.trans (congrArg some ev.symm),ep,eu⟩
      · exact path j
    · apply (wins_tail (q := fun j => output T (r j)) 1 ?_).mpr win
      rintro (_|j) hj
      · omega
      · rfl

theorem history_table (h : HistoryWin E T N x) : WinsFrom E T N x := by
  obtain ⟨σ,legal,stop⟩ := h
  let G : Table X R (OfferHistory X T) T :=
    ⟨fun _ => [],fun y i a m => (σ i y a m,(y,a,m)::i)⟩
  refine ⟨_,G,Reached E N T σ x,?_,?_,?_⟩
  · rintro _ rfl
    exact .start
  · intro y i q a m v o l
    exact ⟨legal y i q a m v o l,fun _ d => ⟨trivial,.step v o l d⟩⟩
  · intro v p u b r init path
    exact stops_residual stop init v p u b r rfl rfl rfl path

-- Read a strategy from a graph by replaying the copy updates from the start.
theorem table_history (h : WinsFrom E T N x) : HistoryWin E T N x := by
  obtain ⟨I,G,V,d⟩ := h
  let idx : OfferHistory X T → I := fun p => List.rec (motive := fun _ => I) (G.entry x)
    (fun t _ i => (G.act t.1 i t.2.1 t.2.2).2) p
  let σ : Strategy X R T := fun p y a m => (G.act y (idx p) a m).1
  refine ⟨σ,?_,?_⟩
  · intro y p q a m v o l
    have inv : V y (idx p) q := by
      clear o l
      induction v with
      | start => exact d.init _ rfl
      | step _ off leg dest ih => exact ((d.reply _ _ _ _ _ ih off leg).2 _ dest).2
    exact (d.reply y _ q a m inv o l).1
  · intro y p q a m ey ep eq path
    apply d.infinite y (idx ∘ p) q a m
    · simp only [Function.comp_apply,ey,ep,eq]
      exact d.init _ rfl
    · intro j
      obtain ⟨o,l,u,b,c⟩ := path j
      refine ⟨o,l,u,?_,c⟩
      simp only [Function.comp_apply,b]
      rfl

theorem response_width [Fintype Q] [Nonempty R] {E : Arena (Place D Q) A R}
    (layers : Layered E) (width : Fintype.card Q ≤ w) (formed : Formed T)
    (room : capBound w n T ≤ N) :
    n ≤ capBound w n T ∧
    HasSize (widthSlots w T) (copyBound w T) ∧
    ∃ (G : Table (Place D Q) R (widthSlots w T) T)
      (V : Place D Q → widthSlots w T → Memory T → Prop),
      Defends E n G (HistoryWin E T N) (fun _ => True) V := by
  obtain ⟨ge,size,G,V,d⟩ := bounded_width layers width formed room
  exact ⟨ge,size,G,V,fun x h => d.init x (history_table h),d.reply,d.infinite⟩

end Parity
