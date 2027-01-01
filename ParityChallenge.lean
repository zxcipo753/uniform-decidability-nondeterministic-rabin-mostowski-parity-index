module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Ordinal.Rank

@[expose] public section
section   namespace Parity
def Often (P : ℕ → Prop) := ∀ a, ∃ i ≥ a, P i
def Peak (p : ℕ → ℕ) (h : ℕ) :=
  (∃ a, ∀ i ≥ a, p i ≤ h) ∧ Often (fun i => p i = h)
def Wins (p : ℕ → ℕ) := ∃ h, h % 2 = 0 ∧ Peak p h
variable {D S Q R : Type}
def Chain (u : ℕ → List D) := ∀ n, ∃ d, u (n+1) = d :: u n
def Branch (u : ℕ → List D) := u 0 = [] ∧ Chain u
def AllWin (p : List D → ℕ) := ∀ u, Branch u → Wins (fun i => p (u i))
structure TreeAut (D S Q : Type) where
  start : Q
  color : Q → ℕ
  edge : Q → S → (D → Q) → Prop
def Run (A : TreeAut D S Q) (t : List D → S) (r : List D → Q) :=
  r [] = A.start ∧ ∀ v, A.edge (r v) (t v) (fun d => r (d :: v))
def Lang (A : TreeAut D S Q) (t : List D → S) :=
  ∃ r, Run A t r ∧ AllWin (A.color ∘ r)
def Uses (A : TreeAut D S Q) (b d : ℕ) := ∀ q, b ≤ A.color q ∧ A.color q ≤ d
def Feasible (L : (List D → S) → Prop) (b d : ℕ) :=
  ∃ (R : Type) (_ : Finite R) (B : TreeAut D S R), Uses B b d ∧ Lang B = L
abbrev GuideFn (D S Q R : Type) := Q → R → S → (D → R) → D → Q
def Guided (g : GuideFn D S Q R) (t : List D → S) (x : List D → Q) (y : List D → R) :=
  ∀ v d, x (d :: v) = g (x v) (y v) (t v) (fun c => y (c :: v)) d
def Guide (A : TreeAut D S Q) (B : TreeAut D S R) (g : GuideFn D S Q R) :=
  ∀ t x y, Run B t y → AllWin (B.color ∘ y) → x [] = A.start → Guided g t x y →
    Run A t x ∧ AllWin (A.color ∘ x)
end Parity   end   section   namespace Parity   open scoped Classical
structure Contest (X A D : Type) where
  legal : X → A → Prop
  next : X → A → D → X
  color : A → ℕ
  result : X → A → D → Option Bool
variable {X A D : Type} {G : Contest X A D} {b : Bool} {x : X} {k : ℕ}
def ceilingGame (G : Contest X A D) (k : ℕ) (b : Bool) (P : X → Prop) [DecidablePred P] : Contest X A D :=
  { G with result := fun x a d =>
      if G.result x a d = none ∧ G.color a = k then
        some (if P (G.next x a d) then !b else b)
      else G.result x a d }
end Parity   end   section   namespace Parity
variable {D S Q R : Type}
def Hit (p : ℕ → ℕ) (h l r : ℕ) := ∃ n, l ≤ n ∧ n < r ∧ p n = h
def Ceiling (p t : ℕ → ℕ) (h d l r : ℕ) :=
  ∀ n, l ≤ n → n < r → p n ≤ h ∧ t n ≤ d
def Packed (p t : ℕ → ℕ) (h d a b k : ℕ) :=
  ∃ l r : ℕ → ℕ, (∀ n < k, a ≤ l n ∧ r n ≤ b ∧ Hit p h (l n) (r n) ∧ Hit t d (l n) (r n)) ∧
    ∀ n m, n < m → m < k → r n ≤ l m
def Sparse (p t : ℕ → ℕ) (s : ℕ) :=
  ∀ h d a b k, h % 2 = 1 → d % 2 = 0 → Ceiling p t h d a b → Packed p t h d a b k → k ≤ s
theorem simultaneous_pumping [Fintype Q] [Fintype R] {A : TreeAut D S Q} {B : TreeAut D S R}
    {g : GuideFn D S Q R} (guide : Guide A B g)
    {T : List D → S} {x : List D → Q} {y : List D → R}
    (rx : Run A T x) (ry : Run B T y) (wy : AllWin (B.color ∘ y)) (gd : Guided g T x y)
    {u : ℕ → List D} (br : Branch u) :
    Sparse (fun n => A.color (x (u n))) (fun n => B.color (y (u n)))
      (Fintype.card Q * Fintype.card R) := by sorry
end Parity   end   section   namespace Parity
structure Machine where
  Q : Type
  init : Q
  box : ℕ → Set Q
  finite : ∀ n, (box n).Finite
  move : ℕ → Option ℕ → Q → ℕ → ℕ → Q → Prop
  inv : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Q → Prop
def dead : Machine where
  Q := Unit
  init := ()
  box _ := Set.univ
  finite _ := Set.finite_univ
  move _ _ _ _ _ _ := False
  inv _ _ _ _ := True
def fire (h d p : ℕ) (z : Option ℕ) :=
  (d % 2 = 1 ∧ ∀ t, z = some t → t = d) ∨ (d % 2 = 0 ∧ p = h)
def enter (h d p : ℕ) (z : Option ℕ) :=
  ∀ t, z = some t → t ≤ d ∧ ¬ fire h d p z
def loop (M : Machine) (h d : ℕ) : Machine where
  Q := ℕ × M.Q
  init := (0,M.init)
  box n := Set.Iic n ×ˢ M.box n
  finite n := (Set.finite_Iic n).prod (M.finite n)
  move n z x p o y :=
    (p ≤ h ∧ fire h d p z ∧ o = d ∧ y = (0,M.init)) ∨
    (enter h d p z ∧
     ((y.1 = x.1 ∧ M.move n z x.2 p o y.2) ∨
      (z = none ∧ y.1 = x.1+1 ∧ y.1 ≤ n ∧ M.move n z M.init p o y.2)))
  inv p t i x := M.inv p t i x.2
def subH (h d : ℕ) := if d % 2 = 1 then h+1 else h
def subD (d : ℕ) := if d % 2 = 1 then d else d+1
end Parity   end   section   namespace Parity
inductive Term (A : Type) where
  | leaf (test : A → Prop) (out : ℕ)
  | sum (T U : Term A)
  | count (T : Term A)
  | restart (test : A → Prop) (out : ℕ) (T : Term A)
variable {A : Type}
def termRec {C : Term A → Type}
    (hLeaf : ∀ g e, C (.leaf g e))
    (hSum : ∀ T U, C T → C U → C (.sum T U))
    (hCount : ∀ T, C T → C (.count T))
    (hRestart : ∀ g e T, C T → C (.restart g e T)) :
    (T : Term A) → C T
  | .leaf g e => hLeaf g e
  | .sum T U => hSum T U (termRec hLeaf hSum hCount hRestart T) (termRec hLeaf hSum hCount hRestart U)
  | .count T => hCount T (termRec hLeaf hSum hCount hRestart T)
  | .restart g e T => hRestart g e T (termRec hLeaf hSum hCount hRestart T)
def Memory : Term A → Type
  | .leaf .. => Bool
  | .sum T U => Option Bool × Memory T × Memory U
  | .count T => ℕ × Memory T
  | .restart _ _ T => Memory T
def Offer : Term A → Type
  | .leaf .. => Unit
  | .sum T U => Sum (Offer T) (Offer U)
  | .count T => Bool × Offer T
  | .restart _ _ T => Option (Offer T)
def fresh : (T : Term A) → Memory T
  | .leaf .. => false
  | .sum T U => (none,fresh T,fresh U)
  | .count T => (0,fresh T)
  | .restart _ _ T => fresh T
def output : (T : Term A) → Offer T → ℕ
  | .leaf _ e, _ => e
  | .sum T U, m => Sum.elim (output T) (output U) m
  | .count T, m => output T m.2
  | .restart _ e T, m => Option.elim m e (output T)
def enabled (n : ℕ) (a : A) : (T : Term A) → Memory T → Offer T → Prop
  | .leaf g _, x, _ => x = false ∧ g a
  | .sum T U, x, m =>
    Sum.elim (fun l => x.1 ≠ some true ∧ enabled n a T x.2.1 l)
      (fun r => x.1 ≠ some false ∧ enabled n a U x.2.2 r) m
  | .count T, x, m =>
    if m.1 then x.1 < n ∧ enabled n a T (fresh T) m.2 else enabled n a T x.2 m.2
  | .restart g _ T, x, m => Option.elim m (g a) (enabled n a T x)
def advance : (T : Term A) → Memory T → Offer T → Memory T
  | .leaf .., _, _ => true
  | .sum T U, x, m =>
    Sum.elim (fun l => (some false,advance T x.2.1 l,x.2.2))
      (fun r => (some true,x.2.1,advance U x.2.2 r)) m
  | .count T, x, m =>
    if m.1 then (x.1+1,advance T (fresh T) m.2) else (x.1,advance T x.2 m.2)
  | .restart _ _ T, x, m => Option.elim m (fresh T) (advance T x)
end Parity   end   section   namespace Parity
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
end Parity   end   section   namespace Parity   open scoped Classical
abbrev Place (D Q : Type) := List D × Q
variable {D Q : Type} [Fintype Q]
def Layered {A R : Type} (E : Arena (Place D Q) A R) :=
  ∀ x a z y, E.dest x a z = some y → ∃ d, y.1 = d :: x.1
end Parity   end   section   namespace Parity   open scoped Classical
variable {X A R I K D Q : Type} {e n b w N : ℕ}
def Cells (K : Type) : ℕ → Type
  | 0 => Unit
  | w+1 => Fin 6 × K × Cells K w
def cellCount (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | w+1 => 6 * (k * cellCount k w)
def reachCap (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => reachCap b w + b + 1 + b + 1 + b + 1
end Parity   end   section   namespace Parity
variable {D Q A R K : Type} {T : Term A} {g : A → Prop} {e b n w N : ℕ}
def Formed : Term A → Prop :=
  Term.rec (fun _ _ => True) (fun _ _ a b => a ∧ b) (fun _ a => a)
    (fun _ e T ih => ih ∧ (∀ m, output T m ≤ e) ∧ (e % 2 = 0 → ∃ U, T = .count U))
def widthSlots (w : ℕ) : Term A → Type :=
  Term.rec.{2} (fun _ _ => Unit) (fun _ _ a b => a × b) (fun _ a => Bool × a)
    (fun _ e _ a => if e % 2 = 0 then Cells a w else a)
theorem widthSlots_restart (w : ℕ) (g : A → Prop) (e : ℕ) (T : Term A) :
    widthSlots w (.restart g e T) = (if e % 2 = 0 then Cells (widthSlots w T) w else widthSlots w T) := rfl
def copyBound (w : ℕ) : Term A → ℕ :=
  termRec (fun _ _ => 1) (fun _ _ a b => a * b) (fun _ a => 2 * a)
    (fun _ e _ a => if e % 2 = 0 then cellCount a w else a)
def capBound (w n : ℕ) : Term A → ℕ :=
  termRec (fun _ _ => n) (fun _ _ a b => max a b) (fun _ a => a)
    (fun _ e _ a => if e % 2 = 0 then max n (reachCap a w) else a)
def HasSize (I : Type) (k : ℕ) := ∃ f : Fintype I, @Fintype.card _ f = k
end Parity   end   section   namespace Parity
variable {X A R D Q : Type} {T : Term A} {E : Arena X A R} {n N w : ℕ} {x : X}
abbrev OfferHistory (X : Type) (T : Term A) := List (X × A × Offer T)
abbrev Strategy (X R : Type) (T : Term A) := OfferHistory X T → X → A → Offer T → R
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
theorem response_width [Fintype Q] [Nonempty R] {E : Arena (Place D Q) A R}
    (layers : Layered E) (width : Fintype.card Q ≤ w) (formed : Formed T)
    (room : capBound w n T ≤ N) :
    n ≤ capBound w n T ∧
    HasSize (widthSlots w T) (copyBound w T) ∧
    ∃ (G : Table (Place D Q) R (widthSlots w T) T)
      (V : Place D Q → widthSlots w T → Memory T → Prop),
      Defends E n G (HistoryWin E T N) (fun _ => True) V := by sorry
end Parity   end   section   namespace Parity
inductive Mode where
  | free | left | right | spent
  deriving DecidableEq
open Mode
instance : Fintype Mode where
  elems := {free,left,right,spent}
  complete m := by cases m <;> simp
def select (m : Mode) (p t h d : ℕ) : Mode :=
  if p = h then (if t = d then spent else right)
  else if t = d then left else if m = right then right else left
def charge (m r : Mode) : ℕ :=
  if m = free ∨ (m = r ∧ r ≠ spent) then 0 else 1
def potP (m : Mode) : ℕ := if m = spent ∨ m = right then 1 else 0
def potT (m : Mode) : ℕ := if m = spent then 2 else if m = right then 0 else 1
def Credit (p t : ℕ → ℕ) (h d i c : ℕ) (m : Mode) :=
  ∃ a l k, a ≤ l ∧ l ≤ i ∧ Ceiling p t h d a i ∧ Packed p t h d a l k ∧
    (¬ Hit p h l i ∨ ¬ Hit t d l i) ∧
    (¬ Hit p h l i → c + potP m ≤ 3*k+2) ∧
    (¬ Hit t d l i → c + potT m ≤ 3*k+2)
end Parity   end   section   namespace Parity   open Mode
abbrev Slot (M N : Machine) := ℕ × Mode × M.Q × N.Q
def resetQ (M : Machine) (c k : ℕ) (x : M.Q) := if k = c then x else M.init
def arm (M N : Machine) (b n : ℕ) (z : Option ℕ) (x : Slot M N) (p o : ℕ) (y : Slot M N) :=
  (y.2.1 = left ∧ y.2.2.2 = N.init ∧
    M.move n z (resetQ M x.1 y.1 x.2.2.1) p o y.2.2.1) ∨
  (y.2.1 = right ∧ y.2.2.1 = M.init ∧
    N.move n z (resetQ N x.1 y.1 x.2.2.2) p o y.2.2.2) ∨
  (y.2.1 = spent ∧ o = b ∧ y.2.2 = (M.init,N.init))
def fork (M N : Machine) (h b d : ℕ) : Machine where
  Q := Slot M N
  init := (0,free,M.init,N.init)
  box n := Set.Iic n ×ˢ Set.univ ×ˢ M.box n ×ˢ N.box n
  finite n := (Set.finite_Iic n).prod (Set.finite_univ.prod ((M.finite n).prod (N.finite n)))
  move n z x p o y :=
    p ≤ h ∧ x.1 + charge x.2.1 y.2.1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ y.1 ≤ n ∧
    (∀ t, z = some t → y.2.1 = select x.2.1 p t h d ∧ y.1 = x.1 + charge x.2.1 y.2.1) ∧
    arm M N b n z x p o y
  inv p t i x :=
    Credit p t h d i x.1 x.2.1 ∧ M.inv p t i x.2.2.1 ∧ N.inv p t i x.2.2.2
end Parity   end   section   namespace Parity
def build (b : ℕ) : ℕ → ℕ → ℕ → Machine
  | 0, _, _ => dead
  | _+1, 0, _ => dead
  | _+1, _+1, 0 => dead
  | k+1, h+1, d+1 =>
    if d < b then dead else
    if d % 2 = 1 ∨ h % 2 = 0 then loop (build b k (subH h d) (subD d)) h d
    else fork (build b k h (d+1)) (build b k (h+1) d) h b d
def monitor (h b d : ℕ) := build b (h+1+(d+1)) (h+1) (d+1)
theorem monitor_sound {h b d n : ℕ} {p o : ℕ → ℕ} {x : ℕ → (monitor h b d).Q}
    (start : x 0 = (monitor h b d).init)
    (steps : ∀ i, (monitor h b d).move n none (x i) (p i) (o i) (x (i+1))) :
    Wins o → Wins p := by sorry
variable {D S Q R : Type}
def Carries (A : TreeAut D S Q) (M : Machine) (n : ℕ) (T : List D → S) :=
  ∃ (r : List D → Q) (x : List D → M.Q) (o : List D → ℕ), Run A T r ∧
    x [] = M.init ∧
    (∀ v, ∃ y, M.move n none (x v) (A.color (r v)) (o v) y ∧ ∀ c, x (c :: v) = y) ∧
    AllWin o
theorem monitor_complete [Nonempty D] [Fintype Q] [Fintype R]
    {A : TreeAut D S Q} {B : TreeAut D S R} {g : GuideFn D S Q R}
    {h b d : ℕ} (guide : Guide A B g) (top : ∀ q, A.color q ≤ h) (target : Uses B b d)
    {T : List D → S} (inB : Lang B T) :
    Carries A (monitor h b d) (3*(Fintype.card Q * Fintype.card R)+2) T := by sorry
end Parity   end   section   namespace Parity
abbrev Answers (D Q K P : Type) := Q → K → (D → Q) → P → D × K
end Parity   end   section   namespace Parity   open Mode
variable {A : Type} {T U : Term A} {p : A → ℕ} {h d b n : ℕ}
def emptyTerm (A : Type) : Term A := .leaf (fun _ => False) 0
def repeatTerm (p : A → ℕ) (T : Term A) (h d : ℕ) : Term A :=
  .restart (fun a => p a ≤ h ∧ fire h d (p a) none) d (.count T)
def alternatives (p : A → ℕ) (T U : Term A) (h b : ℕ) : Term A :=
  .sum T (.sum U (.leaf (fun a => p a ≤ h) b))
end Parity   end   section   namespace Parity   open Mode
variable {A : Type} {p : A → ℕ} {h d b n : ℕ}
def syntaxOf (p : A → ℕ) (b : ℕ) : ℕ → ℕ → ℕ → Term A :=
  Nat.rec (fun _ _ => emptyTerm A) fun _ rec h d =>
    Nat.casesOn h (emptyTerm A) fun h' =>
      Nat.casesOn d (emptyTerm A) fun d' =>
        if d' < b then emptyTerm A else
        if d' % 2 = 1 ∨ h' % 2 = 0 then repeatTerm p (rec (subH h' d') (subD d')) h' d'
        else .count (alternatives p (rec h' (d'+1)) (rec (h'+1) d') h' b)
theorem syntaxOf_step (p : A → ℕ) (b k h d : ℕ) :
    syntaxOf p b (k+1) (h+1) (d+1) =
      (if d < b then emptyTerm A else
       if d % 2 = 1 ∨ h % 2 = 0 then repeatTerm p (syntaxOf p b k (subH h d) (subD d)) h d
       else .count (alternatives p (syntaxOf p b k h (d+1)) (syntaxOf p b k (h+1) d) h b)) := rfl
def monitorTerm (p : A → ℕ) (h b d : ℕ) := syntaxOf p b (h+1+(d+1)) (h+1) (d+1)
end Parity   end   section   namespace Parity   open scoped Classical
abbrev Action (D Q : Type) := Q × (D → Q)
variable {D S Q : Type} {A : TreeAut D S Q}
def readColor (A : TreeAut D S Q) (a : Action D Q) := A.color a.1
def gameTerm (A : TreeAut D S Q) := monitorTerm (readColor A)
end Parity   end   section   namespace Parity   namespace Pipeline
variable {A : Type}
def CellsOf : Term A → Type :=
  Term.rec.{2} (fun _ _ => Empty) (fun _ _ a b => Sum a b) (fun _ a => Option a) (fun _ _ _ a => a)
def States : Term A → Type :=
  Term.rec.{2} (fun _ _ => Bool) (fun _ _ a b => Option Bool × a × b) (fun _ a => a) (fun _ _ _ a => a)
def beginAt : (T : Term A) → States T :=
  termRec (C := States) (fun _ _ => false) (fun _ _ a b => (none,a,b)) (fun _ a => a)
    (fun _ _ _ a => a)
inductive Op where
  | idle | inc | clear | one
  deriving DecidableEq
def wipe : Op → Op
  | .idle | .clear => .clear
  | .inc | .one => .one
def actions : (T : Term A) → Offer T → CellsOf T → Op :=
  termRec (C := fun T => Offer T → CellsOf T → Op)
    (fun _ _ _ _ => .idle)
    (fun _ _ a b (m : Offer _ ⊕ Offer _) => Sum.elim
      (fun u => Sum.elim (a u) (fun _ => .idle))
      (fun v => Sum.elim (fun _ => .idle) (b v)) m)
    (fun _ a (m : Bool × Offer _) =>
      if m.1 then fun z => Option.elim z Op.inc (fun i => wipe (a m.2 i))
      else fun z => Option.elim z Op.idle (a m.2))
    (fun _ _ _ a (m : Option (Offer _)) => Option.elim m (fun _ => .clear) a)
def control : (T : Term A) → States T → Offer T → States T
  | .leaf .., _, _ => true
  | .sum T U, s, m => Sum.elim
    (fun a => (some false,control T s.2.1 a,s.2.2))
    (fun b => (some true,s.2.1,control U s.2.2 b)) m
  | .count T, s, m => control T (if m.1 then beginAt T else s) m.2
  | .restart _ _ T, s, m => Option.elim m (beginAt T) (control T s)
def permits (a : A) : (T : Term A) → States T → Offer T → Prop
  | .leaf g _, s, _ => s = false ∧ g a
  | .sum T U, s, m => Sum.elim
    (fun b => s.1 ≠ some true ∧ permits a T s.2.1 b)
    (fun b => s.1 ≠ some false ∧ permits a U s.2.2 b) m
  | .count T, s, m => permits a T (if m.1 then beginAt T else s) m.2
  | .restart g _ T, s, m => Option.elim m (g a) (permits a T s)
end Pipeline   end Parity   end   section   namespace Parity
variable {G : Type} [Monoid G]
def Below (f g : G) := ∃ a b : G, f = a * g * b
end Parity   end   section   namespace Parity
abbrev Label (C : Type) (r : ℕ) := Fin (r+1) × (C → Fin 3)
def fin3_zero : Fin 3 := ⟨0,Nat.zero_lt_succ 2⟩
def fin3_one : Fin 3 := ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def fin3_two : Fin 3 := ⟨2,Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
@[instance_reducible]
def labelSupInst (C : Type) (r : ℕ) : SemilatticeSup (Fin (r+1) × (C → Fin 3)) := inferInstance
@[instance_reducible]
def labelBotInst (C : Type) (r : ℕ) : OrderBot (Fin (r+1) × (C → Fin 3)) := inferInstance
instance (priority := high) labelSup (C : Type) (r : ℕ) : SemilatticeSup (Label C r) :=
  labelSupInst C r
instance (priority := high) labelBot (C : Type) (r : ℕ) : OrderBot (Label C r) :=
  labelBotInst C r
structure Mat (Q L : Type) where
  edge : Q → Q → L → Prop
variable {Q L : Type}
theorem mat_ext {a b : Mat Q L} (h : ∀ p q l, a.edge p q l ↔ b.edge p q l) : a = b := by
  cases a
  cases b
  exact congrArg Mat.mk (funext fun p => funext fun q => funext fun l => propext (h p q l))
instance [Finite Q] [Finite L] : Finite (Mat Q L) :=
  Finite.of_injective Mat.edge (fun a b h => mat_ext (by rw [h]; simp))
variable [SemilatticeSup L] [OrderBot L]
def compose (a b : Mat Q L) : Mat Q L :=
  ⟨fun p q l => ∃ m u v, a.edge p m u ∧ b.edge m q v ∧ l = u ⊔ v⟩
def diag : Mat Q L := ⟨fun p q l => p = q ∧ l = ⊥⟩
instance : Monoid (Mat Q L) where
  mul := compose
  one := diag
  mul_assoc a b c := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨i,_,w,⟨j,u,v,A,B,rfl⟩,C,rfl⟩
      exact ⟨j,u,v ⊔ w,A,⟨i,v,w,B,C,rfl⟩,sup_assoc ..⟩
    · rintro ⟨j,u,_,A,⟨i,v,w,B,C,rfl⟩,rfl⟩
      exact ⟨i,u ⊔ v,w,⟨j,u,v,A,B,rfl⟩,C,(sup_assoc ..).symm⟩
  one_mul a := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨_,_,u,⟨rfl,rfl⟩,e,rfl⟩
      simpa
    · exact fun e => ⟨p,⊥,l,⟨rfl,rfl⟩,e,(bot_sup_eq l).symm⟩
  mul_one a := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨_,u,_,e,⟨rfl,rfl⟩,rfl⟩
      simpa
    · exact fun e => ⟨q,l,⊥,e,⟨rfl,rfl⟩,(sup_bot_eq l).symm⟩
variable {f g a b : Mat Q L} {p q z : Q}
def loops (P : L → Prop) (a : Mat Q L) : Mat Q L :=
  ⟨fun p q l => p = q ∧ a.edge p q l ∧ P l⟩
end Parity   end   section   namespace Parity
abbrev Letter (Q C : Type) (r : ℕ) := Mat Q (Label C r)
end Parity   end   section   namespace Parity   namespace Pipeline
def nextSide (b : Bool) : Op → Bool
  | .one => !b
  | _ => b
def instruction (b t : Bool) (op : Op) : Fin 3 :=
  Op.casesOn op
    fin3_zero
    (if t = b then fin3_one else fin3_zero)
    fin3_two
    (if t = b then fin3_two else fin3_one)
variable {A C : Type}
abbrev MainState (T : Term A) := States T × (CellsOf T → Bool)
def boot (T : Term A) : MainState T := (beginAt T,fun _ => false)
def runStep (T : Term A) (s : MainState T) (m : Offer T) : MainState T :=
  (control T s.1 m,fun i => nextSide (s.2 i) (actions T m i))
def emitOps (T : Term A) (s : MainState T) (m : Offer T) (x : CellsOf T × Bool) :=
  instruction (s.2 x.1) x.2 (actions T m x.1)
end Pipeline   end Parity   end   section   namespace Parity
structure Reader (A Z : Type) where
  start : Z
  step : Z → A → Z
  accept : Z → Bool
variable {A Y Z : Type}
def scanWord (M : Reader A Z) (w : List A) := w.foldl M.step M.start
def seedSet (b : Bool) (z : Z) : Finset Z := if b then {z} else ∅
def concatenate [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) :
    Reader A (Y × Finset Z) where
  start := (M.start,seedSet (M.accept M.start) N.start)
  step p a :=
    let q := M.step p.1 a
    (q,seedSet (M.accept q) N.start ∪ p.2.image (fun z => N.step z a))
  accept p := decide (∃ z ∈ p.2, N.accept z = true)
variable {G : Type} [Monoid G] [DecidableEq G]
def productReader (x : G) (required : Bool) : Reader G (G × Bool) where
  start := (1,false)
  step u a := (u.1*a,true)
  accept u := decide (u.1 = x) && (!required || u.2)
abbrev FactorMemory (G : Type) :=
  ((((G × Bool) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)
def factorReader (x f y : G) : Reader G (FactorMemory G) :=
  let H := productReader f true
  concatenate (concatenate (concatenate (concatenate (productReader x false) H) H) H)
    (productReader y false)
end Parity   end   section   namespace Parity
structure Bits (Q L : Type) where
  cell : Q → Q → L → Bool
variable {Q L : Type}
def unpack (B : Bits Q L) : Mat Q L := ⟨fun x y l => B.cell x y l = true⟩
theorem bits_injective : Function.Injective (@unpack Q L) := by
  rintro ⟨A⟩ ⟨B⟩ e
  apply congrArg Bits.mk
  funext x y l
  apply Bool.eq_iff_iff.mpr
  exact Iff.of_eq (congrArg (fun M => M.edge x y l) e)
instance [Finite Q] [Finite L] : Finite (Bits Q L) :=
  Finite.of_injective unpack bits_injective
instance instDecidableEqBits [Fintype Q] [Fintype L] : DecidableEq (Bits Q L) := fun x y =>
  decidable_of_iff (x.cell = y.cell) ⟨fun e => by cases x; cases y; congr,congrArg Bits.cell⟩
variable [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L]
def bitsOne : Bits Q L := ⟨fun x y l => decide (x = y ∧ l = ⊥)⟩
def bitsMul (a b : Bits Q L) : Bits Q L :=
  ⟨fun x y l => decide (∃ m u v, a.cell x m u = true ∧ b.cell m y v = true ∧ l = u ⊔ v)⟩
omit [Fintype Q] [Fintype L] in
theorem unpack_one : unpack (bitsOne : Bits Q L) = 1 := by
  apply mat_ext
  intro p q l
  exact decide_eq_true_iff ..
omit [DecidableEq Q] in
theorem unpack_mul (a b : Bits Q L) : unpack (bitsMul a b) = unpack a * unpack b := by
  apply mat_ext
  intro p q l
  exact decide_eq_true_iff ..
instance instMonoidBits : Monoid (Bits Q L) where
  one := bitsOne
  mul := bitsMul
  one_mul a := bits_injective (show unpack (bitsMul bitsOne a) = _ by
    rw [unpack_mul,unpack_one,one_mul])
  mul_one a := bits_injective (show unpack (bitsMul a bitsOne) = _ by
    rw [unpack_mul,unpack_one,mul_one])
  mul_assoc a b c := bits_injective (show unpack (bitsMul (bitsMul a b) c) =
      unpack (bitsMul a (bitsMul b c)) by simp only [unpack_mul,mul_assoc])
def bitsSharp (test : L → Bool) (f : Bits Q L) :=
  let loops : Bits Q L := ⟨fun x y l => (x == y) && f.cell x y l && test l⟩
  f * loops * f
def noInc {C : Type} [Fintype C] {r : ℕ} (l : Label C r) :=
  decide (∀ c, l.2 c ≠ fin3_one)
end Parity   end   section   namespace Parity   namespace Pipeline
variable {G : Type} [Monoid G]
variable [Fintype G] [DecidableEq G]
instance (x y : G) : Decidable (Below x y) :=
  inferInstanceAs (Decidable (∃ a b : G, x = a * y * b))
def ideal (x : G) := Finset.univ.filter (fun y => Below y x)
def size (x : G) := (ideal x).card
variable {Q C L : Type} {r : ℕ}
def bitEquiv : (Q → Q → L → Bool) ≃ Bits Q L := ⟨Bits.mk,Bits.cell,fun _ => rfl,fun _ => rfl⟩
instance instFintypeBits [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] : Fintype (Bits Q L) :=
  Fintype.ofEquiv _ bitEquiv
variable [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
abbrev B (Q C : Type) (r : ℕ) := Bits Q (Label C r)
instance (priority := high) bFintype (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : Fintype (B Q C r) :=
  @instFintypeBits Q (Label C r) _ _ _ _
instance (priority := high) bDecEq (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : DecidableEq (B Q C r) :=
  @instDecidableEqBits Q (Label C r) _ _
instance (priority := high) bMonoid (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : Monoid (B Q C r) :=
  @instMonoidBits Q (Label C r) _ _ _ _ _ _
def unstable (x : B Q C r) :=
  ∃ f, Below x f ∧ Below f x ∧ f*f = f ∧ bitsSharp noInc f ≠ f
instance (x : B Q C r) : Decidable (unstable x) := by
  unfold unstable
  apply Fintype.decidableExistsFintype
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {G : Type} [Monoid G] [Finite G] {x y a p : G}
def Return (p a x : G) := p*x = p ∧ Below x p ∧ Below a x ∧ ∃ z, x = a*z
instance [Fintype G] [DecidableEq G] (p a x : G) : Decidable (Return p a x) := by
  unfold Return
  infer_instance
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
def Hit (start : Q) (pre p a : B Q C r) :=
  ¬ unstable p ∧ ∃ x, Return p a x ∧ ∃ q l u,
    pre.cell start q l = true ∧ x.cell q q u = true ∧ noInc u = true ∧
    0 < u.1.val ∧ (u.1.val-1)%2 = 0
instance (start : Q) (pre p a : B Q C r) : Decidable (Hit start pre p a) := by
  unfold Hit
  refine @instDecidableAnd _ _ inferInstance ?_
  apply Fintype.decidableExistsFintype
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
abbrev Parcel (Q C : Type) (r : ℕ) := List (Letter Q C r) × B Q C r
abbrev Batch (Q C : Type) (r : ℕ) := List (Parcel Q C r)
local notation "W" => Batch Q C r
def seq (l : W) := l.map Prod.snd
def value (l : W) := (seq l).prod
end Pipeline   end Parity   end   section   namespace Parity
variable {X A D : Type} {x : X}
def expand (F : (X → Bool) → X → Bool) (p : X → Bool) (x : X) := p x || F p x
def saturate (F : (X → Bool) → X → Bool) : ℕ → (X → Bool) → X → Bool
  | 0, p => p
  | m+1, p => saturate F m (expand F p)
end Parity   end   section   namespace Parity   namespace Pipeline
abbrev Request (G : Type) := Option (G × G × G)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r
local notation "W" => Batch Q C r
abbrev Bank (G : Type) := G × (G → G → G → FactorMemory G)
def bank (l : W) : Bank M :=
  (value l,fun x f y => scanWord (factorReader x f y) (seq l))
def add (b : Bank M) (a : M) : Bank M :=
  (b.1 * a,fun x f y => (factorReader x f y).step (b.2 x f y) a)
def Can (b : Bank M) (x f y : M) :=
  f*f = f ∧ Below b.1 f ∧ Below f b.1 ∧ (factorReader x f y).accept (b.2 x f y) = true
instance (b : Bank M) (x f y : M) : Decidable (Can b x f y) := by unfold Can; infer_instance
def emit (m : ℕ) (b : Bank M) (d : Request M) : Option M :=
  if size b.1 < m then some b.1 else
  match d with
  | none => none
  | some (x,f,y) =>
    if unstable b.1 ∧ Can b x f y then some (x * bitsSharp noInc f * y) else none
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r
def Tower (A : Type) : ℕ → Type :=
  Nat.rec.{2} Unit fun _ prev => A × prev
instance {A : Type} [Fintype A] : (m : ℕ) → Fintype (Tower A m) :=
  Nat.rec (motive := fun m => Fintype (Tower A m)) (inferInstanceAs (Fintype Unit))
    (fun _ rec => @instFintypeProd A _ _ rec)
def fill {A : Type} (a : A) : (m : ℕ) → Tower A m :=
  Nat.rec (motive := fun m => Tower A m) () (fun _ rec => (a,rec))
def summarize : {m : ℕ} → Tower (Bank M) m → M
  | 0, _ => 1
  | _+1, (b,t) => summarize t * b.1
def pulse (p : Q) (j : ℕ) (pre b a : M) : ℕ := if Hit p pre b a then 2*j+2 else 2*j+1
def cascade (p : Q) (j : ℕ) : {m : ℕ} → Tower (Bank M) m → M → Tower (Request M) m →
    Tower (Bank M) m × ℕ
  | 0, _, _, _ => ((),2*j+1)
  | m+1, (b,t), a, (d,s) =>
    let c := add b a
    match emit (m+1) c d with
    | none => ((c,t),pulse p j (summarize t * b.1) b.1 a)
    | some z =>
      let u := cascade p (j+1) t z s
      ((bank [],u.1),u.2)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
abbrev Depth (Q C : Type) (r : ℕ) [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] :=
  Fintype.card (B Q C r)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {X A D : Type} [Fintype X] [Fintype A] [Fintype D]
def computeParity (enabled : X → A → Bool) : ℕ → Contest X A D → X → Bool
  | 0, G => fun x => decide (∃ a, enabled x a = true ∧ ∀ d, G.result x a d = some true)
  | k+1, G =>
    let b := decide (k % 2 = 0)
    let F := fun p x =>
      computeParity enabled k (ceilingGame G k b (fun z => p z = true)) x == (!b)
    let bad := saturate F (Fintype.card X) (fun _ => false)
    fun x => if bad x then !b else b
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r
structure WordGame (X A D Q C : Type) (r : ℕ) where
  root : X
  start : Q
  next : X → A → D → X
  letter : X → A → D → B Q C r
  positive : ∀ x a d u v l, (letter x a d).cell u v l = true → 0 < l.1.val
variable {X A D : Type} (G : WordGame X A D Q C r)
local notation "N" => Depth Q C r
local notation "Light" => Tower (Bank (B Q C r)) (Depth Q C r)
local notation "Plan" => Tower (Request (B Q C r)) (Depth Q C r)
local notation "Color" => Fin (2 * Depth Q C r + 1)
local notation "Pos" => X × Light × Color
local notation "Act" => Color × A × (D → Plan)
def clip (n : ℕ) (k : ℕ) : Fin (n+1) := ⟨min k n,Nat.lt_succ_of_le (min_le_right ..)⟩
def game : Contest (Pos) (Act) D where
  legal x a := a.1 = x.2.2
  next x a d :=
    let out := cascade G.start 0 x.2.1 (G.letter x.1 a.2.1 d) (a.2.2 d)
    (G.next x.1 a.2.1 d,out.1,clip (2*N) out.2)
  color a := a.1.val
  result _ _ _ := none
def root : Pos := (G.root,fill (bank []) N,clip _ 0)
abbrev enumerateMaps (Y T : Type) [Fintype Y] [Fintype T] [DecidableEq Y] :
    Fintype (Y → T) := Pi.instFintype
instance : Fintype (Bank M) :=
  let f := enumerateMaps M (FactorMemory M)
  let g := @enumerateMaps M (M → FactorMemory M) _ f _
  let h := @enumerateMaps M (M → M → FactorMemory M) _ g _
  @instFintypeProd _ _ _ h
instance [Fintype D] [DecidableEq D] : Fintype (D → Plan) := enumerateMaps _ _
def decideGame [Fintype X] [Fintype A] [Fintype D] [DecidableEq D] :=
  computeParity (fun x a => decide (a.1 = x.2.2)) (2*N+1) (game G) (root G)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
structure Scanner (A S : Type) (r : ℕ) where
  init : S
  step : S → A → S
  color : S → Fin r
structure Choices (A Q : Type) (r : ℕ) where
  init : Q
  step : Q → A → Q → Fin r → Bool
variable {Q A S : Type} {r : ℕ}
def relation (F : Choices A Q r) (a : A) : B Q Empty r :=
  ⟨fun p q l => decide (∃ k, F.step p a q k = true ∧ l.1.val = k.val + 1)⟩
variable [Fintype Q] [DecidableEq Q]
local notation "N" => Depth Q Empty r
abbrev Atlas (Q : Type) (r : ℕ) [Fintype Q] [DecidableEq Q] :=
  Tower (Bank (B Q Empty r)) (Depth Q Empty r) × Fin (2*Depth Q Empty r+1)
def determinize (F : Choices A Q r) : Scanner A (Atlas Q r) (2*N+1) where
  init := (fill (bank []) N,clip _ 0)
  step u a :=
    let out := cascade F.init 0 u.1 (relation F a) (fill none N)
    (out.1,clip (2*N) out.2)
  color u := u.2
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {Q C : Type} {r : ℕ} [Fintype C] [DecidableEq C]
structure Replies (X O D Q C : Type) (r : ℕ) where
  init : X
  first : Q
  next : X → O → D → X
  letter : X → O → D → B Q C r
  positive : ∀ x a d p q l, (letter x a d).cell p q l = true → 0 < l.1.val
variable {X O D : Type} (R : Replies X O D Q C r)
def asGame : WordGame X (O → D) O Q C r where
  root := R.init
  start := R.first
  next x f a := R.next x a (f a)
  letter x f a := R.letter x a (f a)
  positive _ _ _ := R.positive _ _ _
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
structure Pairs (A I : Type) where
  green : I → A → Bool
  red : I → A → Bool
variable {A I Q D S : Type} (P : Pairs A I)
def Meets (w : ℕ → A) := ∃ i, Often (fun j => P.green i (w j) = true) ∧
  ∃ b, ∀ j ≥ b, P.red i (w j) = false
def mark (i : I) (a : A) : Fin 4 := if P.red i a then 3 else if P.green i a then 2 else 1
def pairChoices [DecidableEq I] : Choices A (Option I) 4 where
  init := none
  step q a t l :=
    match t with
    | none => false
    | some i => decide ((q = none ∨ q = some i) ∧ l = mark P i a)
def RabinLang (R : TreeAut D S Q) (F : Pairs Q I) (t : List D → S) :=
  ∃ y, Run R t y ∧ ∀ u, Branch u → Meets F (y ∘ u)
variable [Fintype I] [DecidableEq I]
def toParity (R : TreeAut D S Q) (F : Pairs Q I) :
    TreeAut D S (Q × Atlas (Option I) 4) :=
  let T := determinize (pairChoices F)
  { start := (R.start,T.init)
    color := fun q => (T.color q.2).val
    edge := fun q a f => R.edge q.1 a (fun d => (f d).1) ∧
      ∀ d, (f d).2 = T.step q.2 q.1 }
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline   open scoped Classical
variable {A D S Q R : Type}
abbrev Selector (D Q : Type) := Q → (D → Q) → D
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
structure Program (D S Q : Type) (r : ℕ) where
  aut : TreeAut D S Q
  test : Q → S → (D → Q) → Bool
  correct : ∀ q a t, test q a t = true ↔ aut.edge q a t
  bound : ∀ q, aut.color q < r
variable {D S Q : Type} {r : ℕ}
instance towerDec {Y : Type} [DecidableEq Y] : (k : ℕ) → DecidableEq (Tower Y k) :=
  Nat.rec (motive := fun k => DecidableEq (Tower Y k)) (inferInstanceAs (DecidableEq Unit))
    (fun k rec =>
      letI : DecidableEq (Tower Y k) := rec
      inferInstanceAs (DecidableEq (Y × Tower Y k)))
abbrev mapDec (X Y : Type) [Fintype X] [DecidableEq Y] : DecidableEq (X → Y) :=
  fun a b => decidable_of_iff (∀ x, a x = b x) ⟨fun h => funext h,congrFun⟩
set_option synthInstance.maxSize 2048 in
abbrev bankDec (M : Type) [Fintype M] [DecidableEq M] : DecidableEq (Bank M) := by
  let f : DecidableEq (FactorMemory M) := by unfold FactorMemory; infer_instance
  let a := @mapDec M _ _ f
  let b := @mapDec M _ _ a
  let c := @mapDec M _ _ b
  exact inferInstanceAs (DecidableEq (M × (M → M → M → FactorMemory M)))
instance atlasDec [Fintype Q] [DecidableEq Q] : DecidableEq (Atlas Q r) :=
  let _ : DecidableEq (Bank (B Q Empty r)) := bankDec _
  inferInstanceAs (DecidableEq (_ × Fin _))
abbrev Signal (D S Q : Type) := S × Selector D Q × D
variable [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] (G : Program D S Q r)
def privatePath : Choices (Signal D S Q) Q r where
  init := G.aut.start
  step q s y k := decide (G.aut.color q = k.val ∧ ∃ v, G.test q s.1 v = true ∧
    s.2.1 q v = s.2.2 ∧ y = v s.2.2)
def reader := determinize (privatePath G)
def send (q : Atlas Q r) (a : S) (f : Selector D Q) (d : D) :=
  (reader G).step q (a,f,d)
def dualAut : TreeAut D S (Atlas Q r) where
  start := (reader G).init
  color z := ((reader G).color z).val + 1
  edge z a y := ∃ f, y = send G z a f
instance selectorEnum : Fintype (Selector D Q) :=
  let g := enumerateMaps (D → Q) D
  @enumerateMaps Q _ _ g _
def dual : Program D S (Atlas Q r) (2*Depth Q Empty r+2) where
  aut := dualAut G
  test z a y := decide (∃ f, y = send G z a f)
  correct _ _ _ := decide_eq_true_iff ..
  bound z := Nat.succ_lt_succ ((reader G).color z).isLt
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {U C : Type} {r n : ℕ}
abbrev Alt (U : Type) := Option (Option U)
def choice (q : U) (b : B U C r) (e : Fin r) : B (Alt U) C r :=
  ⟨fun s t l => match t with
    | none => false
    | some none => match s with
      | some (some _) => false
      | _ => decide (l.1.val = e.val + 1)
    | some (some v) => match s with
      | none => b.cell q v l
      | some none => false
      | some (some u) => b.cell u v l⟩
theorem choice_pos (q : U) (b : B U C r) (e : Fin r)
    (pos : ∀ x y l, b.cell x y l = true → 0 < l.1.val) :
    ∀ x y l, (choice q b e).cell x y l = true → 0 < l.1.val := by
  rintro (_|(_|x)) (_|(_|y)) l h <;> simp [choice] at h <;> first | exact pos _ _ _ h | exact h ▸ Nat.zero_lt_succ _
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {A : Type}
structure EnumData (X : Type) where
  items : Fintype X
  equal : DecidableEq X
def enumeration (X : Type) [Fintype X] [DecidableEq X] : EnumData X := ⟨inferInstance,inferInstance⟩
def pairData {X Y : Type} (x : EnumData X) (y : EnumData Y) : EnumData (X × Y) :=
  let _ := x.items
  let _ := y.items
  let _ := x.equal
  let _ := y.equal
  enumeration _
def sumData {X Y : Type} (x : EnumData X) (y : EnumData Y) : EnumData (X ⊕ Y) :=
  let _ := x.items
  let _ := y.items
  let _ := x.equal
  let _ := y.equal
  enumeration _
def optionData {X : Type} (x : EnumData X) : EnumData (Option X) :=
  let _ := x.items
  let _ := x.equal
  enumeration _
def registersData : (T : Term A) → EnumData (CellsOf T) :=
  termRec (C := fun T => EnumData (CellsOf T)) (fun _ _ => enumeration Empty)
    (fun _ _ a b => sumData a b) (fun _ a => optionData a) (fun _ _ _ a => a)
def stateData : (T : Term A) → EnumData (States T) :=
  termRec (C := fun T => EnumData (States T)) (fun _ _ => enumeration Bool)
    (fun _ _ a b => pairData (enumeration (Option Bool)) (pairData a b))
    (fun _ a => a) (fun _ _ _ a => a)
def offerData : (T : Term A) → EnumData (Offer T) :=
  termRec (C := fun T => EnumData (Offer T)) (fun _ _ => enumeration Unit)
    (fun _ _ a b => sumData a b) (fun _ a => pairData (enumeration Bool) a)
    (fun _ _ _ a => optionData a)
structure Pointed (X : Type) extends EnumData X where
  pick : X
def points {X Y : Type} (x : Pointed X) (y : Pointed Y) : Pointed (X × Y) :=
  ⟨pairData x.toEnumData y.toEnumData,(x.pick,y.pick)⟩
def pointedCells {X : Type} (x : Pointed X) : (w : ℕ) → Pointed (Cells X w) :=
  Nat.rec (motive := fun w => Pointed (Cells X w)) ⟨enumeration Unit,()⟩
    (fun _ rec => points ⟨enumeration (Fin 6),⟨0,Nat.zero_lt_succ 5⟩⟩ (points x rec))
def slotsData (w : ℕ) : (T : Term A) → Pointed (widthSlots w T) :=
  termRec (C := fun T => Pointed (widthSlots w T)) (fun _ _ => ⟨enumeration Unit,()⟩)
    (fun _ _ a b => points a b) (fun _ a => points ⟨enumeration Bool,false⟩ a)
    (fun _ e _ a => by
      rw [widthSlots_restart]
      split
      · exact pointedCells a w
      · exact a)
instance (T : Term A) : Fintype (CellsOf T) := (registersData T).items
instance (T : Term A) : DecidableEq (CellsOf T) := (registersData T).equal
instance (T : Term A) : Fintype (States T) := (stateData T).items
instance (T : Term A) : DecidableEq (States T) := (stateData T).equal
instance (T : Term A) : Fintype (Offer T) := (offerData T).items
instance (T : Term A) : DecidableEq (Offer T) := (offerData T).equal
instance (w : ℕ) (T : Term A) : Fintype (widthSlots w T) := (slotsData w T).items
instance (w : ℕ) (T : Term A) : DecidableEq (widthSlots w T) := (slotsData w T).equal
def GuardsOf : Term A → Type :=
  Term.rec.{2} (fun g _ => DecidablePred g) (fun _ _ a b => a × b) (fun _ a => a) (fun g _ _ a => DecidablePred g × a)
def allows (a : A) : (T : Term A) → GuardsOf T → (s : States T) → (m : Offer T) →
    Decidable (permits a T s m)
  | .leaf g _, h, s, _ => by
    change Decidable (s = false ∧ g a)
    exact @instDecidableAnd _ _ (Bool.decEq s false) (h a)
  | .sum T U, h, s, .inl l => by
    let _ := allows a T h.1 s.2.1 l
    change Decidable (s.1 ≠ some true ∧ permits a T s.2.1 l)
    infer_instance
  | .sum T U, h, s, .inr l => by
    let _ := allows a U h.2 s.2.2 l
    change Decidable (s.1 ≠ some false ∧ permits a U s.2.2 l)
    infer_instance
  | .count T, h, s, m => allows a T h (if m.1 then beginAt T else s) m.2
  | .restart _ _ _, h, _, none => h.1 a
  | .restart _ _ T, h, s, some l => allows a T h.2 s l
def programGuards (p : A → ℕ) (b : ℕ) : (k h d : ℕ) → GuardsOf (syntaxOf p b k h d) :=
  Nat.rec (motive := fun k => ∀ h d, GuardsOf (syntaxOf p b k h d)) (fun _ _ _ => isFalse id)
    fun k rec h d =>
      Nat.casesOn (motive := fun h => GuardsOf (syntaxOf p b (k+1) h d)) h (fun _ => isFalse id)
        fun h' =>
          Nat.casesOn (motive := fun d => GuardsOf (syntaxOf p b (k+1) (h'+1) d)) d (fun _ => isFalse id)
            fun d' => by
              rw [syntaxOf_step]
              split
              · exact fun _ => isFalse id
              split
              · refine ⟨?_,rec (subH h' d') (subD d')⟩
                intro a
                apply decidable_of_iff (p a ≤ h' ∧ (d'%2 = 1 ∨ d'%2 = 0 ∧ p a = h'))
                simp [fire]
              · exact ⟨rec h' (d'+1),rec (h'+1) d',fun _ => inferInstance⟩
def gameGuards {D S Q : Type} (G : TreeAut D S Q) (h b d : ℕ) : GuardsOf (gameTerm G h b d) :=
  programGuards (readColor G) b (h+1+(d+1)) (h+1) (d+1)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {D S Q K : Type} {r n b : ℕ}
abbrev News (D S Q K : Type) (T : Term (Action D Q)) :=
  S × (D → Q) × Answers D Q K (Offer T)
abbrev Agent (Q K : Type) {D : Type} (T : Term (Action D Q)) :=
  Q × K × MainState T
abbrev Registers {Q D : Type} (T : Term (Action D Q)) := CellsOf T × Bool
variable [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [DecidableEq K] (G : Program D S Q r) {T : Term (Action D Q)} (g : GuardsOf T)
def permitted (g : GuardsOf T) (a : Action D Q) (s : States T) (m : Offer T) :=
  @decide (permits a T s m) (allows a T g s m)
def tableWord (g : GuardsOf T) (b : ℕ) (a : News D S Q K T) (d : D) :
    B (Agent Q K T) (Registers T) b :=
  ⟨fun u v l => decide (∃ (t : D → Q) (m : Offer T),
    G.test u.1 a.1 t = true ∧ permitted g (u.1,t) u.2.2.1 m = true ∧
    a.2.2 u.1 u.2.1 t m = (d,v.2.1) ∧ v.1 = t d ∧ v.2.2 = runStep T u.2.2 m ∧
    l.1.val = output T m + 1 ∧ l.2 = emitOps T u.2.2 m)⟩
theorem table_spec (a : News D S Q K T) (d : D) (u v : Agent Q K T) (l : Label (Registers T) b) :
    (tableWord G g b a d).cell u v l = true ↔ ∃ (t : D → Q) (m : Offer T),
    G.aut.edge u.1 a.1 t ∧ permits (u.1,t) T u.2.2.1 m ∧
    a.2.2 u.1 u.2.1 t m = (d,v.2.1) ∧ v.1 = t d ∧ v.2.2 = runStep T u.2.2 m ∧
    l.1.val = output T m + 1 ∧ l.2 = emitOps T u.2.2 m := by
  have e : ∀ a s m, permitted g a s m = true ↔ permits a T s m :=
    fun a s m => @decide_eq_true_iff _ (allows a T g s m)
  simp only [tableWord]
  rw [decide_eq_true_eq]
  simp only [e,G.correct]
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {D S Q K : Type} {r n b : ℕ} [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [DecidableEq K] (G : Program D S Q r) {T : Term (Action D Q)} (g : GuardsOf T) (k : K)
def candidate (x : Option Q) : ℕ := Option.elim x 1 G.aut.color
omit [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] in
theorem candidate_bound (x : Option Q) : candidate G x ≤ r+1 := by
  cases x with
  | none => exact Nat.le_add_left _ _
  | some q => exact (G.bound q).le.trans (Nat.le_succ _)
omit [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] in
theorem inspect_lt (b : ℕ) (x : Option Q) : candidate G x + 1 < b + r + 3 := by
  have h := Nat.add_le_add_left (candidate_bound G x) b
  rw [← Nat.add_assoc b r 1] at h
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (candidate G x) b) 1)
    (Nat.add_le_add_right h 1))
def child (x : Option Q) (a : News D S Q K T) (d : D) : Option Q :=
  x.bind fun q => if G.test q a.1 a.2.1 then some (a.2.1 d) else none
def inspect (g : GuardsOf T) (k : K) (b : ℕ) :
    Replies (Option Q) (News D S Q K T) D (Alt (Agent Q K T)) (Registers T) (b+r+3) where
  init := some G.aut.start
  first := none
  next := child G
  letter x a d := choice (G.aut.start,k,boot T) (tableWord G g (b+r+3) a d)
    ⟨candidate G x + 1, inspect_lt G b x⟩
  positive _ a d := choice_pos _ _ _ (fun p q l e =>
    let ⟨_,_,_,_,_,_,_,hlt,_⟩ := (table_spec G g a d p q l).mp e
    hlt.symm ▸ Nat.zero_lt_succ _)
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {D S Q : Type} {r b d : ℕ} [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S] (G : Program D S Q r)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
def entrance (T : Term (Action D Q)) := (slotsData (Fintype.card Q) T).pick
def inspectorGame (b d : ℕ) :=
  inspect G (gameGuards G.aut r b d) (entrance (gameTerm G.aut r b d)) (d+1)
def testGuidable (b d : ℕ) := decideGame (asGame (inspectorGame G b d))
def indexDecision (b d : ℕ) := testGuidable (dual (dual G)) b d
theorem parity_decision [Nonempty D] (bd : b ≤ d) :
    indexDecision G b d = true ↔ Feasible (Lang G.aut) b d := by sorry
end Pipeline   end Parity   end   section   namespace Parity   namespace Pipeline
variable {D S Q I : Type} {r b d : ℕ}
variable [Fintype I] [DecidableEq I]
def rabinProgram [DecidableEq D] [Fintype D] [DecidableEq Q]
    (G : Program D S Q r) (F : Pairs Q I) :
    Program D S (Q × Atlas (Option I) 4) (2*Depth (Option I) Empty 4+1) where
  aut := toParity G.aut F
  test q a v := G.test q.1 a (fun d => (v d).1) &&
    decide (∀ d, (v d).2 = (determinize (pairChoices F)).step q.2 q.1)
  correct q a v := by
    rw [Bool.and_eq_true,G.correct,decide_eq_true_eq]; rfl
  bound q := ((determinize (pairChoices F)).color q.2).isLt
inductive Input (D S Q I : Type) (r : ℕ) where
  | parity (G : Program D S Q r)
  | rabin (G : Program D S Q r) (F : Pairs Q I)
def language : Input D S Q I r → (List D → S) → Prop
  | .parity G => Lang G.aut
  | .rabin G F => RabinLang G.aut F
variable [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Nonempty D]
def decision (b d : ℕ) : Input D S Q I r → Bool
  | .parity G => indexDecision G b d
  | .rabin G F => indexDecision (rabinProgram G F) b d
theorem uniform_decision (A : Input D S Q I r) (bd : b ≤ d) :
    decision b d A = true ↔ Feasible (language A) b d := by sorry
end Pipeline   end Parity   end
