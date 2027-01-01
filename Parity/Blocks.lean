module
public import Parity.Regions

@[expose] public section
namespace Parity
open scoped Classical

structure Rule (X : Type) where
  start : X → Prop
  test : X → Bool → Prop
  keep : X → Bool → Prop

variable {X A R I K : Type} {T : Term A} {g : A → Prop} {e n : ℕ}
  {E : Arena X A R} {U : Rule X}

structure Component (E : Arena X A R) (g : A → Prop) (e : ℕ) (T : Term A)
    (n : ℕ) (I : Type) (U : Rule X) where
  table : Table X R I (.restart g e T)
  inv : X → I → Memory T → Prop
  init : ∀ x, U.start x → ∀ q, inv x (table.entry x) q
  reply : ∀ x i q a (m : Option (Offer T)), inv x i q → E.offer x a →
    enabled n a (.restart g e T) q m →
    E.ok x a (table.act x i a m).1 ∧
    ∀ y, E.dest x a (table.act x i a m).1 = some y →
      U.test y m.isNone ∧ (U.keep y m.isNone →
        inv y (table.act x i a m).2 (advance (.restart g e T) q m))
  infinite : ∀ (x : ℕ → X) (i : ℕ → I) (q : ℕ → Memory T) (a : ℕ → A)
    (m : ℕ → Option (Offer T)), inv (x 0) (i 0) (q 0) →
    (∀ j, E.offer (x j) (a j) ∧ enabled n (a j) (.restart g e T) (q j) (m j) ∧
      E.dest (x j) (a j) (table.act (x j) (i j) (a j) (m j)).1 = some (x (j+1)) ∧
      i (j+1) = (table.act (x j) (i j) (a j) (m j)).2 ∧
      q (j+1) = advance (.restart g e T) (q j) (m j) ∧ U.keep (x (j+1)) (m j).isNone) →
    ¬ Wins (fun j => output (.restart g e T) (m j))

def enlarge (B : Component E g e T n I U) (put : I → K) (get : K → I)
    (law : ∀ i, get (put i) = i) : Component E g e T n K U where
  table := ⟨fun x => put (B.table.entry x),fun x i a m =>
    let t := B.table.act x (get i) a m
    (t.1,put t.2)⟩
  inv x i := B.inv x (get i)
  init x s q := by simp only [law]; exact B.init x s q
  reply x i q a m v o l := by
    simp only [law]
    exact B.reply x (get i) q a m v o l
  infinite x i q a m v path := by
    apply B.infinite x (get ∘ i) q a m v
    intro j
    have z := path j
    exact ⟨z.1,z.2.1,z.2.2.1,(congrArg get z.2.2.2.1).trans (law _),z.2.2.2.2⟩

theorem whole (B : Component E g e T n I U) (all : ∀ y r, U.keep y r) :
    Defends E n B.table U.start (fun _ => True) B.inv := by
  refine ⟨fun x s => B.init x s _,?_,?_⟩
  · intro x i q a m v o l
    have z := B.reply x i q a m v o l
    exact ⟨z.1,fun y d => ⟨trivial,(z.2 y d).2 (all _ _)⟩⟩
  · intro x i q a m v path
    apply B.infinite x i q a m v
    intro j
    obtain ⟨o,l,d,u,w⟩ := path j
    exact ⟨o,l,d,u,w,all _ _⟩

theorem single_body [Nonempty R] {S P H B : X → Prop}
    {F : Table X R I T} {J : X → I → Memory T → Prop}
    (d : Defends E n F S (fun y => P y ∧ H y) J)
    (sub : ∀ x, S x → P x)
    (answer : ∀ x a, P x → E.offer x a → g a →
      ∃ z, E.ok x a z ∧ ∀ y, E.dest x a z = some y → B y) :
    Nonempty (Component E g e T n I
      ⟨S,fun y r => if r then B y else H y,fun _ r => r = false⟩) := by
  have aux : ∀ x a, ∃ z, P x → E.offer x a → g a →
      E.ok x a z ∧ ∀ y, E.dest x a z = some y → B y := by
    intro x a
    by_cases c : P x ∧ E.offer x a ∧ g a
    · obtain ⟨z,h⟩ := answer x a c.1 c.2.1 c.2.2
      exact ⟨z,fun _ _ _ => h⟩
    · exact ⟨Classical.arbitrary R,fun p o l => False.elim (c ⟨p,o,l⟩)⟩
  choose r hr using aux
  refine ⟨⟨closeLoop g e r F E,fun x i q => P x ∧ simulation T J x i q,
    fun x s q => ⟨sub x s,_,d.init x s,fresh_ahead T q⟩,?_,?_⟩⟩
  · intro x i q a m v o l
    cases m with
    | none =>
      have z := hr x a v.1 o l
      exact ⟨z.1,fun y u => ⟨z.2 y u,fun t => by cases t⟩⟩
    | some m =>
      have z := (simulated_defense d).reply x i q a m v.2 o l
      exact ⟨z.1,fun y u => ⟨(z.2 y u).1.2,fun _ => ⟨(z.2 y u).1.1,(z.2 y u).2⟩⟩⟩
  · intro x i q a m v path win
    have all : ∀ j, ∃ k, m j = some k := by
      intro j
      have h : (m j).isNone = false := (path j).2.2.2.2.2
      cases f : m j with
      | some k => exact ⟨k,rfl⟩
      | none => rw [f] at h; cases h
    choose k hk using all
    apply (simulated_defense d).infinite x i q a k v.2
    · intro j
      have z := path j
      rw [hk] at z
      exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩
    · simp only [hk] at win
      exact win

end Parity
