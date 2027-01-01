module
public import Parity.Trees

@[expose] public section
namespace Parity
open scoped Classical

-- True chooses an offer first. False chooses the response after seeing it.
structure Contest (X A D : Type) where
  legal : X → A → Prop
  next : X → A → D → X
  color : A → ℕ
  result : X → A → D → Option Bool

variable {X A D : Type} {G : Contest X A D} {b : Bool} {x : X} {k : ℕ}

def ForceRound (G : Contest X A D) (b : Bool) (x : X) (P : A → D → Prop) :=
  if b then ∃ a, G.legal x a ∧ ∀ d, P a d else ∀ a, G.legal x a → ∃ d, P a d

def Progress (G : Contest X A D) (b : Bool) {Z : Type} (atPos : Z → X)
    (edge : Z → A → D → Z → Prop) (z : Z) (a : A) (d : D) :=
  G.result (atPos z) a d = some b ∨
    (G.result (atPos z) a d = none ∧ ∃ t, edge z a d t ∧ atPos t = G.next (atPos z) a d)

structure Policy (G : Contest X A D) (b : Bool) where
  Z : Type
  atPos : Z → X
  edge : Z → A → D → Z → Prop
  act : ∀ z, ForceRound G b (atPos z) (Progress G b atPos edge z)
  forever : ∀ (z : ℕ → Z) (a : ℕ → A) (d : ℕ → D),
    (∀ j, edge (z j) (a j) (d j) (z (j+1))) → (Wins (G.color ∘ a) ↔ b = true)

def CanForce (G : Contest X A D) (b : Bool) (x : X) :=
  ∃ B : Policy G b, ∃ z, B.atPos z = x

theorem map_round {H : Contest X A D} {P Q : A → D → Prop}
    (l : H.legal = G.legal) (s : ForceRound G b x P) (f : ∀ a d, P a d → Q a d) :
    ForceRound H b x Q := by
  unfold ForceRound at *
  rw [l]
  cases b
  · intro a t
    obtain ⟨d,r⟩ := s a t
    exact ⟨d,f a d r⟩
  · obtain ⟨a,t,u⟩ := s
    exact ⟨a,t,fun d => f a d (u d)⟩

theorem all_winners (G : Contest X A D) (b : Bool) :
    ∃ B : Policy G b, ∀ x, CanForce G b x → ∃ z, B.atPos z = x := by
  let W := {x // CanForce G b x}
  choose B init eq using fun x : W => x.property
  let Z := Σ x, (B x).Z
  let pos : Z → X := fun z => (B z.1).atPos z.2
  let edge : Z → A → D → Z → Prop := fun z a d t =>
    ∃ u, (B z.1).edge z.2 a d u ∧ t = ⟨z.1,u⟩
  suffices ∃ F : Policy G b, ∀ x : W, ∃ z, F.atPos z = x.val by
    obtain ⟨F,v⟩ := this
    exact ⟨F,fun x h => v ⟨x,h⟩⟩
  refine ⟨⟨Z,pos,edge,?_,?_⟩,fun x => ⟨⟨x,init x⟩,eq x⟩⟩
  · rintro ⟨x,i⟩
    apply map_round (G := G) rfl ((B x).act i)
    rintro a d (h|⟨h,u,e,t⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h,⟨x,u⟩,⟨u,e,rfl⟩,t⟩
  · intro z a d path
    let x := (z 0).1
    have fixed : ∀ j, ∃ i : (B x).Z, z j = ⟨x,i⟩ := by
      intro j
      induction j with
      | zero => exact ⟨(z 0).2,rfl⟩
      | succ j ih =>
        obtain ⟨i,u⟩ := ih
        have e := path j
        rw [u] at e
        obtain ⟨v,_,t⟩ := e
        exact ⟨v,t⟩
    choose i same using fixed
    apply (B x).forever i a d
    intro j
    have t := path j
    rw [same j,same (j+1)] at t
    obtain ⟨v,s,r⟩ := t
    have id : i (j+1) = v := eq_of_heq (Sigma.mk.inj r).2
    rw [id]
    exact s

theorem tail_policy (B : Policy G b) (z : ℕ → B.Z) (a : ℕ → A) (d : ℕ → D)
    (k : ℕ) (h : ∀ i ≥ k, B.edge (z i) (a i) (d i) (z (i+1))) :
    Wins (G.color ∘ a) ↔ b = true := by
  apply Iff.trans _ (B.forever (fun i => z (k+i)) (fun i => a (k+i))
    (fun i => d (k+i)) (fun i => h _ (by omega)))
  apply wins_tail k
  intro i hi
  rw [Function.comp_apply,Function.comp_apply,Nat.add_sub_of_le hi]

def ceilingGame (G : Contest X A D) (k : ℕ) (b : Bool) (P : X → Prop) [DecidablePred P] : Contest X A D :=
  { G with result := fun x a d =>
      if G.result x a d = none ∧ G.color a = k then
        some (if P (G.next x a d) then !b else b)
      else G.result x a d }

def GameCeiling (G : Contest X A D) (k : ℕ) :=
  ∀ x a d, G.result x a d = none → G.color a < k

variable {P : X → Prop} [DecidablePred P]

theorem cut_live {a : A} {d : D} (h : (ceilingGame G k b P).result x a d = none) :
    G.result x a d = none ∧ G.color a ≠ k := by
  simp only [ceilingGame] at h
  split at h
  · cases h
  · rename_i ne
    exact ⟨h,fun e => ne ⟨h,e⟩⟩

theorem cut_end {a : A} {d : D} {s : Bool}
    (h : (ceilingGame G k b P).result x a d = some s) :
    G.result x a d = some s ∨ G.result x a d = none ∧ G.color a = k ∧
      (s = (!b) ↔ P (G.next x a d)) := by
  simp only [ceilingGame] at h
  split at h
  · rename_i u
    refine Or.inr ⟨u.1,u.2,?_⟩
    split at h <;> cases h <;> simp_all
  · exact Or.inl h

end Parity
