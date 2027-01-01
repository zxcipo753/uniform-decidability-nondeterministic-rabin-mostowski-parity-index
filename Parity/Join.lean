module
public import Parity.Blocks

@[expose] public section
namespace Parity
open scoped Classical
open Site Parity.Part

def ticket : Site → Fin 6
  | waiting => 0
  | extra => 1
  | active _ primary => 2
  | active _ lower => 3
  | active _ higher => 4
  | active _ secondary => 5

variable {X A R I : Type} {T : Term A} {g : A → Prop} {e n : ℕ}
  {E : Arena X A R} {U : Rule X} {α : Rank} {L : Site → Rule X}
  {live : X → Site → Prop}

def Handoff (α : Rank) (L : Site → Rule X) (live : X → Site → Prop)
    (s : Site) (y : X) (r : Bool) (t : Site) :=
  live y t ∧ Route α s t ∧ (s = t → (L s).keep y r) ∧ (s ≠ t → (L t).start y)

structure Wiring (E : Arena X A R) (α : Rank) (U : Rule X)
    (L : Site → Rule X) (live : X → Site → Prop) : Prop where
  unique : ∀ x s t, live x s → live x t → ticket s = ticket t → s = t
  beginAt : ∀ x, U.start x → ∃ s, live x s ∧ (L s).start x
  transfer : ∀ x s a z y r, live x s → E.dest x a z = some y → (L s).test y r →
    U.test y r ∧ (U.keep y r → ∃ t, Handoff α L live s y r t)

noncomputable def decode (live : X → Site → Prop) (x : X) (i : Fin 6) :=
  if h : ∃ s, live x s ∧ ticket s = i then h.choose else waiting

theorem decode_ticket (w : Wiring E α U L live) {x s} (v : live x s) :
    decode live x (ticket s) = s := by
  have h : ∃ t, live x t ∧ ticket t = ticket s := ⟨s,v,rfl⟩
  simp only [decode,dite_eq_left h]
  exact w.unique x _ _ h.choose_spec.1 v h.choose_spec.2

noncomputable def sendTo (α : Rank) (L : Site → Rule X) (live : X → Site → Prop)
    (s : Site) (y : X) (r : Bool) :=
  if h : ∃ t, Handoff α L live s y r t then h.choose else s

variable (α L live) (B : ∀ s, Component E g e T n I (L s))

noncomputable def dispatch (s : Site) (y : X) (r : Bool) (i : I) : Fin 6 × I :=
  let t := sendTo α L live s y r
  (ticket t,if s = t then i else (B t).table.entry y)

noncomputable def joined : Table X R (Fin 6 × I) (.restart g e T) where
  entry x :=
    let s := if h : ∃ s, live x s ∧ (L s).start x then h.choose else waiting
    (ticket s,(B s).table.entry x)
  act x i a m :=
    let s := decode live x i.1
    let z := (B s).table.act x i.2 a m
    (z.1,(E.dest x a z.1).elim i (fun y =>
      dispatch α L live B s y (Option.isNone m) z.2))

def located (x : X) (i : Fin 6 × I) (q : Memory T) :=
  let s := decode live x i.1
  live x s ∧ (B s).inv x i.2 q

variable {α L live}

theorem join_step (w : Wiring E α U L live) (x : X) (i : Fin 6 × I) (q : Memory T)
    (a : A) (m : Option (Offer T)) (v : located L live B x i q) (o : E.offer x a)
    (l : enabled n a (.restart g e T) q m) :
    let s := decode live x i.1
    let z := (joined α L live B).act x i a m
    E.ok x a z.1 ∧ ∀ y, E.dest x a z.1 = some y → U.test y m.isNone ∧
      (U.keep y m.isNone →
        let t := decode live y z.2.1
        located L live B y z.2 (advance (.restart g e T) q m) ∧ Route α s t ∧
        (s = t → (L s).keep y m.isNone ∧ z.2.2 = ((B s).table.act x i.2 a m).2)) := by
  let s := decode live x i.1
  have z := (B s).reply x i.2 q a m v.2 o l
  refine ⟨z.1,fun y d => ?_⟩
  have test := z.2 y d
  have tr := w.transfer x s a _ y m.isNone v.1 d test.1
  refine ⟨tr.1,fun k => ?_⟩
  let t := sendTo α L live s y m.isNone
  have h : Handoff α L live s y m.isNone t := by
    unfold t sendTo
    rw [dite_eq_left (tr.2 k)]
    exact (tr.2 k).choose_spec
  let b := (B s).table.act x i.2 a m
  have d' : E.dest x a b.1 = some y := d
  have eq : ((joined α L live B).act x i a m).2 = dispatch α L live B s y m.isNone b.2 := by
    change (E.dest x a b.1).elim i _ = _
    rw [d']
    rfl
  have read : decode live y (ticket t) = t := decode_ticket w h.1
  change located _ _ _ y _ _ ∧ Route α s _ ∧ (s = _ → _)
  rw [eq]
  change located L live B y (ticket t,if s = t then b.2 else (B t).table.entry y) _ ∧
    Route α s (decode live y (ticket t)) ∧ (s = decode live y (ticket t) → _)
  simp only [located,read]
  refine ⟨⟨h.1,?_⟩,h.2.1,fun e => ⟨h.2.2.1 e,ite_eq_left e⟩⟩
  rw [read]
  split
  · rename_i e
    rw [← e]
    exact test.2 (h.2.2.1 e)
  · rename_i ne
    exact (B t).init _ (h.2.2.2 ne) _

theorem join_components (B : ∀ s, Component E g e T n I (L s)) (w : Wiring E α U L live) :
    Nonempty (Component E g e T n (Fin 6 × I) U) := by
  refine ⟨⟨joined α L live B,located L live B,?_,?_,?_⟩⟩
  · intro x h q
    have d := w.beginAt x h
    dsimp only [joined,located]
    rw [dite_eq_left d,decode_ticket w d.choose_spec.1]
    exact ⟨d.choose_spec.1,(B d.choose).init _ d.choose_spec.2 _⟩
  · intro x i q a m v o l
    have z := join_step B w x i q a m v o l
    exact ⟨z.1,fun y d => ⟨(z.2 y d).1,fun k => ((z.2 y d).2 k).1⟩⟩
  · intro x i q a m v path win
    let s := fun j => decode live (x j) (i j).1
    have inv : ∀ j, located L live B (x j) (i j) (q j) := by
      intro j
      induction j with
      | zero => exact v
      | succ j ih =>
        obtain ⟨o,l,d,u,b,k⟩ := path j
        rw [u,b]
        exact (((join_step B w _ _ _ _ _ ih o l).2 _ d).2 k).1
    have step : ∀ j, Route α (s j) (s (j+1)) ∧ (s j = s (j+1) →
        (L (s j)).keep (x (j+1)) (m j).isNone ∧
        (i (j+1)).2 = ((B (s j)).table.act (x j) (i j).2 (a j) (m j)).2) := by
      intro j
      obtain ⟨o,l,d,u,_,k⟩ := path j
      unfold s
      rw [u]
      exact (((join_step B w _ _ _ _ _ (inv j) o l).2 _ d).2 k).2
    obtain ⟨k,stable⟩ := eventual_residence s (fun j => (step j).1)
    apply (B (s k)).infinite (fun j => x (k+j)) (fun j => (i (k+j)).2)
      (fun j => q (k+j)) (fun j => a (k+j)) (fun j => m (k+j)) (inv k).2
    · intro j
      obtain ⟨o,l,d,_,b,_⟩ := path (k+j)
      have h := stable (k+j) (by omega)
      have z := (step (k+j)).2 (h.trans (stable _ (by omega)).symm)
      change E.dest _ _ ((B (s (k+j))).table.act _ _ _ _).1 = _ at d
      rw [h] at z d
      exact ⟨o,l,d,z.2,b,z.1⟩
    · apply (wins_tail (p := fun j => output (.restart g e T) (m j)) k ?_).mp win
      intro j hj
      rw [Nat.add_sub_of_le hj]

end Parity
