module
public import Parity.Rejection

@[expose] public section
namespace Parity
namespace Pipeline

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

theorem dual_total [Nonempty D] (z : Atlas Q r) (a : S) : ∃ l, (dual G).aut.edge z a l :=
  ⟨_,fun _ _ => Classical.arbitrary D,rfl⟩

def Emits (x : List D → Atlas Q r) (t : List D → S) (f : List D → Selector D Q) :=
  x [] = (reader G).init ∧ ∀ z d, x (d::z) = send G (x z) (t z) (f z) d

theorem sent_iff {x : List D → Atlas Q r} {t : List D → S} {f : List D → Selector D Q}
    (h : Emits G x t f) : AllWin ((dual G).aut.color ∘ x) ↔ Excludes G.aut t f := by
  have along : ∀ u, Branch u → ∀ d : ℕ → D, (∀ i, u (i+1) = d i :: u i) →
      (Wins (fun i => (dual G).aut.color (x (u i))) ↔
        ¬ Admits (privatePath G) (fun i => (t (u i),f (u i),d i))) := by
    intro u br d e
    let y := fun i => x (u i)
    let a := fun i => (t (u i),f (u i),d i)
    have init : y 0 = (reader G).init := by simp [y,br.1,h.1]
    have step : ∀ i, y (i+1) = (reader G).step (y i) (a i) := by
      intro i
      unfold y; rw [e]; exact h.2 _ _
    rw [← determinize_iff]
    apply Iff.trans _ (not_congr (scans_iff (reader G) a y init step).symm)
    exact flip (k := 2*Depth Q Empty r+1) (fun _ => (Fin.isLt _).le)
  constructor
  · intro accepted u br q v d start step win
    apply (along u br d (fun i => (step i).2.2.2)).mp (accepted _ br)
    exact ⟨q,fun i => ⟨_,G.bound (q i)⟩,start,fun i => decide_eq_true
      ⟨rfl,v i,(G.correct ..).mpr (step i).1,(step i).2.1,(step i).2.2.1⟩,win⟩
  · intro ref u br
    choose d e using br.2
    apply (along u br d e).mpr
    rintro ⟨q,k,init,steps,win⟩
    have each : ∀ i, G.aut.color (q i) = (k i).val ∧ ∃ v, G.test (q i) (t (u i)) v = true ∧
        f (u i) (q i) v = d i ∧ q (i+1) = v (d i) := fun i => of_decide_eq_true (steps i)
    choose v ok using fun i => (each i).2
    exact ref u br q v d init (fun i => ⟨(G.correct ..).mp (ok i).1,(ok i).2.1,
      (ok i).2.2,e i⟩) (by simp only [Function.comp_def,fun i => (each i).1]; exact win)

theorem dual_iff [Nonempty D] (t : List D → S) :
    Lang (dual G).aut t ↔ ¬ Lang G.aut t := by
  constructor
  · rintro ⟨x,⟨init,edge⟩,win⟩ ⟨q,run,accept⟩
    change ∀ z, ∃ f, (fun d => x (d::z)) = send G (x z) (t z) f at edge
    choose f h using edge
    have ref := (sent_iff G (x := x) (f := f) (t := t) ⟨init,fun z d => congrFun (h z) d⟩).mp win
    let l := fun z d => q (d::z)
    let step := fun z (_ : Unit) => (f z (q z) (l z),())
    let u := fun i => (chase () step i).1
    have br : Branch u := chase_branch _ _
    exact ref u br (q ∘ u) (l ∘ u) (fun i => f (u i) (q (u i)) (l (u i))) run.1
      (fun i => ⟨run.2 _,rfl,rfl,rfl⟩) (accept _ br)
  · intro no
    obtain ⟨f,ref⟩ := exclude_tree (h := r) (fun q => (G.bound q).le) no
    let x := fun z : List D => List.rec (motive := fun _ => Atlas Q r)
      (reader G).init (fun d v s => send G s (t v) (f v) d) z
    exact ⟨x,⟨rfl,fun z => ⟨f z,rfl⟩⟩,(sent_iff G (x := x) ⟨rfl,fun _ _ => rfl⟩).mpr ref⟩

end Pipeline
end Parity
