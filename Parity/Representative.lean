module
public import Parity.RabinRanks

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {Z A X : Type} {S : Finset ℕ} {P : Pairs A ℕ} {E : Z → A → Z → Prop}

abbrev Level := Ordinal.{0} ×ₗ ℕ

def Conforms (x : Z → X) (f : Z → Z) :=
  (∀ z, x (f z) = x z) ∧ ∀ y z, x y = x z → f y = f z

theorem choose_minimum (x : Z → X) (d : Z → Ordinal.{0}) :
    ∃ f : Z → Z, Conforms x f ∧ ∀ z, d (f z) ≤ d z := by
  let C := fun y : Set.range x => {v | ∃ z, x z = y.val ∧ d z = v}
  have pick : ∀ y : Set.range x, ∃ z, x z = y.val ∧ ∀ w, x w = y.val → d z ≤ d w := by
    intro y
    obtain ⟨z,e⟩ := y.property
    obtain ⟨_,⟨w,q,rfl⟩,b⟩ := wellFounded_lt.has_min (C y) ⟨_,z,e,rfl⟩
    exact ⟨w,q,fun u h => le_of_not_gt (b _ ⟨_,h,rfl⟩)⟩
  choose g e h using pick
  exact ⟨fun z => g ⟨x z,z,rfl⟩,⟨fun z => e _,fun _ _ a => congrArg g (Subtype.ext a)⟩,
    fun z => h _ z rfl⟩

def Best (r : Z → Pending S → Ordinal.{0}) (d : Z → Level) (z : Z) :=
  ∃ U : Pending S, r z U = (ofLex (d z)).1 ∧ (ofLex (d z)).2 ∈ U.val

theorem minimum_pair (x : Z → X) (ne : S.Nonempty) (r : Z → Pending S → Ordinal.{0}) :
    ∃ (d : Z → Level) (f : Z → Z), Conforms x f ∧
      (∀ z y, x z = x y → d z = d y) ∧ (∀ z, Best r d (f z)) ∧
      ∀ z (U : Pending S) i, i ∈ U.val → d z ≤ toLex (r z U,i) := by
  let C := fun y : Set.range x => {v : Level | ∃ z, x z = y.val ∧
      ∃ U : Pending S, r z U = (ofLex v).1 ∧ (ofLex v).2 ∈ U.val}
  have has : ∀ y, (C y).Nonempty := by
    intro y
    obtain ⟨z,e⟩ := y.property
    obtain ⟨i,h⟩ := (show S.Nonempty from ne)
    let U : Pending S := ⟨S,Finset.Subset.rfl,ne⟩
    exact ⟨toLex (r z U,i),z,e,U,rfl,h⟩
  choose v mem minimal using fun y => wellFounded_lt.has_min (C y) (has y)
  choose g eq wit using mem
  let key := fun z => (⟨x z,z,rfl⟩ : Set.range x)
  have same : ∀ a b, x a = x b → key a = key b := fun _ _ h => Subtype.ext h
  refine ⟨v ∘ key,g ∘ key,⟨fun z => eq _,fun a b h => congrArg g (same a b h)⟩,
    fun a b h => congrArg v (same a b h),fun z => ?_,fun z U i h =>
      le_of_not_gt (minimal (key z) _ ⟨z,rfl,U,rfl,h⟩)⟩
  unfold Best
  simp only [Function.comp_apply,same _ z (eq (key z))]
  exact wit _

theorem progress (safe : SafeGraph P S E) (ne : S.Nonempty) (x : Z → X) :
    ∃ (d : Z → Level) (f : Z → Z) (B : Z → Prop), Conforms x f ∧
      (∀ z y, x z = x y → d z = d y) ∧ (∀ z, B (f z)) ∧
      (∀ z, (ofLex (d z)).2 ∈ S) ∧ ∀ z a y, B z → E z a y →
        d y ≤ d z ∧ (d y = d z → B y ∧ P.red (ofLex (d z)).2 a = false) := by
  obtain ⟨r,step⟩ := red_rank safe ne
  obtain ⟨d,f,ok,eq,best,minimal⟩ := minimum_pair x ne r
  refine ⟨d,f,Best r d,ok,eq,best,fun z => ?_,?_⟩
  · obtain ⟨U,_,mem⟩ := best z
    rw [eq _ _ (ok.1 z)] at mem
    exact U.property.1 mem
  intro z a y good edge
  obtain ⟨U,e,h⟩ := good
  obtain ⟨le,drop⟩ := step _ _ _ edge U
  have bound := minimal y U _ h
  have up : toLex (r y U,(ofLex (d z)).2) ≤ d z := by
    rcases (le.trans_eq e).eq_or_lt with w|w
    · exact le_of_eq (congrArg (fun t => toLex (t,(ofLex (d z)).2)) w)
    · exact le_of_lt (Prod.Lex.left _ _ w)
  refine ⟨bound.trans up,fun same => ?_⟩
  have equal := le_antisymm up (same ▸ bound : d z ≤ _)
  refine ⟨⟨U,by rw [same]; exact congrArg (fun t : Level => (ofLex t).1) equal,
    by rwa [same]⟩,Bool.eq_false_iff.mpr (fun red => ?_)⟩
  let V := discharge S ne U (ofLex (d z)).2
  obtain ⟨j,m⟩ := V.property.2
  have dec : toLex (r y V,j) < d z := Prod.Lex.left _ _ ((drop _ h red).trans_eq e)
  exact dec.not_ge (same ▸ minimal y V j m)

end Pipeline
end Parity
