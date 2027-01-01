module
public import Parity.Ideals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Basic

@[expose] public section
namespace Parity

-- Priority index zero represents the empty word. Nonempty maxima use successors.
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

def good {C : Type} {r : ℕ} (u : Label C r) := ∀ c, u.2 c ≠ 1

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

variable {f g a b : Mat Q L} {p q z : Q} {u v : L}

theorem join_edge (A : a.edge p z u) (B : b.edge z q v) : (a*b).edge p q (u ⊔ v) :=
  ⟨z,u,v,A,B,rfl⟩

theorem idem_join (ff : f*f = f) (A : f.edge p z u) (B : f.edge z q v) :
    f.edge p q (u ⊔ v) := ff ▸ join_edge A B

def loops (P : L → Prop) (a : Mat Q L) : Mat Q L :=
  ⟨fun p q l => p = q ∧ a.edge p q l ∧ P l⟩

def sharp (P : L → Prop) (a : Mat Q L) : Mat Q L := a * loops P a * a

variable {P : L → Prop}

theorem sharp_entry (P : L → Prop) (a : Mat Q L) (p q : Q) (l : L) :
    (sharp P a).edge p q l ↔
      ∃ m u d v, a.edge p m u ∧ a.edge m m d ∧ P d ∧ a.edge m q v ∧ l = u ⊔ d ⊔ v := by
  constructor
  · rintro ⟨m,_,v,⟨_,u,d,A,⟨rfl,D,H⟩,rfl⟩,B,rfl⟩
    exact ⟨_,u,d,v,A,D,H,B,rfl⟩
  · rintro ⟨m,u,d,v,A,D,H,B,rfl⟩
    exact ⟨m,u ⊔ d,v,⟨m,u,d,A,⟨rfl,D,H⟩,rfl⟩,B,rfl⟩

theorem sharp_subset (ff : f*f = f) (e : (sharp P f).edge p q u) : f.edge p q u := by
  obtain ⟨m,a,d,c,A,D,_,B,rfl⟩ := (sharp_entry ..).mp e
  exact idem_join ff (idem_join ff A D) B

theorem sharp_absorb (ff : f*f = f) (P : L → Prop) :
    f * sharp P f = sharp P f ∧ sharp P f * f = sharp P f := by
  unfold sharp
  constructor
  · rw [← mul_assoc,← mul_assoc,ff]
  · rw [mul_assoc,ff]

theorem sharp_idem (ff : f*f = f) (P : L → Prop) : sharp P f * sharp P f = sharp P f := by
  apply mat_ext
  intro i j l
  constructor
  · rintro ⟨m,x,y,A,B,rfl⟩
    have e := join_edge A (sharp_subset ff B)
    rw [(sharp_absorb ff P).2] at e
    exact e
  · intro H
    obtain ⟨m,x,d,y,A,D,G,B,rfl⟩ := (sharp_entry ..).mp H
    have U : (sharp P f).edge i m (x ⊔ d) := (sharp_entry ..).mpr
      ⟨m,x,d,d,A,D,G,D,by simp⟩
    have V : (sharp P f).edge m j (d ⊔ y) := (sharp_entry ..).mpr
      ⟨m,d,d,y,D,D,G,B,by simp⟩
    exact ⟨m,_,_,U,V,by rw [← sup_assoc,sup_assoc x d d,sup_idem]⟩

theorem sharp_drop [Finite Q] [Finite L] (ff : f*f = f) (unstable : sharp P f ≠ f) :
    Below (sharp P f) f ∧ ¬ Below f (sharp P f) := by
  refine ⟨⟨f * loops P f,1,by rw [mul_one]; rfl⟩,fun h => ?_⟩
  exact unstable (absorption ff (sharp_idem ff P) (sharp_absorb ff P).1 (sharp_absorb ff P).2 h).symm


theorem stability_transport (gg : g*g = g) (fa : f = a*b) (gb : g = b*a)
    (stable : sharp P f = f) : sharp P g = g := by
  have outer : b*f*a = g := by
    rw [fa,← mul_assoc b a b,mul_assoc (b*a) b a,← gb,gg]
  apply mat_ext
  intro i j l
  refine ⟨sharp_subset gg,fun e => ?_⟩
  have path : (b * sharp P f * a).edge i j l := by rw [stable,outer]; exact e
  obtain ⟨t,_,v,⟨s,u,w,B,F,rfl⟩,A,rfl⟩ := path
  obtain ⟨m,x,d,y,X,D,H,Y,rfl⟩ := (sharp_entry ..).mp F
  rw [fa] at D
  obtain ⟨r,k,l',U,V,rfl⟩ := D
  have first := join_edge (join_edge B X) U
  have middle := join_edge V U
  have last := join_edge (join_edge V Y) A
  rw [outer] at first last
  rw [← gb,sup_comm] at middle
  refine (sharp_entry ..).mpr ⟨r,_,_,_,first,middle,H,last,?_⟩
  simp [sup_comm,sup_left_comm]

theorem stable_class [Finite Q] [Finite L] (P : L → Prop)
    (ff : f*f = f) (gg : g*g = g) (fg : Below f g) (gf : Below g f) :
    sharp P f = f ↔ sharp P g = g := by
  obtain ⟨a,b,fa,gb⟩ := factor_pair ff gg fg gf
  exact ⟨stability_transport gg fa gb,stability_transport ff gb fa⟩

theorem concrete_sharp [Finite Q] {C : Type} [Finite C] {r : ℕ}
    (x y : Mat Q (Label C r)) (xx : x*x = x) (yy : y*y = y)
    (xy : Below x y) (yx : Below y x) :
    sharp good x * sharp good x = sharp good x ∧ (sharp good x = x ↔ sharp good y = y) ∧
    (sharp good x ≠ x → Below (sharp good x) x ∧ ¬ Below x (sharp good x)) :=
  ⟨sharp_idem xx good,stable_class good xx yy xy yx,sharp_drop xx⟩

end Parity
