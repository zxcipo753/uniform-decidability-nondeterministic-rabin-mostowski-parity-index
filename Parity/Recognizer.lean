module
public import Parity.LongProducts

@[expose] public section
namespace Parity

structure Reader (A Z : Type) where
  start : Z
  step : Z → A → Z
  accept : Z → Bool

variable {A Y Z : Type}

def scanWord (M : Reader A Z) (w : List A) := w.foldl M.step M.start

def reads (M : Reader A Z) (w : List A) := M.accept (scanWord M w)

theorem scan_snoc (M : Reader A Z) (w : List A) (a : A) :
    scanWord M (w ++ [a]) = M.step (scanWord M w) a := by simp [scanWord]

def seedSet (b : Bool) (z : Z) : Finset Z := if b then {z} else ∅

theorem seed_mem {b : Bool} {z u : Z} : z ∈ seedSet b u ↔ b = true ∧ z = u := by
  cases b <;> simp [seedSet]

def concatenate [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) :
    Reader A (Y × Finset Z) where
  start := (M.start,seedSet (M.accept M.start) N.start)
  step p a :=
    let q := M.step p.1 a
    (q,seedSet (M.accept q) N.start ∪ p.2.image (fun z => N.step z a))
  accept p := decide (∃ z ∈ p.2, N.accept z = true)

theorem scan_first [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) (w : List A) :
    (scanWord (concatenate M N) w).1 = scanWord M w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => simp only [scan_snoc,concatenate] at ih ⊢; rw [ih]

theorem scan_split [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) (w : List A) (z : Z) :
    z ∈ (scanWord (concatenate M N) w).2 ↔
    ∃ P S, w = P ++ S ∧ reads M P = true ∧ z = scanWord N S := by
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    change z ∈ seedSet (M.accept M.start) N.start ↔ _
    rw [seed_mem]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨[],[],rfl,h,e⟩
    · rintro ⟨P,S,e,h,u⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
      exact ⟨h,u⟩
  | append_singleton w a ih =>
    rw [scan_snoc]
    change z ∈ seedSet (M.accept (M.step (scanWord (concatenate M N) w).1 a)) N.start ∪
      (scanWord (concatenate M N) w).2.image (fun v => N.step v a) ↔ _
    rw [scan_first,← scan_snoc,Finset.mem_union,seed_mem,Finset.mem_image]
    constructor
    · rintro (⟨h,e⟩|⟨v,r,h⟩)
      · exact ⟨_,[],(List.append_nil _).symm,h,e⟩
      obtain ⟨P,S,rfl,t,rfl⟩ := (ih v).mp r
      exact ⟨P,S++[a],List.append_assoc ..,t,by rw [scan_snoc,h]⟩
    · rintro ⟨P,S,e,h,rfl⟩
      cases S using List.reverseRecOn with
      | nil =>
        rw [List.append_nil] at e
        subst P
        exact Or.inl ⟨h,rfl⟩
      | append_singleton S b =>
        rw [← List.append_assoc] at e
        have pair : w = P++S ∧ a = b := List.concat_inj.mp (by simpa [List.concat_eq_append] using e)
        simp only [scan_snoc,← pair.2]
        exact Or.inr ⟨_,(ih _).mpr ⟨P,S,pair.1,h,rfl⟩,rfl⟩

theorem reads_concat [DecidableEq Z] (M : Reader A Y) (N : Reader A Z) (w : List A) :
    reads (concatenate M N) w = true ↔
    ∃ P S, w = P ++ S ∧ reads M P = true ∧ reads N S = true := by
  change decide (∃ z ∈ (scanWord (concatenate M N) w).2, N.accept z = true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨z,m,h⟩
    obtain ⟨P,S,e,r,rfl⟩ := (scan_split ..).mp m
    exact ⟨P,S,e,r,h⟩
  · rintro ⟨P,S,e,r,h⟩
    exact ⟨_,(scan_split ..).mpr ⟨P,S,e,r,rfl⟩,h⟩

variable {G : Type} [Monoid G] [DecidableEq G]

def productReader (x : G) (required : Bool) : Reader G (G × Bool) where
  start := (1,false)
  step u a := (u.1*a,true)
  accept u := decide (u.1 = x) && (!required || u.2)

theorem reads_product (x : G) (required : Bool) (w : List G) :
    reads (productReader x required) w = true ↔ w.prod = x ∧ (required = true → w ≠ []) := by
  have eq : scanWord (productReader x required) w = (w.prod,decide (w ≠ [])) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [scan_snoc,ih]
      simp [productReader]
  unfold reads
  rw [eq]
  cases required <;> simp [productReader]

abbrev FactorMemory (G : Type) :=
  ((((G × Bool) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)) × Finset (G × Bool)

def factorReader (x f y : G) : Reader G (FactorMemory G) :=
  let H := productReader f true
  concatenate (concatenate (concatenate (concatenate (productReader x false) H) H) H)
    (productReader y false)

theorem factor_spec (x f y : G) (w : List G) :
    reads (factorReader x f y) w = true ↔
    ∃ P B C D S, w = P ++ B ++ C ++ D ++ S ∧ P.prod = x ∧ S.prod = y ∧
      B.prod = f ∧ B ≠ [] ∧ C.prod = f ∧ C ≠ [] ∧ D.prod = f ∧ D ≠ [] := by
  simp only [factorReader,reads_concat,reads_product,Bool.false_eq_true,false_implies,and_true,forall_const]
  constructor
  · rintro ⟨_,S,rfl,⟨_,D,rfl,⟨_,C,rfl,⟨P,B,rfl,l,b,v⟩,c,u⟩,d,t⟩,r⟩
    exact ⟨P,B,C,D,S,rfl,l,r,b,v,c,u,d,t⟩
  · rintro ⟨P,B,C,D,S,rfl,l,r,b,v,c,u,d,t⟩
    exact ⟨_,S,rfl,⟨_,D,rfl,⟨_,C,rfl,⟨P,B,rfl,l,b,v⟩,c,u⟩,d,t⟩,r⟩

omit [Monoid G] [DecidableEq G] in
theorem memory_finite [Finite G] : Finite (FactorMemory G) := by
  classical
  let := Fintype.ofFinite G
  unfold FactorMemory
  exact Finite.of_fintype _

end Parity
