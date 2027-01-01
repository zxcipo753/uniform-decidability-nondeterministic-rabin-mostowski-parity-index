module
public import Parity.Inspector
public import Parity.WordDecision
public import Parity.Determinize

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype C] [DecidableEq C]

def restrictCost (q : Q) (n r : ℕ) : Choices (B Q C r) (Boundary Q C n) r where
  init := (q,fun _ => ⟨0,Nat.zero_lt_succ _⟩)
  step u b v c := decide (∃ l, b.cell u.1 v.1 l = true ∧ l.1.val = c.val+1 ∧
    ∀ i, (v.2 i).val = updateCounter (l.2 i) (u.2 i).val)

theorem cost_iff {a : ℕ → B Q C r} (p : Q) (n : ℕ)
    (pos : ∀ i x y l, (a i).cell x y l = true → 0 < l.1.val) :
    Admits (restrictCost p n r) a ↔ AcceptsAt (unpack ∘ a) p n := by
  constructor
  · rintro ⟨z,c,ini,leg,win⟩
    have each : ∀ i, ∃ l, (a i).cell (z i).1 (z (i+1)).1 l = true ∧ l.1.val = (c i).val+1 ∧
        ∀ j, ((z (i+1)).2 j).val = updateCounter (l.2 j) ((z i).2 j).val :=
      fun i => of_decide_eq_true (leg i)
    choose l e h step using each
    refine ⟨fun i => ((z i).1,fun j => ((z i).2 j).val),l,?_,fun i =>
      ⟨fun j => Nat.le_of_lt_succ ((z i).2 j).isLt,e i,funext (step i)⟩,?_⟩
    · dsimp only; rw [ini]; rfl
    · simpa only [h,Nat.add_sub_cancel] using win
  · rintro ⟨z,l,ini,leg,win⟩
    have good := fun i => pos i _ _ _ (leg i).2.1
    let u : ℕ → Boundary Q C n := fun i =>
      ((z i).1,fun j => ⟨_,Nat.lt_succ_of_le ((leg i).1 j)⟩)
    let c : ℕ → Fin r := fun i => ⟨(l i).1.val-1,by have := good i; omega⟩
    refine ⟨u,c,Prod.ext (congrArg (fun t : Snapshot Q C => t.1) ini) (funext fun j => Fin.ext ?_),?_,win⟩
    · exact congrArg (fun x : Snapshot Q C => x.2 j) ini
    · intro i
      exact decide_eq_true ⟨l i,(leg i).2.1,(Nat.sub_add_cancel (good i)).symm,
        fun j => congrFun (leg i).2.2 j⟩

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

def BranchProperty (n : ℕ) :=
  ∀ (x : List D → X) (a : List D → O), x [] = R.init →
    (∀ v d, x (d::v) = R.next (x v) (a v) d) →
      ∃ δ : ℕ → D, AcceptsAt (fun i =>
        unpack (R.letter (x (nodes δ i)) (a (nodes δ i)) (δ i))) R.first n

def Responds (n : ℕ) :=
  ∃ σ : List O → O → D, ∀ ω, AcceptsAt (unpack ∘ letters (asGame R) σ ω) R.first n

omit [Fintype C] [DecidableEq C] in
theorem responding_branch {n : ℕ} (h : Responds R n) : BranchProperty R n := by
  obtain ⟨σ,win⟩ := h
  intro x a st step
  let f := fun (v : List D) (u : List O) => (σ u (a v), a v::u)
  let z := chase [] f
  let ω := fun i => a (z i).1
  let δ := fun i => σ (z i).2 (ω i)
  have eq : ∀ i, (nodes δ i,nodes ω i) = z i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nodes,nodes,show nodes δ i = _ from congrArg Prod.fst ih,show nodes ω i = _ from congrArg Prod.snd ih]
      rfl
  have se : ∀ i, state (asGame R) σ (nodes ω i) = x (nodes δ i) := by
    intro i
    induction i with
    | zero => exact st.symm
    | succ i ih =>
      rw [nodes,nodes,step,state,ih,show nodes δ i = _ from congrArg Prod.fst (eq i),show nodes ω i = _ from congrArg Prod.snd (eq i)]; rfl
  refine ⟨δ,?_⟩
  have e : (fun i => unpack (R.letter (x (nodes δ i)) (a (nodes δ i)) (δ i))) =
      unpack ∘ letters (asGame R) σ ω := by
    funext i
    rw [Function.comp_apply,letters,se,show nodes δ i = _ from congrArg Prod.fst (eq i),show nodes ω i = _ from congrArg Prod.snd (eq i)]; rfl
  rw [e]; exact win ω

end Pipeline
end Parity
