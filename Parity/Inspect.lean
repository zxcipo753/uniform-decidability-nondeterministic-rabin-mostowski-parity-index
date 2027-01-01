module
public import Parity.TableWord

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S Q K : Type} {r n b : ℕ} [Fintype D] [DecidableEq D] [Fintype Q]
  [DecidableEq Q] [DecidableEq K] (G : Program D S Q r)
  {T : Term (Action D Q)} (g : GuardsOf T) (k : K)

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

theorem inspect_iff (bd : ∀ m, output T m < b) (x : List D → Option Q)
    (a : List D → News D S Q K T) (δ : ℕ → D) :
    AcceptsAt (fun i => unpack ((inspect G g k b).letter (x (nodes δ i)) (a (nodes δ i)) (δ i)))
      (inspect G g k b).first n ↔
    (¬ Wins (fun i => candidate G (x (nodes δ i)))) ∨
      Follows G.aut T n k (fun x => (a x).1) (fun x => (a x).2.2) (nodes δ) := by
  let e : ℕ → Fin (b+r+3) := fun i =>
    ⟨candidate G (x (nodes δ i))+1,by have := candidate_bound G (x (nodes δ i)); omega⟩
  apply Iff.trans (either_iff _ (tableList G g (b+r+3) a δ) e)
  exact or_congr (flip (fun i => candidate_bound G (x (nodes δ i))))
    (table_iff G g k a δ (b := b+r+3) (fun m => (bd m).trans_le (by omega)))

omit [Fintype D] [DecidableEq D] [DecidableEq K] [Fintype Q] [DecidableEq Q] in
theorem nodes_onto [Nonempty D] (v : List D) : ∃ δ, nodes δ v.length = v := by
  classical
  induction v with
  | nil => exact ⟨fun _ => Classical.arbitrary D,rfl⟩
  | cons d v ih =>
    obtain ⟨δ,h⟩ := ih
    let u := fun i => if i = v.length then d else δ i
    have eq : ∀ i ≤ v.length, nodes u i = nodes δ i := by
      intro i
      induction i with
      | zero => intros; rfl
      | succ i ih =>
        intro hi
        rw [nodes,nodes,ih (by omega),show u i = δ i from ite_eq_right (by omega)]
    exact ⟨u,by rw [List.length_cons,nodes,eq _ le_rfl,h,show u v.length = d from ite_eq_left rfl]⟩

theorem branch_to_property [Nonempty D] (bd : ∀ m, output T m < b) (test : BranchTest G.aut T n k) :
    BranchProperty (inspect G g k b) n := by
  classical
  intro x a root step
  by_contra fail
  have all : ∀ δ : ℕ → D, Wins (fun i => candidate G (x (nodes δ i))) ∧
      ¬ Follows G.aut T n k (fun z => (a z).1) (fun z => (a z).2.2) (nodes δ) := by
    intro δ
    have h : ¬ ((¬ Wins (fun i => candidate G (x (nodes δ i)))) ∨
        Follows G.aut T n k (fun z => (a z).1) (fun z => (a z).2.2) (nodes δ)) :=
      fun e => fail ⟨δ,(inspect_iff G g k bd x a δ).mpr e⟩
    exact ⟨not_not.mp (fun z => h (Or.inl z)),fun z => h (Or.inr z)⟩
  have good : ∀ v, ∃ q, x v = some q := by
    intro v
    cases e : x v with
    | some q => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨δ,h⟩ := nodes_onto v
      have dead : ∀ i ≥ v.length, x (nodes δ i) = none := by
        intro i t
        induction i,t using Nat.le_induction with
        | base => rwa [h]
        | succ i _ ih =>
          rw [nodes,step,ih]
          rfl
      have one : Peak (fun i => candidate G (x (nodes δ i))) 1 :=
        ⟨⟨v.length,fun i l => by simp [dead i l,candidate]⟩,fun i =>
          ⟨i+v.length,by omega,by simp [dead _ (Nat.le_add_left _ i),candidate]⟩⟩
      obtain ⟨j,even,p⟩ := (all δ).1
      have := peak_unique p one
      omega
  choose q eq using good
  have legal : ∀ v, G.aut.edge (q v) (a v).1 (fun d => q (d::v)) := by
    intro v
    have pair : ∀ d, G.test (q v) (a v).1 (a v).2.1 = true ∧ q (d::v) = (a v).2.1 d := by
      intro d
      have e := step v d
      rw [eq,eq] at e
      change some _ = child G (some _) _ _ at e
      simp only [child,Option.bind_some] at e
      split at e
      · exact ⟨by assumption,Option.some.inj e⟩
      · cases e
    rw [show (fun d => q (d::v)) = (a v).2.1 from funext fun d => (pair d).2]
    exact (G.correct ..).mp (pair (Classical.arbitrary D)).1
  have start : q [] = G.aut.start := Option.some.inj ((eq []).symm.trans root)
  obtain ⟨u,br,path⟩ := test (fun v => (a v).1) q ⟨start,legal⟩ (fun v => (a v).2.2)
  choose δ child' using br.2
  have e : u = nodes δ := by
    funext i
    induction i with
    | zero => exact br.1
    | succ i ih => rw [child',ih,nodes]
  subst u
  exact (all δ).2 (path.resolve_left (fun bad => bad (by
    have w := (all δ).1
    simp only [eq] at w
    exact w)))

theorem property_to_branch (bd : ∀ m, output T m < b)
    (h : BranchProperty (inspect G g k b) n) : BranchTest G.aut T n k := by
  intro t q run F
  let a := fun v => (t v,fun d => q (d::v),F v)
  let x := fun v => some (q v)
  have step : ∀ v d, x (d::v) = child G (x v) (a v) d := by
    intro v d
    have e := (G.correct ..).mpr (run.2 v)
    simp [child,x,a,e]
  obtain ⟨δ,win⟩ := h x a (congrArg some run.1) step
  exact ⟨_,nodes_branch δ,(inspect_iff G g k bd x a δ).mp win⟩

end Pipeline
end Parity
