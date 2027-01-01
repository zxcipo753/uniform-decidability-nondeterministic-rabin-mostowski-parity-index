module
public import Parity.Approx

@[expose] public section
namespace Parity

-- The public offer consists of the source transition and a syntactic name.
-- The label of that transition is already fixed by the announcement.
abbrev Answers (D Q K P : Type) := Q → K → (D → Q) → P → D × K

abbrev Announcement (D S Q K P : Type) := S × Q × (D → Q) × Answers D Q K P

abbrev Inspector (D S Q K P : Type) :=
  List (Announcement D S Q K P × D) → Announcement D S Q K P → D

variable {D S Q K P : Type} {A : TreeAut D S Q} {M : Machine} {n : ℕ}

theorem finite_announcements [Finite D] [Finite S] [Finite Q] [Finite K] [Finite P] :
    Finite (Announcement D S Q K P) := by
  unfold Announcement Answers
  infer_instance

-- Naming is relational because forgetting flags can identify different moves.
abbrev NameOf (M : Machine) (P : Type) := M.Q → ℕ → ℕ → M.Q → P → Prop

def TotalNames (M : Machine) (tag : NameOf M P) :=
  ∀ n x p o y, M.move n none x p o y → ∃ a, tag x p o y a

def AcceptingPath (A : TreeAut D S Q) (M : Machine) (n : ℕ) (tag : NameOf M P) (k : K)
    (T : List D → S) (F : List D → Answers D Q K P) (u : ℕ → List D) :=
  ∃ (q : ℕ → Q) (i : ℕ → K) (x : ℕ → M.Q) (o : ℕ → ℕ),
    q 0 = A.start ∧ i 0 = k ∧ x 0 = M.init ∧ Wins o ∧
    ∀ j, ∃ (v : D → Q) (a : P) (d : D), A.edge (q j) (T (u j)) v ∧
      M.move n none (x j) (A.color (q j)) (o j) (x (j+1)) ∧
      tag (x j) (A.color (q j)) (o j) (x (j+1)) a ∧
      F (u j) (q j) (i j) v a = (d,i (j+1)) ∧
      u (j+1) = d :: u j ∧ q (j+1) = v d

def GoodOutcome (A : TreeAut D S Q) (M : Machine) (n : ℕ) (tag : NameOf M P) (k : K)
    (T : List D → S) (r : List D → Q) (F : List D → Answers D Q K P) (u : ℕ → List D) :=
  (¬ Wins (fun j => A.color (r (u j)))) ∨ AcceptingPath A M n tag k T F u

def chase (k : K) (reply : List D → K → D × K) : ℕ → List D × K
  | 0 => ([],k)
  | j+1 =>
    let z := chase k reply j
    let a := reply z.1 z.2
    (a.1 :: z.1,a.2)

theorem chase_branch (k : K) (reply : List D → K → D × K) :
    Branch (fun j => (chase k reply j).1) :=
  ⟨rfl,fun j => ⟨(reply (chase k reply j).1 (chase k reply j).2).1,rfl⟩⟩

theorem follow_tables {tag : NameOf M P} (names : TotalNames M tag) (k : K)
    {T : List D → S} (F : List D → Answers D Q K P) (w : Carries A M n T) :
    ∃ u, Branch u ∧ AcceptingPath A M n tag k T F u := by
  obtain ⟨q,x,o,run,init,step,win⟩ := w
  choose y legal child using step
  choose a ha using fun v => names _ _ _ _ _ (legal v)
  let z := fun v d => q (d :: v)
  let reply := fun v i => F v (q v) i (z v) (a v)
  let u := fun j => (chase k reply j).1
  let i := fun j => (chase k reply j).2
  have br : Branch u := chase_branch k reply
  refine ⟨u,br,q ∘ u,i,x ∘ u,o ∘ u,run.1,rfl,init,win _ br,fun j => ?_⟩
  let d := (reply (u j) (i j)).1
  have e : u (j+1) = d :: u j := rfl
  have eq : (x ∘ u) (j+1) = y (u j) := by rw [Function.comp_apply,e,child]
  refine ⟨z (u j),a (u j),d,run.2 _,?_,?_,rfl,e,rfl⟩
  · rw [eq]
    exact legal _
  · rw [eq]
    exact ha _

theorem inclusion_refutes_builder {h b d : ℕ} {bd : b ≤ d}
    {tag : NameOf (monitor h b d) P} (names : TotalNames (monitor h b d) tag) (k : K)
    (incl : ∀ T, Lang A T → Lang (approx A h bd n) T)
    (T : List D → S) (r : List D → Q) (candidate : Run A T r) (F : List D → Answers D Q K P) :
    ∃ u, Branch u ∧ GoodOutcome A (monitor h b d) n tag k T r F u := by
  by_cases w : AllWin (A.color ∘ r)
  · obtain ⟨u,br,path⟩ := follow_tables names k F
      ((approx_iff ..).mp (incl T ⟨r,candidate,w⟩))
    exact ⟨u,br,Or.inr path⟩
  · unfold AllWin at w
    push Not at w
    obtain ⟨u,br,lose⟩ := w
    exact ⟨u,br,Or.inl lose⟩

def announce (T : List D → S) (r : List D → Q) (F : List D → Answers D Q K P)
    (v : List D) : Announcement D S Q K P := (T v,r v,fun d => r (d :: v),F v)

def inspected (σ : Inspector D S Q K P) (T : List D → S)
    (r : List D → Q) (F : List D → Answers D Q K P) :=
  let L := announce T r F
  let answer := fun v hist =>
    let d := σ hist (L v)
    (d,(L v,d) :: hist)
  fun j => (chase [] answer j).1

def InspectorWins (A : TreeAut D S Q) (M : Machine) (n : ℕ) (tag : NameOf M P) (k : K) :=
  ∃ σ : Inspector D S Q K P, ∀ T r, Run A T r → ∀ F,
    GoodOutcome A M n tag k T r F (inspected σ T r F)

theorem inspector_escapes {tag : NameOf M P} {k : K} (w : InspectorWins A M n tag k)
    {T : List D → S} (ok : Lang A T) (F : List D → Answers D Q K P) :
    ∃ u, Branch u ∧ AcceptingPath A M n tag k T F u := by
  obtain ⟨σ,good⟩ := w
  obtain ⟨r,candidate,win⟩ := ok
  have b : Branch (inspected σ T r F) := chase_branch _ _
  exact ⟨_,b,(good T r candidate F).resolve_left (fun no => no (win _ b))⟩

end Parity
