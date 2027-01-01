module
public import Parity.Infinite
public import Parity.Coverage

@[expose] public section
namespace Parity
open scoped Classical

variable {Q C Z : Type} {r n : ℕ} {p : Q} {w : ℕ → (Letter Q C r)}
  {z : ℕ → Snapshot Q C} {l : ℕ → Label C r}

theorem finite_often [Fintype Z] (f : ℕ → Z) : ∃ u, Often (fun j => f j = u) := by
  by_contra no
  have omit_all : ∀ S : Finset Z, ∃ k, ∀ j ≥ k, f j ∉ S := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert x S _ ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨m,hm⟩ := no_often (P := fun j => f j = x) (fun o => no ⟨x,o⟩)
      exact ⟨max k m,fun j h => fun t => (Finset.mem_insert.mp t).elim
        (hm _ (by omega)) (hk _ (by omega))⟩
  obtain ⟨k,t⟩ := omit_all Finset.univ
  exact t k le_rfl (Finset.mem_univ _)

def chunk (w : ℕ → Z) (a : ℕ) : ℕ → List Z
  | 0 => []
  | k+1 => w a :: chunk w (a+1) k

theorem run_chunk (path : ∀ i, WordStep n (w i) (z i) (l i) (z (i+1))) (a b : ℕ) (le : a ≤ b) :
    ∃ u, Travel n (chunk w a (b-a)) (z a).1 (z a).2 (z b).1 (z b).2 u ∧
      (∀ i, a ≤ i → i < b → (l i).1 ≤ u.1) ∧
      (∀ k : ℕ, (∀ i, a ≤ i → i < b → (l i).1.val ≤ k) → u.1.val ≤ k) := by
  generalize eq : b-a = m
  induction m generalizing a with
  | zero =>
    have e : a = b := by omega
    subst b
    exact ⟨⊥,.nil (path a).1,by intros; omega,fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨u,t,low,high⟩ := ih (a+1) (by omega) (by omega)
    have step := path a
    have a' : Travel n (chunk w a (m+1)) (z a).1 (z a).2 (z b).1 (z b).2 (l a ⊔ u) := by
      rw [chunk]
      rw [step.2.2] at t
      exact .cons step.1 step.2.1 t
    refine ⟨_,a',fun i hi ib => ?_,fun k h => ?_⟩
    · rcases hi.eq_or_lt with rfl|lt
      · exact le_sup_left
      · exact (low i lt ib).trans le_sup_right
    · have y := high k (fun i ia ib => h i (by omega) ib)
      have x := h a le_rfl (by omega)
      change (max (l a).1 u.1).val ≤ k
      rw [max_def]
      split <;> assumption

theorem recurrent_cuts [Fintype Q] [Fintype C] (c : ℕ → ℕ) (grow : ∀ j, j ≤ c j)
    (fit : ∀ j i, (z j).2 i ≤ n)
    {k : ℕ} (peak : Peak (fun i => (l i).1.val-1) k) :
    ∃ (q : Q) (x : C → ℕ) (f : ℕ → ℕ), (∀ j, f j < f (j+1)) ∧
      (∀ j, z (c (f j)) = (q,x)) ∧
      (∀ j i, c (f j) ≤ i → (l i).1.val-1 ≤ k) ∧
      ∀ j, ∃ i, c (f j) ≤ i ∧ i < c (f (j+1)) ∧ (l i).1.val-1 = k := by
  let encode := fun j => ((z (c j)).1,fun i => (⟨(z (c j)).2 i,
    Nat.lt_succ_of_le (fit _ _)⟩ : Fin (n+1)))
  obtain ⟨⟨q,x⟩,many⟩ := finite_often encode
  obtain ⟨⟨a,h⟩,hits⟩ := peak
  choose wait ge get using hits
  choose idx after eq using many
  let advanceCut := fun j => idx (max a (max j (wait (c j))+1))
  let f := fun j => Nat.rec (motive := fun _ => ℕ) (idx a) (fun _ i => advanceCut i) j
  have ready : ∀ j, a ≤ c (f j) ∧ encode (f j) = (q,x) := by
    rintro (_|j)
    · exact ⟨(after a).trans (grow _),eq a⟩
    · exact ⟨((le_max_left ..).trans (after _)).trans (grow _),eq _⟩
  have jump : ∀ j, f j < f (j+1) ∧ wait (c (f j)) < c (f (j+1)) := by
    intro j
    have step : max a (max (f j) (wait (c (f j)))+1) ≤ f (j+1) := after _
    have := grow (f (j+1))
    omega
  refine ⟨q,fun i => (x i).val,f,fun j => (jump j).1,?_,
    fun j i u => h i ((ready j).1.trans u),
    fun j => ⟨_,ge _,(jump j).2,get _⟩⟩
  intro j
  have e := (ready j).2
  exact Prod.ext (congrArg (fun b : Boundary Q C n => b.1) e)
    (funext fun i => congrArg (fun b : Boundary Q C n => (b.2 i).val) e)

theorem covered_loops [Fintype Q] [Fintype C]
    (realLetter : ∀ i x y u, (w i).edge x y u → 0 < u.1.val)
    (c : ℕ → ℕ) (grow : ∀ j, j ≤ c j)
    (P : ℕ → (Letter Q C r)) (B : ℕ → ℕ → (Letter Q C r))
    (pre : ∀ j, Covers n (chunk w 0 (c j)) (P j))
    (groups : ∀ i j, i < j → Covers n (chunk w (c i) (c j-c i)) (B i j))
    (ok : AcceptsAt w p n) :
    ∃ (q : Q) (f : ℕ → ℕ), (∃ l, (P (f 0)).edge p q l) ∧
      ∀ j, f j < f (j+1) ∧ ∃ l, (B (f j) (f (j+1))).edge q q l ∧ good l ∧ EvenCode l := by
  obtain ⟨z,l,init,path,k,even,peak⟩ := ok
  obtain ⟨q,x,f,jump,repeatAt,upper,hit⟩ :=
    recurrent_cuts c grow (fun i => (path i).1) peak
  refine ⟨q,f,?_,fun j => ⟨jump j,?_⟩⟩
  · obtain ⟨u,t,_⟩ := run_chunk path 0 (c (f 0)) (Nat.zero_le _)
    rw [init,repeatAt,Nat.sub_zero] at t
    exact ⟨u,pre (f 0) _ _ _ _ _ t⟩
  · obtain ⟨i,a,b,m⟩ := hit j
    obtain ⟨u,t,lw,hi⟩ := run_chunk path _ _ (a.trans b.le)
    rw [repeatAt,repeatAt] at t
    have ht := hi (k+1) (fun y e _ => by have := upper j y e; omega)
    have lo := lw i a b
    have pos := realLetter _ _ _ _ (path i).2.1
    have e : u.1.val-1 = k := by omega
    exact ⟨u,groups _ _ (jump j) _ _ _ _ _ t,closed_good (p := q) (x := x) t,
      by omega,by rw [e,even]⟩

end Parity
