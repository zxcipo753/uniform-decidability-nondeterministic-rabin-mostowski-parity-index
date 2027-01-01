module
public import Parity.PolicyMemory
public import Parity.WordTrace

@[expose] public section
namespace Parity
namespace Pipeline

variable {X A D : Type} [Fintype X] [Fintype A] [Fintype D]

-- Finite quantifiers suffice even for action spaces consisting of functions.
def computeParity (enabled : X → A → Bool) : ℕ → Contest X A D → X → Bool
  | 0, G => fun x => decide (∃ a, enabled x a = true ∧ ∀ d, G.result x a d = some true)
  | k+1, G =>
    let b := decide (k % 2 = 0)
    let F := fun p x =>
      computeParity enabled k (ceilingGame G k b (fun z => p z = true)) x == (!b)
    let bad := saturate F (Fintype.card X) (fun _ => false)
    fun x => if bad x then !b else b

theorem compute_eq (k : ℕ) (G : Contest X A D) (menu : Menu G) :
    computeParity menu.enabled k G = solveParity k G menu := by
  induction k generalizing G with
  | zero =>
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [computeParity,solveParity,decide_eq_true_eq,final_spec]
    simp only [menu.spec]
  | succ k ih =>
    rw [computeParity,solveParity]
    let b := decide (k%2 = 0)
    have eq : ∀ p : X → Bool,
        computeParity menu.enabled k (ceilingGame G k b (fun z => p z = true)) =
        solveParity k _ (subMenu menu k b p) := fun p => ih _ (subMenu menu k b p)
    simp only [b] at eq
    simp only [eq]

theorem compute_iff {k : ℕ} {G : Contest X A D} (bd : GameCeiling G k)
    {enabled : X → A → Bool} (correct : ∀ x a, enabled x a = true ↔ G.legal x a) (x : X) :
    computeParity enabled k G x = true ↔ FiniteForce G true x := by
  classical
  let menu : Menu G := ⟨Finset.univ.toList,Finset.univ.toList,enabled,
    fun _ => by simp,fun _ => by simp,correct⟩
  rw [show computeParity enabled k G = solveParity k G menu from compute_eq k G menu,solve_iff bd]
  exact ⟨fun h => (finite_contest_determined bd x).resolve_right
    (fun n => exclusive h (forget_policy n)),forget_policy⟩

omit [Fintype X] [Fintype A] [Fintype D] in
theorem policy_cycle {G : Contest X A D} (F : Policy G true) {z : ℕ → F.Z}
    {a : ℕ → A} {d : ℕ → D} {c : ℕ → ℕ}
    (path : ∀ i, F.edge (z i) (a i) (d i) (z (i+1)))
    (delay : ∀ i, G.color (a (i+1)) = c i)
    (consistent : ∀ i j, z i = z j → a i = a j) : Wins c ∧ NoOdd z c := by
  constructor
  · apply (wins_tail (p := G.color ∘ a) 1 _).mp ((F.forever z a d path).mpr rfl)
    rintro (_|i) hi
    · omega
    · exact delay i
  intro i t lt same odd bound
  let f := cursor i t
  have link : ∀ j, z (f (j+1)) = z (f j+1) := by
    intro j
    unfold f
    rw [cursor]
    split
    · rename_i eq; rw [eq,same]
    · rfl
  have w := (F.forever (z ∘ f) (a ∘ f) (d ∘ f) (fun j => by
    simp only [Function.comp_apply,link]; exact path _)).mpr rfl
  have shifted : Wins (c ∘ f) := by
    apply (wins_tail (p := G.color ∘ (a ∘ f)) 1 _).mp w
    rintro (_|j) h
    · omega
    · rw [Function.comp_apply,Function.comp_apply,consistent _ _ (link j)]
      exact delay _
  obtain ⟨u,even,peak⟩ := shifted
  have eq := peak_unique peak (cursor_peak lt c _ bound ⟨_,le_rfl,lt,rfl⟩)
  omega

end Pipeline
end Parity
