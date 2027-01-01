module
public import Parity.WordGame

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "N" => Depth Q C r
local notation "Full" => Tower (Batch Q C r) (Depth Q C r)
local notation "Light" => Tower (Bank (B Q C r)) (Depth Q C r)
local notation "Plan" => Tower (Request (B Q C r)) (Depth Q C r)
local notation "Color" => Fin (2 * Depth Q C r + 1)

theorem lift_execution (p : Q) (a : ℕ → M) (d : ℕ → Plan) (b : ℕ → Light) (o : ℕ → Color)
    (ini : b 0 = fill (bank []) N)
    (update : ∀ i, let y := cascade p 0 (b i) (a i) (d i)
                   b (i+1) = y.1 ∧ o (i+1) = clip (2*N) y.2) :
    ∃ s, Execution p a s (fun i => (o (i+1)).val) := by
  let Layer := fun i => {s : Full // Clean s ∧ compact s = b i}
  have go : ∀ i, ∀ t : Layer i, ∃ u : Layer (i+1),
      Move p 0 t.val (raw (a i)) u.val (o (i+1)).val := by
    intro i t
    obtain ⟨u,c,mv,eq⟩ := cascade_move p 0 (a := raw (a i)) t.property.1 (size_range _).2 (d i)
    change cascade p 0 (compact t.val) (a i) (d i) = _ at eq
    rw [t.property.2] at eq
    have e := update i
    rw [eq] at e
    have ok := move_data mv t.property.1 (size_range _).2
    have high : c ≤ 2*N := by simpa using ok.2.2.2
    refine ⟨⟨u,ok.1,e.1.symm⟩,?_⟩
    change Move p 0 t.val (raw (a i)) u (o (i+1)).val
    rw [e.2]
    exact (show (clip (2*N) c).val = c from min_eq_left high).symm ▸ mv
  choose next valid using go
  let s := fun i => Nat.rec (motive := Layer)
    ⟨_,(initial N 0).1,(initial N 0).2.2.2.trans ini.symm⟩ next i
  exact ⟨fun i => (s i).val,rfl,fun i => valid i (s i)⟩

variable {X A D : Type} (G : WordGame X A D Q C r)

theorem project_policy (h : FiniteForce (game G) true (root G)) : BoundedGame G := by
  obtain ⟨F,fin,z₀,start⟩ := h
  let := Fintype.ofFinite F.Z
  have act : ∀ z, ∃ a, (game G).legal (F.atPos z) a ∧
      ∀ d, ∃ y, F.edge z a d y ∧ F.atPos y = (game G).next (F.atPos z) a d := by
    intro z
    obtain ⟨a,l,u⟩ := F.act z
    exact ⟨a,l,fun d => ((u d).resolve_left (by simp [game])).2⟩
  choose offer legal hnext using act
  choose next edge pos using hnext
  let run := fun v : List D => List.rec (motive := fun _ => F.Z)
    z₀ (fun d _ t => next t d) v
  let σ := fun v => (offer (run v)).2.1
  have view : ∀ v, (F.atPos (run v)).1 = state G σ v := by
    intro v
    induction v with
    | nil => exact congrArg Prod.fst start
    | cons d v ih =>
      change (F.atPos (next (run v) d)).1 = _
      rw [pos]
      exact congrArg (fun x => G.next x (σ v) d) ih
  refine ⟨uniform Q C r (Fintype.card F.Z),σ,?_⟩
  intro δ
  let z := run ∘ nodes δ
  let o := fun i => (F.atPos (z i)).2.2
  let b := fun i => (F.atPos (z i)).2.1
  let d := fun i => (offer (z i)).2.2 (δ i)
  have e : ∀ i, z (i+1) = next (z i) (δ i) := fun _ => rfl
  have path : ∀ i, F.edge (z i) (offer (z i)) (δ i) (z (i+1)) := fun i => edge _ _
  have cyc := policy_cycle (c := fun i => (o (i+1)).val) (a := offer ∘ z) F path
    (fun i => congrArg Fin.val (legal _)) (fun _ _ v => congrArg offer v)
  obtain ⟨s,ex⟩ := lift_execution G.start (letters G σ δ) d b o
    (congrArg (fun y => y.2.1) start) (fun i => by
      have u := pos (z i) (δ i)
      rw [← e] at u
      have eq : (F.atPos (z i)).1 = state G σ (nodes δ i) := view _
      dsimp only [game] at u
      rw [eq] at u
      exact ⟨congrArg (fun y => y.2.1) u,congrArg (fun y => y.2.2) u⟩)
  exact reverse_trace ex cyc.2 cyc.1

-- No cap or bound on the private run is an input to the computation.
theorem word_decision [Fintype X] [Fintype A] [Fintype D] [DecidableEq D] :
    decideGame G = true ↔
      ∃ n : ℕ, ∃ σ : List D → A, ∀ δ : ℕ → D,
        AcceptsAt (unpack ∘ letters G σ δ) G.start n := by
  rw [game_iff]
  exact ⟨project_policy G,fun h => (finite_contest_determined (ceiling G) (root G)).resolve_right
    (fun lose => exclusive (build_policy G h) (forget_policy lose))⟩

end Pipeline
end Parity
