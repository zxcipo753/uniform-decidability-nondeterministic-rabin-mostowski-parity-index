module
public import Parity.BoundedWord
public import Parity.PathGames

@[expose] public section
namespace Parity
namespace Pipeline

variable {X O D Q C Y : Type} {r k n : ℕ} (R : Replies X O D Q C r)
  (F : Scanner (B Q C r) Y k)

def fixedGame : Contest (X × Y) (O × Fin k) D where
  legal x a := a.2 = F.color x.2
  next x a d := (R.next x.1 a.1 d,F.step x.2 (R.letter x.1 a.1 d))
  color a := a.2.val+1
  result _ _ _ := none

def Reads (n : ℕ) :=
  ∀ a : ℕ → B Q C r, (∀ i x y l, (a i).cell x y l = true → 0 < l.1.val) →
    (Scans F a ↔ AcceptsAt (unpack ∘ a) R.first n)

theorem refute_first (reads : Reads R F n) (branch : BranchProperty R n)
    (win : CanForce (fixedGame R F) true (R.init,F.init)) : False := by
  obtain ⟨G,i,init⟩ := win
  have act : ∀ z, ∃ a, (fixedGame R F).legal (G.atPos z) a ∧
      ∀ d, ∃ y, G.edge z a d y ∧ G.atPos y = (fixedGame R F).next (G.atPos z) a d := by
    intro z
    obtain ⟨a,h,t⟩ := G.act z
    exact ⟨a,h,fun d => ((t d).resolve_left (fun h => by cases h)).2⟩
  choose a legal move using act
  choose next edge pos using move
  let z := fun v : List D => List.rec (motive := fun _ => G.Z) i (fun d _ t => next t d) v
  let x := fun v => (G.atPos (z v)).1
  let offer := fun v => (a (z v)).1
  obtain ⟨δ,ok⟩ := branch x offer (congrArg Prod.fst init)
    (fun v d => congrArg Prod.fst (pos (z v) d))
  let path := z ∘ nodes δ
  let y := fun i => (G.atPos (path i)).2
  let w := fun i => R.letter (x (nodes δ i)) (offer (nodes δ i)) (δ i)
  have win := (scans_iff F w y (congrArg Prod.snd init)
    (fun i => congrArg Prod.snd (pos (path i) (δ i)))).mp
    ((reads w (fun _ => R.positive _ _ _)).mpr ok)
  have lose := (G.forever path (a ∘ path) δ (fun i => edge _ _)).mpr rfl
  have eq : ∀ t, (a t).2 = F.color (G.atPos t).2 := legal
  apply (flip (k := k) (a := fun i => (F.color (y i)).val) (fun _ => (Fin.isLt _).le)).mp _ win
  simpa only [fixedGame,Function.comp_def,eq,y] using lose

theorem reply_policy (reads : Reads R F n)
    (win : CanForce (fixedGame R F) false (R.init,F.init)) : Responds R n := by
  obtain ⟨G,i,init⟩ := win
  let offer := fun z (a : O) => (a,F.color (G.atPos z).2)
  have act : ∀ z a, ∃ d y, G.edge z (offer z a) d y ∧
      G.atPos y = (fixedGame R F).next (G.atPos z) (offer z a) d := by
    intro z a
    obtain ⟨d,t⟩ := G.act z (offer z a) rfl
    exact ⟨d,((t.resolve_left (fun h => by cases h))).2⟩
  choose d next edge pos using act
  let z := fun v : List O => List.rec (motive := fun _ => G.Z) i (fun a _ t => next t a) v
  let σ := fun v a => d (z v) a
  have eq : ∀ v, (G.atPos (z v)).1 = state (asGame R) σ v := by
    intro v
    induction v with
    | nil => exact congrArg Prod.fst init
    | cons a v ih =>
      change (G.atPos (next (z v) a)).1 = _
      rw [pos]
      exact congrArg (fun q => R.next q a (σ v a)) ih
  refine ⟨σ,fun ω => ?_⟩
  let path := z ∘ nodes ω
  let y := fun i => (G.atPos (path i)).2
  let w := letters (asGame R) σ ω
  have step : ∀ i, y (i+1) = F.step (y i) (w i) := by
    intro j
    have e : y (j+1) = F.step (y j)
        (R.letter (G.atPos (z (nodes ω j))).1 (ω j) (σ (nodes ω j) (ω j))) :=
      congrArg Prod.snd (pos (path j) (ω j))
    rw [eq] at e
    exact e
  apply (reads w (fun _ => R.positive _ _ _)).mp
  apply (scans_iff F w y (congrArg Prod.snd init) step).mpr
  by_contra no
  have lose := (flip (k := k) (fun i => (F.color (y i)).isLt.le)).mpr no
  exact Bool.noConfusion ((G.forever path (fun i => offer (path i) (ω i))
    (fun i => d (path i) (ω i)) (fun i => edge _ _)).mp lose)

variable [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

theorem fixed_determinacy (n : ℕ) : BranchProperty R n ↔ Responds R n := by
  let H := restrictCost (C := C) R.first n r
  let f := determinize H
  have reads : Reads R f n := fun w h => (determinize_iff H w).trans (cost_iff R.first n h)
  have bd : GameCeiling (fixedGame R f) (2*Depth (Boundary Q C n) Empty r+2) :=
    fun _ a _ _ => Nat.succ_lt_succ a.2.isLt
  exact ⟨fun h => reply_policy R f reads ((contest_determined bd _).resolve_left
    (refute_first R f reads h)),responding_branch R⟩

theorem decide_branches [Fintype X] [Fintype O] [DecidableEq O] [Fintype D] :
    decideGame (asGame R) = true ↔ ∃ n, BranchProperty R n := by
  rw [word_decision]
  exact exists_congr fun n => (fixed_determinacy R n).symm

end Pipeline
end Parity
