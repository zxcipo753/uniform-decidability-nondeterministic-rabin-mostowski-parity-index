module
public import Parity.Positional

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {X A D S : Type} {r : ℕ}

theorem flip {a : ℕ → ℕ} {k : ℕ} (bd : ∀ i, a i ≤ k) :
    Wins (fun i => a i + 1) ↔ ¬ Wins a := by
  obtain ⟨h,p⟩ := bounded_peak a bd
  obtain ⟨b,le⟩ := p.1
  have q : Peak (fun i => a i+1) (h+1) :=
    ⟨⟨b,fun i e => Nat.succ_le_succ (le _ e)⟩,fun j => by
      obtain ⟨i,u,e⟩ := p.2 j
      exact ⟨i,u,congrArg Nat.succ e⟩⟩
  constructor
  · rintro ⟨j,x,t⟩ ⟨i,y,u⟩
    have := peak_unique t q
    have := peak_unique u p
    omega
  · exact fun no => ⟨h+1,by have : h%2 ≠ 0 := fun e => no ⟨h,e,p⟩; omega,q⟩

structure Board (X A D : Type) where
  start : X
  legal : X → A → Prop
  next : X → A → D → X

def Branching (B : Board X A D) (W : (ℕ → A) → Prop) :=
  ∃ (x : List D → X) (a : List D → A), x [] = B.start ∧
    (∀ v, B.legal (x v) (a v) ∧ ∀ d, x (d::v) = B.next (x v) (a v) d) ∧
    ∀ u, Branch u → W (a ∘ u)

def Refutes (B : Board X A D) (W : (ℕ → A) → Prop) (f : X → A → D) :=
  ∀ (x : ℕ → X) (a : ℕ → A), x 0 = B.start →
    (∀ i, B.legal (x i) (a i) ∧ x (i+1) = B.next (x i) (a i) (f (x i) (a i))) → W a

variable (B : Board X A D) (F : Scanner A S r)

def boardContest : Contest (X × S) (A × Fin r) D where
  legal x a := B.legal x.1 a.1 ∧ a.2 = F.color x.2
  color a := a.2.val + 1
  next x a d := (B.next x.1 a.1 d,F.step x.2 a.1)
  result _ _ _ := none

theorem board_ceiling : GameCeiling (boardContest B F) (r+1) :=
  fun _ a _ _ => Nat.succ_lt_succ a.2.isLt

theorem unfold_board (win : CanForce (boardContest B F) true (B.start,F.init)) :
    Branching B (fun a => ¬ Scans F a) := by
  obtain ⟨G,i,init⟩ := win
  have act : ∀ z, ∃ a, (boardContest B F).legal (G.atPos z) a ∧
      ∀ d, ∃ y, G.edge z a d y ∧ G.atPos y = (boardContest B F).next (G.atPos z) a d := by
    intro z
    obtain ⟨a,h,t⟩ := G.act z
    exact ⟨a,h,fun d => ((t d).resolve_left (fun h => by cases h)).2⟩
  choose a leg move using act
  choose next edge pos using move
  let z := fun v : List D => List.rec (motive := fun _ => G.Z) i (fun d _ t => next t d) v
  let y := fun v => (G.atPos (z v)).2
  refine ⟨fun v => (G.atPos (z v)).1,fun v => (a (z v)).1,congrArg Prod.fst init,
    fun v => ⟨(leg _).1,fun d => congrArg Prod.fst (pos (z v) d)⟩,?_⟩
  intro u br
  choose d child using br.2
  have path : ∀ j, G.edge (z (u j)) (a (z (u j))) (d j) (z (u (j+1))) := by
    intro j; rw [child]; exact edge _ _
  have w := (G.forever (z ∘ u) (a ∘ z ∘ u) d path).mpr rfl
  have scan : ∀ j, y (u (j+1)) = F.step (y (u j)) (a (z (u j))).1 := by
    intro j; rw [child]; exact congrArg Prod.snd (pos _ _)
  change ¬ Scans F (fun j => (a (z (u j))).1)
  rw [scans_iff F _ (y ∘ u) (by rw [Function.comp_apply,br.1]; exact congrArg Prod.snd init) scan]
  apply (flip (k := r) (fun j => (F.color (y (u j))).isLt.le)).mp
  have align : ∀ t, (a t).2 = F.color (G.atPos t).2 := fun t => (leg t).2
  simpa only [boardContest,Function.comp_def,align,y] using w

theorem build_board (win : Branching B (fun a => ¬ Scans F a)) :
    CanForce (boardContest B F) true (B.start,F.init) := by
  obtain ⟨x,a,start,step,win⟩ := win
  let v := fun u : List D => List.rec (motive := fun _ => S) F.init
    (fun _ t s => F.step s (a t)) u
  let offer := fun t => (a t,F.color (v t))
  let link := fun t o d u => o = offer t ∧ u = d::t
  have all : AllWin (fun t => (F.color (v t)).val + 1) := by
    intro u br
    apply (flip (a := fun j => (F.color (v (u j))).val) (k := r) (fun j => (F.color _).isLt.le)).mpr
    refine fun bad => win u br ((scans_iff F (a ∘ u) (v ∘ u) (by rw [Function.comp_apply,br.1]) (by
      intro j; obtain ⟨d,e⟩ := br.2 j; rw [Function.comp_apply,e]; rfl)).mpr bad)
  refine ⟨⟨List D,fun u => (x u,v u),link,?_,?_⟩,[],Prod.ext start rfl⟩
  · intro u
    exact ⟨offer u,⟨(step u).1,rfl⟩,fun d =>
      Or.inr ⟨rfl,d::u,⟨rfl,rfl⟩,Prod.ext ((step u).2 d) rfl⟩⟩
  · intro u o d path
    have ch : Chain u := fun i => ⟨d i,(path i).2⟩
    have e : ∀ i, o i = offer (u i) := fun i => (path i).1
    exact ⟨fun _ => rfl,fun _ => by simp only [Function.comp_def,e]; exact chain_win all ch⟩

end Pipeline
end Parity
