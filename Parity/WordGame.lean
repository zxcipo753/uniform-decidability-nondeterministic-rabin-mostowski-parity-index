module
public import Parity.FiniteSolver

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

-- One round has a first move and a public response. One side can have
-- no effect on a given round, as in alternating turn-based arenas.
structure WordGame (X A D Q C : Type) (r : ℕ) where
  root : X
  start : Q
  next : X → A → D → X
  letter : X → A → D → B Q C r
  positive : ∀ x a d u v l, (letter x a d).cell u v l = true → 0 < l.1.val

variable {X A D : Type} (G : WordGame X A D Q C r)

def state (σ : List D → A) : List D → X
  | [] => G.root
  | d :: t => G.next (state σ t) (σ t) d

def letters (σ : List D → A) (δ : ℕ → D) (i : ℕ) :=
  G.letter (state G σ (nodes δ i)) (σ (nodes δ i)) (δ i)

def BoundedGame :=
  ∃ n : ℕ, ∃ σ : List D → A, ∀ δ : ℕ → D, AcceptsAt (unpack ∘ letters G σ δ) G.start n

local notation "N" => Depth Q C r
local notation "Full" => Tower (Batch Q C r) (Depth Q C r)
local notation "Light" => Tower (Bank (B Q C r)) (Depth Q C r)
local notation "Plan" => Tower (Request (B Q C r)) (Depth Q C r)
local notation "Color" => Fin (2 * Depth Q C r + 1)
local notation "Pos" => X × Light × Color
local notation "Act" => Color × A × (D → Plan)

def clip (n : ℕ) (k : ℕ) : Fin (n+1) := ⟨min k n,Nat.lt_succ_of_le (min_le_right ..)⟩

def game : Contest (Pos) (Act) D where
  legal x a := a.1 = x.2.2
  next x a d :=
    let out := cascade G.start 0 x.2.1 (G.letter x.1 a.2.1 d) (a.2.2 d)
    (G.next x.1 a.2.1 d,out.1,clip (2*N) out.2)
  color a := a.1.val
  result _ _ _ := none

def root : Pos := (G.root,fill (bank []) N,clip _ 0)

theorem ceiling : GameCeiling (game G) (2*N+1) :=
  fun _ a _ _ => a.1.isLt

abbrev enumerateMaps (Y T : Type) [Fintype Y] [Fintype T] [DecidableEq Y] :
    Fintype (Y → T) := Pi.instFintype

instance : Fintype (Bank M) :=
  let f := enumerateMaps M (FactorMemory M)
  let g := @enumerateMaps M (M → FactorMemory M) _ f _
  let h := @enumerateMaps M (M → M → FactorMemory M) _ g _
  @instFintypeProd _ _ _ h

instance [Fintype D] [DecidableEq D] : Fintype (D → Plan) := enumerateMaps _ _

def decideGame [Fintype X] [Fintype A] [Fintype D] [DecidableEq D] :=
  computeParity (fun x a => decide (a.1 = x.2.2)) (2*N+1) (game G) (root G)

theorem game_iff [Fintype X] [Fintype A] [Fintype D] [DecidableEq D] :
    decideGame G = true ↔ FiniteForce (game G) true (root G) :=
  compute_iff (ceiling G) (enabled := fun x a => decide (a.1 = x.2.2)) (fun x a => by change decide (a.1 = x.2.2) = true ↔ a.1 = x.2.2; simp) _

-- The plan is a function of the opponent move. Its only purpose is to
-- update the public finite state after observing the resulting letter.
theorem online_plan {n : ℕ} (σ : List D → A) :
    ∃ (s : List D → Full) (act : List D → D → Plan) (o : List D → Color),
      s [] = fill [] N ∧ o [] = clip _ 0 ∧ (∀ v, Protected n (s v)) ∧
      ∀ v d, let a := G.letter (state G σ v) (σ v) d
             Move G.start 0 (s v) (raw a) (s (d::v)) (o (d::v)).val ∧
             cascade G.start 0 (compact (s v)) a (act v d) = (compact (s (d::v)),(o (d::v)).val) := by
  let Safe := {s : Full // Clean s ∧ Protected n s}
  have step : ∀ (t : Safe) (a : M), ∃ (d : Plan) (u : Safe) (o : Color),
      Move G.start 0 t.val (raw a) u.val o.val ∧
      cascade G.start 0 (compact t.val) a d = (compact u.val,o.val) := by
    intro t a
    obtain ⟨d,u,c,mv,e,pr⟩ := cascade_guard G.start 0 t.property.1 (a := raw a)
      (size_range _).2 t.property.2 (raw_cover _ _)
    have ok := move_data mv t.property.1 (size_range _).2
    exact ⟨d,⟨u,ok.1,pr⟩,⟨c,Nat.lt_succ_of_le (by simpa using ok.2.2.2)⟩,mv,e⟩
  choose req go out ok using step
  let a := fun v d => G.letter (state G σ v) (σ v) d
  let run := fun v : List D => List.rec (motive := fun _ => Safe)
    ⟨_,(initial N n).1,(initial N n).2.1⟩ (fun d t u => go u (a t d)) v
  let o : List D → Color := fun v => match v with
    | [] => clip _ 0
    | d::t => out (run t) (a t d)
  exact ⟨fun v => (run v).val,fun t d => req (run t) (a t d),o,rfl,rfl,
    fun v => (run v).property.2,fun t d => ok (run t) (a t d)⟩

theorem build_policy (h : BoundedGame G) : CanForce (game G) true (root G) := by
  obtain ⟨n,σ,ok⟩ := h
  obtain ⟨s,act,o,ini,first,prot,step⟩ := online_plan G (n := n) σ
  let atV : List D → (Pos) := fun v => (state G σ v,compact (s v),o v)
  let offer : List D → (Act) := fun v => (o v,σ v,act v)
  let edge := fun v a d w => a = offer v ∧ w = d::v
  have win : AllWin (fun v => (o v).val) := by
    intro u br
    choose δ child using br.2
    have eq : u = nodes δ := by
      funext i
      induction i with
      | zero => exact br.1
      | succ i ih => rw [child,ih,nodes]
    subst u
    have ex : Execution G.start (letters G σ δ) (s ∘ nodes δ)
        (fun i => (o (nodes δ (i+1))).val) :=
      ⟨ini,fun i => (step (nodes δ i) (δ i)).1⟩
    exact (wins_tail 1 (q := fun i => (o (nodes δ (i+1))).val)
      (by rintro (_|i) hi; · omega
          rfl)).mpr (forward_trace ex (fun _ => prot _)
            (fun _ => G.positive _ _ _) (ok δ))
  refine ⟨⟨List D,atV,edge,?_,?_⟩,[],?_⟩
  · intro v
    refine ⟨offer v,rfl,fun d => Or.inr ⟨rfl,d::v,⟨rfl,rfl⟩,?_⟩⟩
    have e := (step v d).2
    dsimp only [atV,offer,game]
    rw [e]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (min_eq_left
      (Nat.le_of_lt_succ (o (d::v)).isLt)).symm))
  · intro v a d path
    have ch : Chain v := fun i => ⟨d i,(path i).2⟩
    have e : ∀ i, a i = offer (v i) := fun i => (path i).1
    exact ⟨fun _ => rfl,fun _ => by
      simp only [Function.comp_def,e]
      exact chain_win win ch⟩
  · simp only [atV,ini,first,(initial N n).2.2.2,root,state]

end Pipeline
end Parity
