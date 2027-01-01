module
public import Parity.Contest

@[expose] public section
namespace Parity
open scoped Classical

variable {X A D : Type} {G : Contest X A D} {b : Bool} {x : X} {k : ℕ}

theorem terminal_policy (h : ForceRound G b x (fun a d => G.result x a d = some b)) :
    CanForce G b x := by
  refine ⟨⟨Unit,fun _ => x,fun _ _ _ _ => False,fun _ => ?_,?_⟩,(),rfl⟩
  · exact map_round (G := G) rfl h (fun _ _ e => Or.inl e)
  · exact fun _ _ _ p => False.elim (p 0)

theorem terminal_determined (limit : GameCeiling G 0) (x : X) :
    CanForce G true x ∨ CanForce G false x := by
  by_cases h : ∃ a, G.legal x a ∧ ∀ d, G.result x a d = some true
  · exact Or.inl (terminal_policy h)
  right
  apply terminal_policy
  intro a l
  have z : ¬ ∀ d, G.result x a d = some true := fun u => h ⟨a,l,u⟩
  obtain ⟨d,m⟩ := not_forall.mp z
  refine ⟨d,?_⟩
  cases e : G.result x a d with
  | none => exact False.elim (Nat.not_lt_zero _ (limit _ _ _ e))
  | some r =>
    cases r
    · exact e
    · exact False.elim (m e)

-- On the first top-color move the player disfavored by that color
-- switches permanently to a winning strategy of the original game.
theorem escape_cut {P : X → Prop} [DecidablePred P]
    (sub : ∀ y, P y → CanForce G (!b) y) (win : CanForce (ceilingGame G k b P) (!b) x) : CanForce G (!b) x := by
  obtain ⟨B,z0,init⟩ := win
  obtain ⟨F,all⟩ := all_winners G (!b)
  let pos := Sum.elim B.atPos F.atPos
  let edge : B.Z ⊕ F.Z → A → D → B.Z ⊕ F.Z → Prop := fun z a d t =>
    match z,t with
    | .inl i,.inl j => B.edge i a d j
    | .inl _,.inr _ => True
    | .inr _,.inl _ => False
    | .inr i,.inr j => F.edge i a d j
  refine ⟨⟨_,pos,edge,?_,?_⟩,Sum.inl z0,init⟩
  · rintro (i|i)
    · apply map_round (G := ceilingGame G k b P) rfl (B.act i)
      rintro a d (h|⟨h,t,v,e⟩)
      · rcases cut_end h with u|⟨u,_,w⟩
        · exact Or.inl u
        obtain ⟨j,r⟩ := all _ (sub _ (w.mp rfl))
        exact Or.inr ⟨u,.inr j,trivial,r⟩
      · exact Or.inr ⟨(cut_live h).1,.inl t,v,e⟩
    · apply map_round (G := G) rfl (F.act i)
      rintro a d (h|⟨h,t,v,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h,.inr t,v,e⟩
  · intro z a d path
    by_cases hit : ∃ j i, z j = Sum.inr i
    · obtain ⟨m,u,h⟩ := hit
      have tail : ∀ i, ∃ t, z (m+i) = Sum.inr t := by
        intro i
        induction i with
        | zero => exact ⟨u,h⟩
        | succ i ih =>
          obtain ⟨t,v⟩ := ih
          have e := path (m+i)
          rw [v] at e
          cases r : z (m+i+1) with
          | inl j => rw [r] at e; exact False.elim e
          | inr j => exact ⟨j,rfl⟩
      choose t ids using tail
      have play : ∀ i, F.edge (t i) (a (m+i)) (d (m+i)) (t (i+1)) := by
        intro i
        have e := path (m+i)
        rw [ids,show m+i+1 = m+(i+1) from rfl,ids] at e
        exact e
      apply Iff.trans _ (F.forever t _ _ play)
      apply wins_tail m
      intro i hi
      rw [Function.comp_apply,Function.comp_apply,Nat.add_sub_of_le hi]
    have before : ∀ j, ∃ t, z j = Sum.inl t := by
      intro j
      cases r : z j with
      | inl t => exact ⟨t,rfl⟩
      | inr t => exact False.elim (hit ⟨j,t,r⟩)
    choose t ids using before
    apply B.forever t a d
    intro i
    have e := path i
    rw [ids,ids] at e
    exact e

theorem recurrent_top {u : ℕ → ℕ} (le : ∀ i, u i ≤ k)
    (often : Often (fun i => u i = k)) : Wins u ↔ k % 2 = 0 := by
  have p : Peak u k := ⟨⟨0,fun i _ => le i⟩,often⟩
  exact ⟨fun ⟨j,e,q⟩ => (peak_unique q p) ▸ e,fun e => ⟨k,e,p⟩⟩

-- Repeated transfers are harmless for the player favored by the ceiling.
theorem resume_cut {P : X → Prop} [DecidablePred P] (limit : GameCeiling G (k+1)) (side : (k % 2 = 0 ↔ b = true))
    (cover : ∀ y, ¬ P y → CanForce (ceilingGame G k b P) b y)
    (start : ¬ P x) : CanForce G b x := by
  obtain ⟨F,all⟩ := all_winners (ceilingGame G k b P) b
  obtain ⟨i,init⟩ := all x (cover x start)
  let edge := fun z a d t => G.result (F.atPos z) a d = none ∧
    (G.color a ≠ k → F.edge z a d t)
  refine ⟨⟨F.Z,F.atPos,edge,?_,?_⟩,i,init⟩
  · intro z
    apply map_round (G := ceilingGame G k b P) rfl (F.act z)
    rintro a d (h|⟨h,t,v,e⟩)
    · rcases cut_end h with u|⟨u,color,w⟩
      · exact Or.inl u
      have no : ¬ P (G.next (F.atPos z) a d) := fun h => by
        have := w.mpr h
        cases b <;> contradiction
      obtain ⟨j,r⟩ := all _ (cover _ no)
      exact Or.inr ⟨u,j,⟨u,fun bad => False.elim (bad color)⟩,r⟩
    · exact Or.inr ⟨(cut_live h).1,t,⟨(cut_live h).1,fun _ => v⟩,e⟩
  · intro z a d path
    by_cases often : Often (fun i => G.color (a i) = k)
    · exact (recurrent_top (fun i => Nat.le_of_lt_succ (limit _ _ _ (path i).1)) often).trans side
    obtain ⟨j,v⟩ := no_often often
    exact tail_policy F z a d j (fun l m => (path l).2 (v l m))

theorem contest_determined (limit : GameCeiling G k) (x : X) :
    CanForce G true x ∨ CanForce G false x := by
  induction k generalizing G x with
  | zero => exact terminal_determined limit x
  | succ k ih =>
    let b := decide (k % 2 = 0)
    let P := CanForce G (!b)
    have bounded : GameCeiling (ceilingGame G k b P) k := by
      intro y a d h
      obtain ⟨live,ne⟩ := cut_live h
      have := limit _ _ _ live
      change G.color a < k
      omega
    have cover : ∀ y, ¬ CanForce G (!b) y → CanForce (ceilingGame G k b P) b y := by
      intro y no
      have z : ¬ CanForce (ceilingGame G k b P) (!b) y := fun h => no (escape_cut (fun _ u => u) h)
      have both := ih bounded y
      generalize (ceilingGame G k b P) = H at z both ⊢
      generalize b = u at z both ⊢
      cases u
      · exact both.resolve_left z
      · exact both.resolve_right z
    have ok : CanForce G (!b) x ∨ CanForce G b x :=
      or_iff_not_imp_left.mpr (resume_cut (P := P) limit (by simp [b]) cover)
    generalize b = u at ok
    cases u
    · exact ok
    · exact ok.symm

end Parity
