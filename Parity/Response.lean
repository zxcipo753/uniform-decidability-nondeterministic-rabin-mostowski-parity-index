module
public import Parity.PathGames

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {X A D Y : Type} {r : ℕ} {S : Finset ℕ} {P : Pairs A ℕ}

def ReadsFrom (F : Scanner A Y r) (W : (ℕ → A) → Prop) (y : Y) :=
  ∀ (a : ℕ → A) (v : ℕ → Y), v 0 = y → (∀ i, v (i+1) = F.step (v i) (a i)) →
    Wins (fun i => (F.color (v i)).val) → W a

theorem reads_next {F : Scanner A Y r} {y : Y}
    (ok : ReadsFrom F (FairPairs P S) y) (e : A) :
    ReadsFrom F (FairPairs P S) (F.step y e) := by
  intro a v init path win
  have h := ok (prepend e a) (prepend y v) rfl (by rintro (_|i); exact init; exact path _)
    ((wins_tail (q := fun i => (F.color (v i)).val) 1 (by rintro (_|i) h <;> first | omega | rfl)).mpr win)
  obtain ⟨i,m,o,b,t⟩ := h
  refine ⟨i,m,fun j => ?_,b,fun j l => t (j+1) (by omega)⟩
  obtain ⟨u,l,d⟩ := o (j+1)
  cases u with
  | zero => omega
  | succ u => exact ⟨u,by omega,d⟩

theorem select_response [Nonempty D] {Z : Type} (B : Board X A D) (x : Z → X)
    (y : Z) (init : x y = B.start) (E : Z → A → Z → Prop)
    (safe : SafeGraph P S E)
    (act : ∀ z a, B.legal (x z) a → ∃ d t, E z a t ∧ x t = B.next (x z) a d) :
    ∃ f, Refutes B (FairPairs P S) f := by
  obtain ⟨g,ok,h⟩ := rabin_positional safe x
  have rep : ∀ u, ∃ z, ∀ t, x t = u → z = g t := by
    intro u
    by_cases e : ∃ t, x t = u
    · obtain ⟨t,rfl⟩ := e
      exact ⟨_,fun _ v => ok.2 _ _ v.symm⟩
    exact ⟨y,fun t v => False.elim (e ⟨t,v⟩)⟩
  choose pick same using rep
  have step : ∀ z a, ∃ d t, B.legal (x z) a → E z a t ∧ x t = B.next (x z) a d := by
    intro z a
    by_cases l : B.legal (x z) a
    · obtain ⟨d,t,w⟩ := act z a l
      exact ⟨d,t,fun _ => w⟩
    exact ⟨Classical.arbitrary D,z,fun e => False.elim (l e)⟩
  choose d t link using step
  refine ⟨fun u a => d (pick u) a,?_⟩
  intro u a root edges
  let z := fun i => Nat.rec (motive := fun _ => Z) y (fun j w => t (g w) (a j)) i
  have eq : ∀ i, x (z i) = u i := by
    intro i
    induction i with
    | zero => exact init.trans root.symm
    | succ i ih =>
      have r : x (g (z i)) = u i := (ok.1 _).trans ih
      have v := link (g (z i)) (a i) (by rw [r]; exact (edges i).1)
      simp only [(edges i).2,same _ _ ih]
      exact v.2.trans (by rw [r])
  exact h z a (fun i => (link _ _ (by rw [ok.1,eq]; exact (edges i).1)).1)

theorem force_response [Nonempty D] (B : Board X A D) (F : Scanner A Y r)
    (valid : ReadsFrom F (FairPairs P S) F.init)
    (win : CanForce (boardContest B F) false (B.start,F.init)) :
    ∃ f, Refutes B (FairPairs P S) f := by
  obtain ⟨G,y,init⟩ := win
  let Z := {z : G.Z // ReadsFrom F (FairPairs P S) (G.atPos z).2}
  let x := fun z : Z => (G.atPos z.val).1
  let o := fun (z : Z) (a : A) => (a,F.color (G.atPos z.val).2)
  let E := fun (z : Z) a (w : Z) =>
    ∃ d, G.edge z.val (o z a) d w.val ∧ (G.atPos w.val).2 = F.step (G.atPos z.val).2 a
  apply select_response B x (⟨y,by rw [init]; exact valid⟩ : Z) (congrArg Prod.fst init) E
  · intro z a path
    choose d e s using path
    apply (z 0).property a (fun i => (G.atPos (z i).val).2) rfl s
    by_contra lose
    have p := (flip (k := r) (fun i => (F.color (G.atPos (z i).val).2).isLt.le)).mpr lose
    exact Bool.noConfusion ((G.forever (fun i => (z i).val) (fun i => o (z i) (a i)) d e).mp p)
  · intro z a l
    obtain ⟨d,u⟩ := G.act z.val (o z a) ⟨l,rfl⟩
    obtain ⟨w,e,p⟩ := (u.resolve_left (by simp [boardContest])).2
    have j : (G.atPos w).2 = F.step (G.atPos z.val).2 a := congrArg Prod.snd p
    exact ⟨d,⟨w,by rw [j]; exact reads_next z.property a⟩,⟨d,e,j⟩,congrArg Prod.fst p⟩

def restrictPairs (P : Pairs A ℕ) (S : Finset ℕ) : Pairs A (↥S) :=
  ⟨fun i => P.green i.val,fun i => P.red i.val⟩

theorem rabin_response [Nonempty D] (B : Board X A D)
    (no : ¬ Branching B (fun a => ¬ FairPairs P S a)) :
    ∃ f, Refutes B (FairPairs P S) f := by
  let F := determinize (pairChoices (restrictPairs P S))
  have read : ∀ w, Scans F w ↔ FairPairs P S w := by
    intro w
    rw [determinize_iff,pairs_iff]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,m,h⟩ => ⟨⟨i,m⟩,h⟩⟩
  rcases contest_determined (board_ceiling B F) (B.start,F.init) with h|h
  · obtain ⟨x,a,s,t,w⟩ := unfold_board B F h
    exact False.elim (no ⟨x,a,s,t,fun u br e => w u br ((read _).mpr e)⟩)
  exact force_response B F (fun w v s t h => (read _).mp ⟨v,s,t,h⟩) h

end Pipeline
end Parity
