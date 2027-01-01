module
public import Parity.Outcome
public import Parity.Determined

@[expose] public section
namespace Parity
open scoped Classical

variable {D S Q : Type} {A : TreeAut D S Q} {T : Term (Action D Q)} {n N w h b d : ℕ}
  {t : List D → S}

abbrev Config (D Q : Type) (T : Term (Action D Q)) := Place D Q × Memory T

def contest (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (t : List D → S) :
    Contest (Config D Q T) (Action D Q × Offer T) D where
  legal x a := (treeGame A t).offer x.1 a.1 ∧ enabled n a.1 T x.2 a.2
  next x a j := ((j :: x.1.1,a.1.2 j),advance T x.2 a.2)
  color a := output T a.2
  result _ _ _ := none

theorem term_limit {B : Type} (T : Term B) : ∃ k, ∀ m, output T m < k := by
  induction T with
  | leaf _ e => exact ⟨e+1,fun _ => Nat.lt_succ_self _⟩
  | sum T U l r =>
    obtain ⟨k,u⟩ := l
    obtain ⟨j,v⟩ := r
    refine ⟨max k j,fun m => ?_⟩
    change Sum (Offer T) (Offer U) at m
    cases m with
    | inl a => exact (u a).trans_le (le_max_left ..)
    | inr a => exact (v a).trans_le (le_max_right ..)
  | count _ ih =>
    obtain ⟨k,u⟩ := ih
    exact ⟨k,fun m => u m.2⟩
  | restart _ e T ih =>
    obtain ⟨k,u⟩ := ih
    refine ⟨max (e+1) k,fun m => ?_⟩
    change Option (Offer T) at m
    cases m with
    | none => exact (Nat.lt_succ_self e).trans_le (le_max_left ..)
    | some i => exact (u i).trans_le (le_max_right ..)

theorem unfold_runner
    (win : CanForce (contest A T n t) true (([],A.start),fresh T)) : TreePlay A T n t := by
  obtain ⟨B,i,init⟩ := win
  have act : ∀ z, ∃ a, (contest A T n t).legal (B.atPos z) a ∧
      ∀ j, ∃ y, B.edge z a j y ∧ B.atPos y = (contest A T n t).next (B.atPos z) a j := by
    intro z
    obtain ⟨a,l,h⟩ := B.act z
    refine ⟨a,l,fun j => ?_⟩
    exact ((h j).resolve_left (fun h => by cases h)).2
  choose a leg move using act
  choose next edge pos using move
  let z : List D → B.Z := fun v => List.rec (motive := fun _ => B.Z)
    i (fun j _ m => next m j) v
  let X := fun v => B.atPos (z v)
  let m := fun v => (a (z v)).2
  let r := fun v => (X v).1.2
  have child : ∀ v j, X (j::v) = ((j::(X v).1.1,(a (z v)).1.2 j),
      advance T (X v).2 (m v)) := fun v j => pos (z v) j
  have root : X [] = (([],A.start),fresh T) := init
  have node : ∀ v, (X v).1.1 = v := by
    intro v
    induction v with
    | nil => rw [root]
    | cons j v ih => rw [child]; exact congrArg (List.cons j) ih
  have name : ∀ v, offered r v = (a (z v)).1 := by
    intro v
    refine Prod.ext (leg (z v)).1.1.symm (funext fun j => ?_)
    change (X (j::v)).1.2 = _
    rw [child]
  refine ⟨r,fun v => (X v).2,m,⟨?_,?_⟩,?_,?_,?_⟩
  · unfold r
    rw [root]
  · intro v
    change A.edge (r v) (t v) (offered r v).2
    rw [name]
    have e : A.edge (r v) (t (X v).1.1) (a (z v)).1.2 := (leg (z v)).1.2
    rw [node] at e
    exact e
  · exact congrArg Prod.snd root
  · intro v
    rw [name]
    exact ⟨(leg (z v)).2,fun j => congrArg Prod.snd (child v j)⟩
  · intro u br
    choose j hj using br.2
    apply (B.forever (z ∘ u) (a ∘ z ∘ u) j ?_).mpr rfl
    intro k
    simp only [Function.comp_apply,hj]
    exact edge _ _

theorem extract_defender [Nonempty D]
    (win : CanForce (contest A T n t) false (([],A.start),fresh T)) :
    HistoryWin (treeGame A t) T n ([],A.start) := by
  obtain ⟨B,i,init⟩ := win
  have act : ∀ z a, ∃ j y, (contest A T n t).legal (B.atPos z) a →
      B.edge z a j y ∧ B.atPos y = (contest A T n t).next (B.atPos z) a j := by
    intro z a
    by_cases l : (contest A T n t).legal (B.atPos z) a
    · obtain ⟨j,u⟩ := B.act z a l
      obtain ⟨y,e,h⟩ := (u.resolve_left (fun h => by cases h)).2
      exact ⟨j,y,fun _ => ⟨e,h⟩⟩
    exact ⟨Classical.arbitrary D,z,fun e => False.elim (l e)⟩
  choose j next ok using act
  let G : Table (Place D Q) D B.Z T :=
    ⟨fun _ => i,fun _ z a m => (j z (a,m),next z (a,m))⟩
  let V := fun x z q => B.atPos z = (x,q)
  have reply : ∀ x z q a m, V x z q → (treeGame A t).offer x a → enabled n a T q m →
      B.edge z (a,m) (j z (a,m)) (next z (a,m)) ∧
      ∀ y, (treeGame A t).dest x a (G.act x z a m).1 = some y →
        V y (G.act x z a m).2 (advance T q m) := by
    intro x z q a m v o l
    obtain ⟨e,p⟩ := ok z (a,m) (by unfold V at v; rw [v]; exact ⟨o,l⟩)
    refine ⟨e,fun y d => ?_⟩
    unfold V at v
    rw [v] at p
    cases d
    exact p
  apply table_history
  refine ⟨_,G,V,?_,?_,?_⟩
  · rintro _ rfl
    exact init
  · intro x z q a m v o l
    exact ⟨trivial,fun y e => ⟨trivial,(reply _ _ _ _ _ v o l).2 y e⟩⟩
  · intro x z q a m start path win
    have inv : ∀ k, V (x k) (z k) (q k) := by
      intro k
      induction k with
      | zero => exact start
      | succ k ih =>
        obtain ⟨o,l,d,r,c⟩ := path k
        rw [r,c]
        exact (reply _ _ _ _ _ ih o l).2 _ d
    have play : ∀ k, B.edge (z k) (a k,m k) (j (z k) (a k,m k)) (z (k+1)) := by
      intro k
      rw [(path k).2.2.2.1]
      exact (reply _ _ _ _ _ (inv k) (path k).1 (path k).2.1).1
    exact Bool.noConfusion ((B.forever z (fun k => (a k,m k))
      (fun k => j (z k) (a k,m k)) play).mp win)

theorem acceptance_determined [Nonempty D] (A : TreeAut D S Q) (T : Term (Action D Q))
    (n : ℕ) (t : List D → S) :
    TreePlay A T n t ∨ HistoryWin (treeGame A t) T n ([],A.start) := by
  obtain ⟨k,bd⟩ := term_limit T
  have bound : GameCeiling (contest A T n t) k := fun _ a _ _ => bd a.2
  exact (contest_determined bound (([],A.start),fresh T)).imp unfold_runner extract_defender

theorem branch_inclusion [Fintype Q] [Nonempty D] (width : Fintype.card Q ≤ w)
    (bd : b ≤ d) {k : widthSlots w (gameTerm A h b d)}
    (test : BranchTest A (gameTerm A h b d) n k) (room : capBound w n (gameTerm A h b d) ≤ N) :
    ∀ t, Lang A t → Lang (approx A h bd N) t := by
  intro t ok
  exact (tree_game_iff ..).mpr ((acceptance_determined ..).resolve_right
    (width_refutation width (monitor_parsed _ _ _ _).1 test room ok))

theorem inspector_inclusion [Fintype Q] [Nonempty D] (width : Fintype.card Q ≤ w)
    (bd : b ≤ d) {k : widthSlots w (gameTerm A h b d)}
    (online : OnlineTest A (gameTerm A h b d) n k) :
    ∀ t, Lang A t → Lang (approx A h bd (capBound w n (gameTerm A h b d))) t :=
  branch_inclusion width bd (online_branch online) le_rfl

theorem feasible_branch_iff [Fintype Q] [Nonempty D] (width : Fintype.card Q ≤ w)
    (fixed : Guidable A) (top : ∀ q, A.color q ≤ h) (bd : b ≤ d)
    (k : widthSlots w (gameTerm A h b d)) :
    Feasible (Lang A) b d ↔ ∃ n, BranchTest A (gameTerm A h b d) n k := by
  rw [approx_feasible fixed top bd]
  constructor
  · rintro ⟨n,g⟩
    exact ⟨n,inclusion_branch bd k g⟩
  · rintro ⟨n,g⟩
    exact ⟨_,branch_inclusion width bd g le_rfl⟩

end Parity
