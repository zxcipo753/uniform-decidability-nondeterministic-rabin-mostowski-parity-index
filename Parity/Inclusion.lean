module
public import Parity.Index

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S R Q : Type} {h r : ℕ}

def jointReader (B : Program D S R h) (G : Program D S Q r) :=
  determinize (pairChoices (restrictPairs (eitherReject B.aut G.aut) (tests (max h r))))

theorem reader_fair (B : Program D S R h) (G : Program D S Q r) (w : ℕ → Joint D S R Q) :
    Scans (jointReader B G) w ↔ FairPairs (eitherReject B.aut G.aut) (tests (max h r)) w := by
  unfold jointReader
  rw [determinize_iff,pairs_iff]
  exact ⟨fun ⟨i,p⟩ => ⟨i.val,i.property,p⟩,fun ⟨i,m,p⟩ => ⟨⟨i,m⟩,p⟩⟩

variable [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
  [Fintype S] (B : Program D S R h) (G : Program D S Q r)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def common :=
  let H := jointReader B G
  let L := together B.aut G.aut
  computeParity (fun x a => decide (a.1.1 = x.1 ∧ a.2 = H.color x.2) &&
      B.test x.1.1 a.1.2.1 a.1.2.2.1 && G.test x.1.2 a.1.2.1 a.1.2.2.2)
    (2*Depth (Option (↥(tests (max h r)))) Empty 4+2)
    (boardContest L H) (L.start,H.init)

theorem common_iff : common B G = true ↔ ∃ t, Lang B.aut t ∧ Lang G.aut t := by
  let H := jointReader B G
  let L := together B.aut G.aut
  have j : (∃ t, Lang B.aut t ∧ Lang G.aut t) ↔ Branching L (fun a => ¬ Scans H a) := by
    rw [← joint_iff (h := max h r) (fun q => (B.bound q).le.trans (le_max_left ..))
      (fun q => (G.bound q).le.trans (le_max_right ..))]
    simp only [H,L,reader_fair]
  rw [j]
  have w : FiniteForce (boardContest L H) true (L.start,H.init) ↔
      Branching L (fun a => ¬ Scans H a) :=
    ⟨fun u => unfold_board L H (forget_policy u),fun t =>
      (finite_contest_determined (board_ceiling L H) _).resolve_right
        (fun p => exclusive (build_board L H t) (forget_policy p))⟩
  rw [← w]
  unfold common
  apply compute_iff (board_ceiling L H)
  intro x a
  simp only [Bool.and_eq_true,decide_eq_true_eq,B.correct,G.correct,boardContest,together,H,L]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,c,d⟩,b⟩,fun ⟨⟨a,c,d⟩,b⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

def included := !(common B (dual G))

theorem inclusion_iff [Nonempty D] :
    included B G = true ↔ ∀ t, Lang B.aut t → Lang G.aut t := by
  rw [included,Bool.not_eq_true',← Bool.not_eq_true,common_iff]
  simp only [dual_iff,not_exists,not_and,not_not]

def languageEqual := included B G && included G B

theorem equal_iff [Nonempty D] :
    languageEqual B G = true ↔ Lang B.aut = Lang G.aut := by
  rw [languageEqual,Bool.and_eq_true,inclusion_iff,inclusion_iff]
  exact ⟨fun h => funext fun t => propext ⟨h.1 t,h.2 t⟩,
    fun h => ⟨fun t => h ▸ id,fun t => h ▸ id⟩⟩

end Pipeline
end Parity
