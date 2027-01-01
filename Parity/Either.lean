module
public import Parity.Online

@[expose] public section
namespace Parity
namespace Pipeline

variable {U C : Type} {r n : ℕ}

abbrev Alt (U : Type) := Option (Option U)

def choice (q : U) (b : B U C r) (e : Fin r) : B (Alt U) C r :=
  ⟨fun s t l => match t with
    | none => false
    | some none => match s with
      | some (some _) => false
      | _ => decide (l.1.val = e.val + 1)
    | some (some v) => match s with
      | none => b.cell q v l
      | some none => false
      | some (some u) => b.cell u v l⟩

theorem choice_pos (q : U) (b : B U C r) (e : Fin r)
    (pos : ∀ x y l, b.cell x y l = true → 0 < l.1.val) :
    ∀ x y l, (choice q b e).cell x y l = true → 0 < l.1.val := by
  rintro (_|(_|x)) (_|(_|y)) l h <;> simp [choice] at h <;> first | exact pos _ _ _ h | exact h ▸ Nat.zero_lt_succ _

theorem either_iff (q : U) (w : ℕ → B U C r) (e : ℕ → Fin r) :
    AcceptsAt (fun i => unpack (choice q (w i) (e i))) none n ↔
      Wins (fun i => (e i).val) ∨ AcceptsAt (unpack ∘ w) q n := by
  constructor
  · rintro ⟨z,l,start,steps,win⟩
    have act : ∀ i, (choice q (w i) (e i)).cell (z i).1 (z (i+1)).1 (l i) = true :=
      fun i => (steps i).2.1
    have first := act 0
    rw [start] at first
    cases h : (z 1).1 with
    | none => simp [h,choice] at first
    | some y =>
      cases y with
      | none =>
        left
        have all : ∀ i, (z (i+1)).1 = some none ∧ (l i).1.val = (e i).val+1 := by
          intro i
          induction i with
          | zero => exact ⟨h,by simpa [h,choice] using first⟩
          | succ i ih =>
            have t := act (i+1)
            rw [ih.1] at t
            rcases v : (z (i+1+1)).1 with _|(_|x) <;> simp [v,choice] at t
            exact ⟨rfl,t⟩
        simpa only [fun i => (all i).2,Nat.add_sub_cancel] using win
      | some y =>
        right
        have all : ∀ i, ∃ u, (z (i+1)).1 = some (some u) := by
          intro i
          induction i with
          | zero => exact ⟨_,h⟩
          | succ i ih =>
            obtain ⟨u,p⟩ := ih
            have t := act (i+1)
            rw [p] at t
            rcases v : (z (i+1+1)).1 with _|(_|x) <;> simp [v,choice] at t
            exact ⟨x,rfl⟩
        choose u eq using all
        refine ⟨fun i => (prepend q u i,(z i).2),l,Prod.ext rfl (congrArg (fun x : Snapshot (Alt U) C => x.2) start),
          fun i => ⟨(steps i).1,?_,(steps i).2.2⟩,win⟩
        have t := act i
        rw [eq] at t
        cases i with
        | zero => rw [start] at t; exact t
        | succ i => rw [eq i] at t; exact t
  · rintro (win|⟨z,l,st,steps,win⟩)
    · let a : ℕ → Label C r := fun i => (⟨(e i).val+1,Nat.succ_lt_succ (e i).isLt⟩,0)
      refine ⟨fun i => (prepend none (fun _ => some none) i,0),a,rfl,fun i =>
        ⟨by simp,?_,?_⟩,win⟩
      · cases i <;> exact decide_eq_true rfl
      · funext x; simp [updateAll,updateCounter,a]
    · let u := fun j => some (some (z (j+1)).1)
      refine ⟨fun i => (prepend none u i,(z i).2),l,Prod.ext rfl (congrArg (fun x : Snapshot U C => x.2) st),
        fun i => ⟨(steps i).1,?_,(steps i).2.2⟩,win⟩
      cases i with
      | zero =>
        have t := (steps 0).2.1
        rw [st] at t
        exact t
      | succ j => exact (steps (j+1)).2.1

end Pipeline
end Parity
