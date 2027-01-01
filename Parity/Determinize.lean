module
public import Parity.NoCounters

@[expose] public section
namespace Parity
namespace Pipeline

structure Scanner (A S : Type) (r : ℕ) where
  init : S
  step : S → A → S
  color : S → Fin r

structure Choices (A Q : Type) (r : ℕ) where
  init : Q
  step : Q → A → Q → Fin r → Bool

variable {Q A S : Type} {r : ℕ}

def Scans (F : Scanner A S r) (w : ℕ → A) :=
  ∃ u : ℕ → S, u 0 = F.init ∧ (∀ i, u (i+1) = F.step (u i) (w i)) ∧
    Wins (fun i => (F.color (u i)).val)

def Admits (F : Choices A Q r) (w : ℕ → A) :=
  ∃ (u : ℕ → Q) (c : ℕ → Fin r), u 0 = F.init ∧
    (∀ i, F.step (u i) (w i) (u (i+1)) (c i) = true) ∧ Wins (fun i => (c i).val)

theorem scans_iff (F : Scanner A S r) (w : ℕ → A) (u : ℕ → S) (init : u 0 = F.init)
    (step : ∀ i, u (i+1) = F.step (u i) (w i)) :
    Scans F w ↔ Wins (fun i => (F.color (u i)).val) := by
  refine ⟨?_,fun h => ⟨u,init,step,h⟩⟩
  rintro ⟨v,h,e,z⟩
  have eq : v = u := by
    funext i
    induction i with
    | zero => exact h.trans init.symm
    | succ i ih => rw [e,step,ih]
  exact eq ▸ z

def relation (F : Choices A Q r) (a : A) : B Q Empty r :=
  ⟨fun p q l => decide (∃ k, F.step p a q k = true ∧ l.1.val = k.val + 1)⟩

theorem relation_iff (F : Choices A Q r) (w : ℕ → A) :
    AcceptsAt (unpack ∘ (relation F ∘ w)) F.init 0 ↔ Admits F w := by
  constructor
  · rintro ⟨z,l,init,leg,win⟩
    have choices : ∀ i, ∃ k, F.step (z i).1 (w i) (z (i+1)).1 k = true ∧
        (l i).1.val = k.val+1 := fun i => of_decide_eq_true (leg i).2.1
    choose c e eq using choices
    exact ⟨fun i => (z i).1,c,congrArg Prod.fst init,e,by simpa only [eq,Nat.add_sub_cancel] using win⟩
  · rintro ⟨z,c,init,leg,win⟩
    let u : ℕ → Label Empty r := fun i => (⟨(c i).val+1,Nat.succ_lt_succ (c i).isLt⟩,0)
    refine ⟨fun i => (z i,0),u,Prod.ext init rfl,fun i =>
      ⟨(fun e => nomatch e),decide_eq_true ⟨c i,leg i,rfl⟩,funext (fun e => nomatch e)⟩,win⟩

variable [Fintype Q] [DecidableEq Q]
local notation "N" => Depth Q Empty r

abbrev Atlas (Q : Type) (r : ℕ) [Fintype Q] [DecidableEq Q] :=
  Tower (Bank (B Q Empty r)) (Depth Q Empty r) × Fin (2*Depth Q Empty r+1)

def determinize (F : Choices A Q r) : Scanner A (Atlas Q r) (2*N+1) where
  init := (fill (bank []) N,clip _ 0)
  step u a :=
    let out := cascade F.init 0 u.1 (relation F a) (fill none N)
    (out.1,clip (2*N) out.2)
  color u := u.2

theorem atlas_finite : Nonempty (Fintype (Atlas Q r)) := ⟨inferInstance⟩

theorem determinize_iff (F : Choices A Q r) (w : ℕ → A) :
    Scans (determinize F) w ↔ Admits F w := by
  let T := determinize F
  let u := fun i => Nat.rec (motive := fun _ => Atlas Q r) T.init
    (fun j v => T.step v (w j)) i
  let b := fun i => (u i).1
  let o := fun i => (u i).2
  obtain ⟨s,ex⟩ := lift_execution F.init (relation F ∘ w) (fun _ => fill none N) b o
    rfl (fun _ => ⟨rfl,rfl⟩)
  have pos : ∀ i x y l, (relation F (w i)).cell x y l = true → 0 < l.1.val := by
    intro i x y l e
    obtain ⟨k,_,eq⟩ := of_decide_eq_true e
    omega
  rw [scans_iff T w u rfl (fun _ => rfl),← relation_iff,← zero_iff ex pos]
  apply wins_tail 1
  rintro (_|i) h
  · omega
  · rfl

end Pipeline
end Parity
