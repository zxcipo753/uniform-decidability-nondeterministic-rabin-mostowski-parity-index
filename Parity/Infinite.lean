module
public import Parity.Slices

@[expose] public section
namespace Parity

variable {Q C : Type} {r n : ℕ} {p q : Q} {w : ℕ → (Letter Q C r)}
  {W : ℕ → List (Letter Q C r)} {c : ℕ → ℕ} {u : ℕ → Label C r}

def AcceptsAt (w : ℕ → (Letter Q C r)) (p : Q) (n : ℕ) :=
  ∃ (z : ℕ → Snapshot Q C) (l : ℕ → Label C r), z 0 = (p,0) ∧
    (∀ i, WordStep n (w i) (z i) (l i) (z (i+1))) ∧
    Wins (fun i => (l i).1.val - 1)

def EvenCode (l : Label C r) := 0 < l.1.val ∧ (l.1.val-1)%2 = 0

theorem stream_accepts (zero : c 0 = 0) (inc : ∀ j, c (j+1) < c (j+2))
    (lens : ∀ j, c (j+1) = c j + (W j).length)
    (actual : ∀ j, OccursAt w (c j) (W j))
    (s : ℕ → Snapshot Q C) (start : s 0 = (p,0))
    (steps : ∀ j, Travel n (W j) (s j).1 (s j).2 (s (j+1)).1 (s (j+1)).2 (u j))
    (even : ∀ j, EvenCode (u (j+1))) : AcceptsAt w p n := by
  choose z l init stop localStep hit using fun j => travel_stream (steps j) (actual j)
  obtain ⟨mon,large,f,sel⟩ := windows zero inc
  have boundary : ∀ j, z j (c (j+1) - c j) = z (j+1) 0 := by
    intro j
    rw [lens,Nat.add_sub_cancel_left,stop,init]
  have atZero : stitch c f z 0 = (p,0) := by
    rw [stitch_closed mon inc sel z boundary 0 0 zero.le (Nat.zero_le _),Nat.zero_sub,init]
    exact start
  have local' : ∀ i, WordStep n (w i) (stitch c f z i) (stitch c f l i)
      (stitch c f z (i+1)) ∧ (stitch c f l i).1 ≤ (u (f i)).1 := by
    intro i
    obtain ⟨lo,hi⟩ := sel i
    have eq := lens (f i)
    have h := localStep (f i) (i-c (f i)) (by omega)
    rw [Nat.add_sub_of_le lo,show i-c (f i)+1 = i+1-c (f i) by omega] at h
    rw [stitch_closed mon inc sel z boundary (i+1) (f i) (by omega) hi]
    exact h
  refine ⟨_,_,atZero,fun i => (local' i).1,?_⟩
  obtain ⟨k,⟨a,top⟩,many⟩ := bounded_peak (n := r) (fun j => (u j).1.val)
    (fun j => Nat.le_of_lt_succ (u j).1.isLt)
  obtain ⟨j,hj,v⟩ := many 1
  have code : 0 < k ∧ (k-1)%2 = 0 := by
    rw [← v]
    cases j with
    | zero => omega
    | succ j => exact even j
  refine ⟨k-1,code.2,⟨c a,fun i hi => ?_⟩,fun i => ?_⟩
  · have le : a ≤ f i := by
      by_contra! fail
      exact (sel i).2.not_ge ((mon fail).trans hi)
    exact Nat.sub_le_sub_right ((Fin.le_iff_val_le_val.mp (local' i).2).trans (top _ le)) 1
  · obtain ⟨b,hb,e⟩ := many (i+1)
    have low := (large i).trans (mon hb)
    change (u b).1.val = k at e
    rcases hit b with bot|⟨j,hj,t⟩
    · omega
    have size := lens b
    have zone : Window c (c b+j) b := ⟨by omega,by omega⟩
    refine ⟨c b+j,by omega,?_⟩
    change (stitch c f l (c b+j)).1.val - 1 = k - 1
    rw [stitch_at mon sel l _ _ zone,Nat.add_sub_cancel_left,t,e]

-- Block zero includes the transient prefix. Its length may be zero.
theorem concatenate_loops (zero : c 0 = 0) (inc : ∀ j, c (j+1) < c (j+2))
    (lens : ∀ j, c (j+1) = c j + (W j).length)
    (actual : ∀ j, OccursAt w (c j) (W j))
    (B : ℕ → (Letter Q C r)) (real : ∀ j, Realizes n (W j) (B j))
    (first : (B 0).edge p q (u 0))
    (loop : ∀ j, (B (j+1)).edge q q (u (j+1)) ∧ good (u (j+1)) ∧ EvenCode (u (j+1))) :
    AcceptsAt w p (2*n) := by
  let Box := {x : C → ℕ // ∀ i, x i ≤ n}
  obtain ⟨x,path⟩ := real 0 _ _ _ first
  have play : ∀ j (a : Box), ∃ b : Box,
      Travel (2*n) (W (j+1)) q a.val q b.val (u (j+1)) := by
    intro j a
    obtain ⟨y,t,h⟩ := good_block (loop j).1 (loop j).2.1 (real (j+1)) a.property
    exact ⟨⟨y,h⟩,t⟩
  choose next leg using play
  let y := fun i => Nat.rec (motive := fun _ => Box) ⟨x,travel_end path⟩ next i
  let s := prepend (p,0) (fun i => (q,(y i).val))
  apply stream_accepts (u := u) zero inc lens actual s rfl _ (fun j => (loop j).2.2)
  rintro (_|j)
  · exact raise_bound path (by omega)
  · exact leg j (y j)

end Parity
