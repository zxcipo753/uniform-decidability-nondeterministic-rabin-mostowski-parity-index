module
public import Parity.Counters
public import Parity.Paths

@[expose] public section
namespace Parity
namespace Pipeline

-- A tick inside a reset body can set an inner counter to one. Use a
-- second register kept at zero, and swap roles on precisely that command.
def nextSide (b : Bool) : Op → Bool
  | .one => !b
  | _ => b

def instruction (b t : Bool) (op : Op) : Fin 3 :=
  Op.casesOn op
    fin3_zero
    (if t = b then fin3_one else fin3_zero)
    fin3_two
    (if t = b then fin3_two else fin3_one)

theorem register_step (b t : Bool) (op : Op) (v : ℕ) :
    updateCounter (instruction b t op) (if t = b then v else 0) =
    if t = nextSide b op then effect op v else 0 := by
  cases b <;> cases t <;> cases op <;> rfl

variable {A C : Type}

def encode (b : C → Bool) (v : C → ℕ) : C × Bool → ℕ :=
  fun x => if x.2 = b x.1 then v x.1 else 0

theorem within_iff {n : ℕ} {b : C → Bool} {v : C → ℕ} :
    Within n (encode b v) ↔ Within n v := by
  constructor
  · intro h i
    simpa [encode] using h (i,b i)
  · intro h x
    unfold encode; split
    · exact h _
    · omega

abbrev MainState (T : Term A) := States T × (CellsOf T → Bool)
def boot (T : Term A) : MainState T := (beginAt T,fun _ => false)

def runStep (T : Term A) (s : MainState T) (m : Offer T) : MainState T :=
  (control T s.1 m,fun i => nextSide (s.2 i) (actions T m i))

def emitOps (T : Term A) (s : MainState T) (m : Offer T) (x : CellsOf T × Bool) :=
  instruction (s.2 x.1) x.2 (actions T m x.1)

theorem registers (T : Term A) (s : MainState T) (m : Offer T) (v : CellsOf T → ℕ) :
    (fun x => updateCounter (emitOps T s m x) (encode s.2 v x)) =
      encode (runStep T s m).2 (changeBy (actions T m) v) := by
  funext x
  exact register_step ..

def Unfolding (T : Term A) (n : ℕ) (a : ℕ → A) (m : ℕ → Offer T) :=
  ∃ v : ℕ → Memory T, v 0 = fresh T ∧
    ∀ i, enabled n (a i) T (v i) (m i) ∧ v (i+1) = advance T (v i) (m i)

def Executes (T : Term A) (n : ℕ) (a : ℕ → A) (m : ℕ → Offer T) :=
  ∃ (s : ℕ → MainState T) (z : ℕ → CellsOf T × Bool → ℕ), s 0 = boot T ∧ z 0 = 0 ∧
    ∀ i, Within n (z i) ∧ permits (a i) T (s i).1 (m i) ∧
      s (i+1) = runStep T (s i) (m i) ∧
      z (i+1) = fun x => updateCounter (emitOps T (s i) (m i) x) (z i x)

theorem counters_exact (T : Term A) (n : ℕ) (a : ℕ → A) (m : ℕ → Offer T) :
    Executes T n a m ↔ Unfolding T n a m := by
  let v := fun j => Nat.rec (motive := fun _ => CellsOf T → ℕ) 0
    (fun i w => changeBy (actions T (m i)) w) j
  have ve : ∀ i, v (i+1) = changeBy (actions T (m i)) (v i) := fun _ => rfl
  have zero : ∀ b : CellsOf T → Bool, encode b 0 = 0 := by
    intro b; funext x; simp [encode]
  constructor
  · rintro ⟨s,z,ini,st,path⟩
    have eq : ∀ i, z i = encode (s i).2 (v i) := by
      intro i
      induction i with
      | zero => exact st.trans (zero _).symm
      | succ i ih => rw [(path i).2.2.2,ih,registers,(path i).2.2.1,ve]
    have bd : ∀ i, Within n (v i) :=
      fun i => within_iff.mp (show Within n (encode (s i).2 (v i)) by rw [← eq]; exact (path i).1)
    refine ⟨fun i => restore T (s i).1 (v i),by dsimp only; rw [ini]; exact blank _,fun i => ?_⟩
    exact ⟨(restore_iff _ _ _ _ _ _ (bd i)).mpr ⟨(path i).2.1,bd (i+1)⟩,
      by dsimp only; rw [restore_next,(path i).2.2.1]; rfl⟩
  · rintro ⟨q,ini,path⟩
    let s := fun j => Nat.rec (motive := fun _ => MainState T) (boot T)
      (fun i w => runStep T w (m i)) j
    have eq : ∀ i, q i = restore T (s i).1 (v i) := by
      intro i
      induction i with
      | zero => exact ini.trans (blank _).symm
      | succ i ih => rw [(path i).2,ih,restore_next]; rfl
    have leg : ∀ i, Within n (v i) →
        permits (a i) T (s i).1 (m i) ∧ Within n (v (i+1)) := by
      intro i b
      exact (restore_iff _ _ _ _ _ _ b).mp (by rw [← eq]; exact (path i).1)
    have bd : ∀ i, Within n (v i) := by
      intro i
      induction i with
      | zero => exact fun _ => Nat.zero_le _
      | succ i ih => exact (leg i ih).2
    exact ⟨s,fun i => encode (s i).2 (v i),rfl,zero _,fun i =>
      ⟨within_iff.mpr (bd i),(leg i (bd i)).1,rfl,(registers T (s i) (m i) (v i)).symm⟩⟩

end Pipeline
end Parity
