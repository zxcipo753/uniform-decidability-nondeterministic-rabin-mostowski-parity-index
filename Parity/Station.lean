module
public import Parity.Certificate

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

def Result (p : Q) (x y : M) := ∃ q l u,
    (unpack x).edge p q l ∧ (unpack y).edge q q u ∧ good u ∧ EvenCode u

def Record (H : Check Q C r) (p : Q) (w : ℕ → Letter Q C r) (h : ℕ) :=
  ∃ (f : ℕ → ℕ) (x y : M), StrictMono f ∧
    (∀ i, H (chunk w 0 (f i)) (unpack x)) ∧
    (∀ i j, i < j → H (chunk w (f i) (f j - f i)) (unpack y)) ∧
    (h%2 = 0 ↔ Result p x y)

theorem choose_times {A : Type} {P : ℕ → A → Prop} (b : ℕ)
    (many : Often (fun i => ∃ a, P i a)) :
    ∃ (f : ℕ → ℕ) (g : ℕ → A), StrictMono f ∧ ∀ i, b ≤ f i ∧ P (f i) (g i) := by
  choose t ge a prop using many
  let h := fun n => Nat.rec (motive := fun _ => ℕ) b (fun _ j => t j + 1) n
  have above : ∀ i, b ≤ h i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans ((ge _).trans (Nat.le_succ _))
  exact ⟨t ∘ h,a ∘ h,strictMono_nat_of_lt_succ (fun i => ge (h (i+1))),
    fun i => ⟨(above i).trans (ge _),prop _⟩⟩

theorem recurrent_key {A : Type} [Fintype A] (g : ℕ → A) (b : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, b ≤ f i ∧ g (f i) = g (f 0) := by
  obtain ⟨a,many⟩ := finite_often g
  obtain ⟨f,_,inc,ok⟩ := choose_times (P := fun i (_ : Unit) => g i = a) b (by simpa)
  exact ⟨_,inc,fun i => ⟨(ok i).1,(ok i).2.trans (ok 0).2.symm⟩⟩

variable {m k j h b : ℕ} {H : Check Q C r} {p : Q} {w : ℕ → Letter Q C r}
  {c : ℕ → ℕ} {s : ℕ → Tower (Batch Q C r) (m+1)}

theorem quiet_tick (T : Timeline H k p j w c s) (i : ℕ) (low : c i ≤ 2*j+2) :
    (s (i+1)).2 = (s i).2 ∧ ((s (i+1)).1 = (s i).1 ∧ c i ≤ 2*j ∨
      ∃ a, (s (i+1)).1 = (s i).1 ++ [a] ∧
        c i = pulse p j (summarize (compact (s i))) (value (s i).1) a.2 ∧
        (contents (s (i+1))).length = i+1) := by
  rcases T.rounds i with ⟨lo,e⟩|⟨e,a,sz,mv⟩
  · exact ⟨by rw [e],Or.inl ⟨by rw [e],lo⟩⟩
  have cl := T.clean i
  generalize s i = v at mv cl ⊢
  generalize s (i+1) = u at e mv ⊢
  generalize c i = d at mv low ⊢
  cases mv with
  | keep => exact ⟨rfl,Or.inr ⟨a,rfl,rfl,by rw [e,chunk_size]⟩⟩
  | pass out next =>
    have drop := descends (adding cl.1.1 sz) (by simp) out
    have := (move_data next cl.2 (Nat.le_of_lt_succ drop)).2.2.1
    omega

theorem growing (T : Timeline H k p j w c s) (low : ∀ i ≥ b, c i ≤ 2*j+2)
    {i t : ℕ} (start : b ≤ i) (le : i ≤ t) :
    (s t).2 = (s i).2 ∧ ∃ u, (s t).1 = (s i).1 ++ u := by
  induction t,le using Nat.le_induction with
  | base => exact ⟨rfl,[],(List.append_nil _).symm⟩
  | succ t h ih =>
    obtain ⟨eq,l⟩ := quiet_tick T t (low _ (start.trans h))
    obtain ⟨z,e⟩ := ih.2
    refine ⟨eq.trans ih.1,?_⟩
    rcases l with ⟨f,_⟩|⟨a,f,_⟩
    · exact ⟨z,f.trans e⟩
    exact ⟨z++[a],by rw [f,e,List.append_assoc]⟩

theorem station (T : Timeline H k p j w c s) (low : ∀ i ≥ b, c i ≤ 2*j+2)
    (hi : 2*j < h) (many : Often (fun i => c i = h)) : Record H p w h := by
  let l := fun i => (s i).1
  let d := fun i => (contents (s i)).length
  let x := fun i => summarize (compact (s i))
  let P := fun i (a : Parcel Q C r) => l (i+1) = l i ++ [a] ∧
    h = pulse p j (x i) (value (l i)) a.2 ∧ d (i+1) = i+1
  have marks : Often (fun i => ∃ a, P i a) := by
    intro z
    obtain ⟨i,hb,e⟩ := many (max b z)
    refine ⟨i,by omega,?_⟩
    rcases (quiet_tick T i (low i (by omega))).2 with v|⟨a,f,u,t⟩
    · have := v.2; omega
    · exact ⟨a,f,e.symm.trans u,t⟩
  obtain ⟨f,a,inc,hf⟩ := choose_times b marks
  have ext : ∀ i t, i < t → ∃ z, l (f t) = l (f i) ++ (a i :: z) ∧
      contents (s (f t)) = contents (s (f i)) ++ word (a i :: z) ∧ d (f i) < d (f t) := by
    intro i t lt
    have lo := (hf i).1
    have m := (hf i).2
    obtain ⟨e,z,u⟩ := growing T low (i := f i+1) (by omega) (inc lt)
    change l (f t) = l (f i+1) ++ z at u
    rw [m.1,List.append_assoc] at u
    have eq : ∀ y, contents (s y) = contents (s y).2 ++ word (l y) := fun _ => rfl
    have le : d (f i+1) ≤ d (f t) := by
      unfold d
      rw [eq (f t),eq (f i+1),e,u,join_word,m.1]
      simp [word]
    refine ⟨z,u,?_,(lt_of_le_of_lt (T.len _) (by rw [m.2.2]; omega)).trans_le le⟩
    rw [eq (f t),eq (f i),(growing T low lo (inc lt).le).1,u,join_word,List.append_assoc]
    rfl
  have count : ∀ i, i ≤ (l (f i)).length := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨z,e,_⟩ := ext i (i+1) (by omega)
      rw [e,List.length_append,List.length_cons]
      omega
  let key := fun i => (x (f i),value (l (f i)),(a i).2)
  obtain ⟨g,mono,hg⟩ := recurrent_key key (k+1)
  let t := fun i => f (g i)
  let A := (a (g 0)).2
  let U := value (l (t 0))
  have same : ∀ i, x (t i) = x (t 0) ∧ value (l (t i)) = U ∧ (a (g i)).2 = A :=
    fun i => Prod.mk.inj ((hg i).2) |>.imp_right (fun e => Prod.mk.inj e)
  have pair : ∀ i v, i < v → d (t i) < d (t v) ∧
      ∃ y, Return U A y ∧ H (chunk w (d (t i)) (d (t v) - d (t i))) (unpack y) := by
    intro i v lt
    obtain ⟨z,e,q,gt⟩ := ext _ _ (mono lt)
    let R := a (g i) :: z
    change l (t v) = l (t i) ++ R at e
    change contents (s (t v)) = contents (s (t i)) ++ word R at q
    have ok : Fits (m+1) (l (t v)) := (T.clean _).1
    have ne : l (t v) ≠ [] := by simp [e,R]
    have sub : ∃ a b, l (t v) = a ++ R ++ b := ⟨_,[],by rw [List.append_nil,e]⟩
    have cls := factor_class ok.1 (ok.2 ne) sub (by simp [R])
    have left : value R = A * value z := by
      rw [← (same i).2.2]
      rfl
    have h₁ : U * value R = U := by
      rw [← (same v).2.1] -- replace both copies, then use the earlier cut on the left
      conv => lhs; lhs; rw [(same v).2.1,← (same i).2.1]
      rw [e,join_value]
    have h₂ : Below (value R) U := (same v).2.1 ▸ cls.2
    have h₃ : Below A (value R) := by
      have small := ok.1 (a (g i)) (by simp [e,R])
      rw [← (same i).2.2]
      apply same_class (show Below (value R) (a (g i)).2 by
        rw [left,← (same i).2.2]; exact (below_product ..).1)
      exact small.trans ((ok.2 ne).trans (smaller cls.1))
    refine ⟨gt,value R,⟨h₁,h₂,h₃,_,left⟩,?_⟩
    have pre := T.pre (t v)
    rw [q] at pre
    unfold d
    rw [q,chunk_cancel (T.pre _) pre]
    exact (T.cert (t v)).2.1 R sub
  obtain ⟨y,ret,_⟩ := (pair 0 1 (by omega)).2
  refine ⟨fun i => d (t i),x (t 0),y,fun i v lt => (pair i v lt).1,?_,?_,?_⟩
  · intro i
    unfold d
    rw [← T.pre,← (same i).1]
    exact (T.cert (t i)).1
  · intro i v lt
    obtain ⟨z,hz,e⟩ := (pair i v lt).2
    exact return_unique hz ret ▸ e
  · have stable : ¬ unstable U := by
      intro bad
      have h₁ : (l (f (g 0))).length ≤ k := (T.cert (t 0)).2.2.1 bad
      have h₂ := count (g 0)
      have h₃ := (hg 0).1
      omega
    have hh : h = pulse p j (x (t 0)) U A := (hf (g 0)).2.2.1
    have cond : Hit p (x (t 0)) U A ↔ Result p (x (t 0)) y :=
      (hit_iff ret).trans (and_iff_right stable)
    rw [hh,pulse]
    split
    · exact iff_of_true (by omega) (cond.mp (by assumption))
    · exact iff_of_false (by omega) (fun r => by have := cond.mpr r; contradiction)

theorem peak_record {u : ℕ → Tower W m} (T : Timeline H k p j w c u)
    (hi : 2*j < h) (peak : Peak c h) : Record H p w h := by
  induction m generalizing j with
  | zero =>
    obtain ⟨i,_,e⟩ := peak.2 0
    rcases T.rounds i with ⟨lo,_⟩|⟨_,a,sz,_⟩
    · omega
    · exact False.elim ((size_range _).1.not_ge sz)
  | succ m ih =>
    by_cases above : 2*(j+1) < h
    · exact ih (deeper T) above
    obtain ⟨b,lo⟩ := peak.1
    exact station T (b := b) (fun i h => (lo i h).trans (by omega)) hi peak.2

end Pipeline
end Parity
