module
public import Parity.Cycles

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

abbrev Check (Q C : Type) (r : ℕ) := List (Letter Q C r) → Letter Q C r → Prop

def Evidence (H : Check Q C r) (k : ℕ) : {m : ℕ} → Tower W m → Prop
  | 0, _ => True
  | _+1, (l,t) =>
      H (contents t ++ word l) (unpack (summarize (compact t) * value l)) ∧
      (∀ v : W, (∃ a b, l = a ++ v ++ b) → H (word v) (unpack (value v))) ∧
      (unstable (value l) → l.length ≤ k) ∧ Evidence H k t

variable {n m j k : ℕ} {s : Tower (Batch Q C r) m}

theorem coverage (pr : Protected n s) :
    Covers n (contents s) (unpack (summarize (compact s))) ∧
    Evidence (Covers n) (limit Q C r n) s := by
  induction m with
  | zero =>
    refine ⟨?_,trivial⟩
    exact
      (cover_batch (n := n) (l := ([] : W)) (by simp [Valid]))
  | succ m ih =>
    obtain ⟨l,t⟩ := s
    obtain ⟨left,sub⟩ := ih pr.2.2
    have h := product_covers left (cover_batch pr.1)
    rw [← times] at h
    refine ⟨h,h,?_,pr.2.1,sub⟩
    rintro v ⟨a,b,e⟩
    exact cover_batch (fun x u => pr.1 x (by rw [e]; simp [u]))

noncomputable def total (Q C : Type) (r k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total Q C r k (cost Q C r k n) m + cost Q C r k n

theorem paid_evidence (cl : Clean s) (ok : Paid k n s) {b : ℕ} (le : total Q C r k n m ≤ b) :
    Realizes (total Q C r k n m) (contents s) (unpack (summarize (compact s))) ∧
    Evidence (Realizes b) k s := by
  induction m generalizing n with
  | zero =>
    refine ⟨?_,trivial⟩
    rw [summarize,unit_val]
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨0,.nil (by simp)⟩
  | succ m ih =>
    obtain ⟨l,t⟩ := s
    rw [total] at le ⊢
    obtain ⟨left,sub⟩ := ih cl.2 ok.2.2 (by omega)
    have h := product_realizes left (retain_cost cl.1 ok.1 ok.2.1 (t := l) ⟨[],[],by simp⟩)
    rw [← times] at h
    exact ⟨h,realize_up h le,fun v t => realize_up (retain_cost cl.1 ok.1 ok.2.1 t) (by omega),
      ok.2.1,sub⟩

variable {A : Type}

theorem chunk_size (w : ℕ → A) (i n : ℕ) : (chunk w i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [chunk,ih]

theorem chunk_split (w : ℕ → A) (a i j : ℕ) :
    chunk w a (i+j) = chunk w a i ++ chunk w (a+i) j := by
  induction i generalizing a with
  | zero => simp [chunk]
  | succ i ih =>
    rw [Nat.succ_add,chunk,chunk,ih,show a+1+i=a+(i+1) by omega,List.cons_append]

theorem chunk_cancel {w : ℕ → A} {l v : List A} (h : l = chunk w 0 l.length)
    (e : l++v = chunk w 0 (l++v).length) : chunk w l.length ((l++v).length-l.length) = v := by
  rw [List.length_append,chunk_split,Nat.zero_add,← h] at e
  rw [List.length_append,Nat.add_sub_cancel_left]
  exact (List.append_cancel_left e).symm

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem chunk_occurs (w : ℕ → Letter Q C r) (a n : ℕ) : OccursAt w a (chunk w a n) := by
  induction n generalizing a with
  | zero => simp [OccursAt,chunk]
  | succ n ih =>
    rintro (_|i) h
    · rfl
    · rw [show a+(i+1)=a+1+i by omega]
      exact ih _ i (Nat.lt_of_succ_lt_succ h)

-- A timeline records all rounds, including the rounds where the stage
-- has no arrival. At an active cut the earlier stages have all cleared.
structure Timeline (H : Check Q C r) (k : ℕ) (p : Q) (j : ℕ) (w : ℕ → Letter Q C r)
    (c : ℕ → ℕ) {m : ℕ} (s : ℕ → Tower W m) : Prop where
  clean : ∀ i, Clean (s i)
  cert : ∀ i, Evidence H k (s i)
  pre : ∀ i, contents (s i) = chunk w 0 (contents (s i)).length
  len : ∀ i, (contents (s i)).length ≤ i
  rounds : ∀ i, (c i ≤ 2*j ∧ s (i+1) = s i) ∨
      (contents (s (i+1)) = chunk w 0 (i+1) ∧
        ∃ a : Parcel Q C r, size a.2 ≤ m ∧ Move p j (s i) a (s (i+1)) (c i))

variable {H : Check Q C r} {p : Q} {w : ℕ → Letter Q C r} {c : ℕ → ℕ}
  {v : ℕ → Tower (Batch Q C r) (m+1)}

theorem deeper (T : Timeline H k p j w c v) :
    Timeline H k p (j+1) w c (fun i => (v i).2) := by
  have step : ∀ i, (c i ≤ 2*(j+1) ∧ (v (i+1)).2 = (v i).2) ∨
      (contents (v (i+1)).2 = chunk w 0 (i+1) ∧
        ∃ a : Parcel Q C r, size a.2 ≤ m ∧ Move p (j+1) (v i).2 a (v (i+1)).2 (c i)) := by
    intro i
    rcases T.rounds i with ⟨lo,eq⟩|⟨e,a,h,mv⟩
    · exact Or.inl ⟨by omega,by rw [eq]⟩
    have ok := T.clean i
    generalize v i = y at ok mv ⊢
    generalize v (i+1) = z at e mv ⊢
    generalize c i = b at mv ⊢
    cases mv with
    | keep => exact Or.inl ⟨by unfold pulse; split <;> omega,rfl⟩
    | pass out next =>
      exact Or.inr ⟨by simpa only [contents,show word ([] : W) = [] from rfl,List.append_nil] using e,
        _,Nat.le_of_lt_succ (descends (adding ok.1.1 h) (by simp) out),next⟩
  have bd : ∀ i, (contents (v i).2).length ≤ i := by
    intro i
    have h := T.len i
    change (contents (v i).2 ++ word (v i).1).length ≤ i at h
    rw [List.length_append] at h
    exact Nat.le_trans (Nat.le_add_right ..) h
  refine ⟨fun i => (T.clean i).2,fun i => (T.cert i).2.2.2,?_,bd,step⟩
  intro i
  induction i with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (bd 0))
    simp [e,chunk]
  | succ i ih =>
    rcases step i with ⟨_,eq⟩|⟨eq,_⟩
    · rwa [eq]
    · rw [eq,chunk_size]

end Pipeline
end Parity
