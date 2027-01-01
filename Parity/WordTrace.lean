module
public import Parity.Station

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

variable {n m h : ℕ} {p : Q} {w : ℕ → Letter Q C r} {c : ℕ → ℕ}

omit [DecidableEq Q] [DecidableEq C] in
theorem record_win (rec : Record (Covers n) p w h)
    (pos : ∀ i x y l, (w i).edge x y l → 0 < l.1.val)
    (run : AcceptsAt w p n) : h%2 = 0 := by
  obtain ⟨f,x,y,inc,pre,sub,test⟩ := rec
  obtain ⟨q,g,⟨l,e⟩,loops⟩ := covered_loops pos f inc.id_le
    (fun _ => unpack x) (fun _ _ => unpack y) pre sub run
  obtain ⟨u,t⟩ := (loops 0).2
  exact test.mpr ⟨q,l,u,e,t⟩

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem record_run (rec : Record (Realizes n) p w h) (even : h%2 = 0) :
    AcceptsAt w p (2*n) := by
  obtain ⟨f,x,y,inc,pre,sub,test⟩ := rec
  obtain ⟨q,l,u,e,t⟩ := test.mp even
  let cut := prepend 0 f
  let parts := fun i => chunk w (cut i) (cut (i+1)-cut i)
  let summary := prepend (unpack x) (fun _ => unpack y)
  apply concatenate_loops («W» := parts) (c := cut) (u := prepend l (fun _ => u))
    (q := q) rfl (fun i => inc (Nat.lt_succ_self i)) _ (fun _ => chunk_occurs w _ _)
    summary _ e (fun _ => t)
  · intro i
    rw [show parts i = chunk w (cut i) (cut (i+1)-cut i) from rfl,chunk_size,Nat.add_sub_of_le]
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact (inc (Nat.lt_succ_self i)).le
  · rintro (_|i)
    · exact pre 0
    · exact sub i (i+1) (by omega)

def raw (b : M) : Parcel Q C r := ([unpack b],b)

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem raw_real (b : M) : Realizes 1 (raw b).1 (unpack b) := by
  intro p q u e
  refine ⟨updateAll u 0,?_⟩
  have endb : ∀ i, updateAll u 0 i ≤ 1 := by
    intro i
    simp only [updateAll,updateCounter,Pi.zero_apply]
    split_ifs <;> omega
  simpa [raw] using Travel.cons (n := 1) (x := 0) (by simp) e (Travel.nil endb)

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem raw_cover (b : M) (n : ℕ) : Covers n (raw b).1 (unpack b) := by
  intro p x q y u t
  cases t with
  | cons _ e t =>
    cases t
    simpa using e

theorem initial (m : ℕ) (n : ℕ) :
    Clean (fill ([] : W) m) ∧ Protected n (fill ([] : W) m) ∧
    contents (fill ([] : W) m) = [] ∧ compact (fill ([] : W) m) = fill (bank []) m := by
  induction m with
  | zero => exact ⟨trivial,trivial,rfl,rfl⟩
  | succ m ih =>
    refine ⟨⟨empty_fits _,ih.1⟩,⟨by simp [Valid],by simp,ih.2.1⟩,?_,?_⟩
    · simp [fill_succ,contents,ih.2.2.1,word]
    · simp only [fill_succ,compact,ih.2.2.2]; rfl

abbrev Depth (Q C : Type) (r : ℕ) [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] :=
  Fintype.card (B Q C r)

local notation "D" => Depth Q C r

structure Execution (p : Q) (a : ℕ → M) (s : ℕ → Tower W D) (c : ℕ → ℕ) : Prop where
  start : s 0 = fill [] D
  steps : ∀ i, Move p 0 (s i) (raw (a i)) (s (i+1)) (c i)

variable {a : ℕ → B Q C r} {s : ℕ → Tower (Batch Q C r) (Depth Q C r)}

theorem data_stream (ex : Execution p a s c) (i : ℕ) :
    Clean (s i) ∧ contents (s i) = chunk (unpack ∘ a) 0 i ∧ 1 ≤ c i ∧ c i ≤ 2*D := by
  have clean : ∀ i, Clean (s i) ∧ contents (s i) = chunk (unpack ∘ a) 0 i := by
    intro t
    induction t with
    | zero =>
      rw [ex.start]
      exact ⟨(initial _ 0).1,(initial _ 0).2.2.1⟩
    | succ t ih =>
      obtain ⟨ok,e,_⟩ := move_data (ex.steps t) ih.1 (size_range _).2
      exact ⟨ok,by rw [e,ih.2,chunk_split,Nat.zero_add]; rfl⟩
  have z := move_data (ex.steps i) (clean i).1 (size_range _).2
  exact ⟨(clean i).1,(clean i).2,z.2.2.1,by simpa using z.2.2.2⟩

theorem execution_record {H : Check Q C r} {k : ℕ} (ex : Execution p a s c)
    (e : ∀ i, Evidence H k (s i)) (peak : Peak c h) : Record H p (unpack ∘ a) h := by
  have T := data_stream ex
  obtain ⟨i,_,eq⟩ := peak.2 0
  refine peak_record (u := s) (j := 0) (c := c) (k := k)
    ⟨fun j => (T j).1,e,?_,?_,?_⟩ (by have := (T i).2.2.1; omega) peak
  · intro v
    rw [(T v).2.1,chunk_size]
  · intro v
    rw [(T v).2.1,chunk_size]
  · exact fun v => Or.inr ⟨(T _).2.1,_,(size_range _).2,ex.steps v⟩

theorem forward_trace (ex : Execution p a s c) (pr : ∀ i, Protected n (s i))
    (pos : ∀ i x y l, (a i).cell x y l = true → 0 < l.1.val)
    (run : AcceptsAt (unpack ∘ a) p n) : Wins c := by
  obtain ⟨h,hp⟩ := bounded_peak c (fun i => (data_stream ex i).2.2.2)
  exact ⟨h,record_win (execution_record ex (fun i => (coverage (pr i)).2) hp) pos run,hp⟩

noncomputable def uniform (Q C : Type) (r : ℕ) [Fintype Q] [Fintype C]
    [DecidableEq Q] [DecidableEq C] (k : ℕ) := 2 * total Q C r (k+1) 1 (Depth Q C r)

theorem reverse_trace {Z : Type} [Fintype Z] {z : ℕ → Z} (ex : Execution p a s c)
    (no : NoOdd z c) (win : Wins c) :
    AcceptsAt (unpack ∘ a) p (uniform Q C r (Fintype.card Z)) := by
  have cl := fun i => (data_stream ex i).1
  have paid := payment (p := p) (j := 0) (n := 1) no ex.start cl
    (fun i => Or.inr ⟨_,(size_range _).2,raw_real _,ex.steps i⟩)
  obtain ⟨h,e,peak⟩ := win
  exact record_run (execution_record ex (fun i => (paid_evidence (cl i) (paid i) le_rfl).2) peak) e

end Pipeline
end Parity
