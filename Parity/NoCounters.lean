module
public import Parity.WordDecision

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q : Type} {r : ℕ} [Fintype Q] [DecidableEq Q]
local notation "M" => B Q Empty r

-- With no counters every idempotent is stable. Repeat the same relation
-- sufficiently often to expose a loop using the coverage argument.
theorem no_drop (f : M) (e : f*f = f) : bitsSharp noInc f = f := by
  have idem : unpack f * unpack f = unpack f := by rw [← times,e]
  have many : ∀ k : ℕ, Realizes 0 (List.replicate (k+1) [unpack f]).flatten (unpack f) := by
    intro k
    induction k with
    | zero =>
      intro p q u h
      refine ⟨updateAll u 0,?_⟩
      have endb : ∀ i, updateAll u 0 i ≤ 0 := fun i => nomatch i
      have path := Travel.cons (n := 0) (x := 0) (by simp) h (Travel.nil endb)
      simpa using path
    | succ k ih =>
      have one : Realizes 0 [unpack f] (unpack f) := by
        intro p q u h
        have endb : ∀ i, updateAll u 0 i ≤ 0 := fun i => nomatch i
        exact ⟨_,by simpa using Travel.cons (n := 0) (x := 0) (by simp) h (Travel.nil endb)⟩
      have z := product_realizes one ih
      rw [idem] at z
      rw [List.replicate_succ,List.flatten_cons]
      exact z
  let k := Fintype.card Q + 1
  have cov := sharp_covers (n := 0) idem (List.replicate (k+1) [unpack f])
    (by intro s h; rw [(List.mem_replicate.mp h).2]; exact raw_cover f 0)
    (by simp [k])
  apply bits_injective
  rw [compute_sharp]
  apply mat_ext
  intro p q l
  refine ⟨sharp_subset idem,fun h => ?_⟩
  obtain ⟨y,t⟩ := many k _ _ _ h
  exact cov _ _ _ _ _ t

theorem quiet (b : M) : ¬ unstable b :=
  fun ⟨f,_,_,e,h⟩ => h (no_drop f e)

variable {m j n c : ℕ} {p : Q} {s t : Tower (Batch Q Empty r) m} {a : Parcel Q Empty r}

theorem preserve_zero (mv : Move p j s a t c) (pr : Protected 0 s)
    (h : Covers 0 a.1 (unpack a.2)) : Protected 0 t := by
  induction mv with
  | keep =>
    refine ⟨?_,fun bad => False.elim (quiet _ bad),pr.2.2⟩
    intro b mem
    rcases List.mem_append.mp mem with u|u
    · exact pr.1 _ u
    · rwa [List.mem_singleton.mp u]
  | @pass j m l t u a d z c out next ih =>
    refine ⟨by simp [Valid],by simp,ih pr.2.2 ?_⟩
    rcases cases_emit out with ⟨_,rfl⟩|⟨_,bad,_⟩
    · apply cover_batch
      intro b mem
      rcases List.mem_append.mp mem with u|u
      · exact pr.1 _ u
      · rwa [List.mem_singleton.mp u]
    · exact False.elim (quiet _ bad)

theorem preserve_real (mv : Move p j s a t c) (cl : Clean s) (sz : size a.2 ≤ m)
    (pr : Paid 0 n s) (h : Realizes n a.1 (unpack a.2)) : Paid 0 n t := by
  induction mv generalizing n with
  | keep =>
    refine ⟨?_,fun bad => False.elim (quiet _ bad),pr.2.2⟩
    intro b mem
    rcases List.mem_append.mp mem with u|u
    · exact pr.1 _ u
    · rwa [List.mem_singleton.mp u]
  | pass out _ ih =>
    have drop := descends (adding cl.1.1 sz) (by simp) out
    exact ⟨by simp [Valid],by simp,ih cl.2 (Nat.le_of_lt_succ drop) pr.2.2
      (emit_cost cl.1 sz pr.1 pr.2.1 h out)⟩

theorem zero_iff {a : ℕ → B Q Empty r} {s : ℕ → Tower (Batch Q Empty r) (Depth Q Empty r)}
    {c : ℕ → ℕ} (ex : Execution p a s c)
    (pos : ∀ i x y l, (a i).cell x y l = true → 0 < l.1.val) :
    Wins c ↔ AcceptsAt (unpack ∘ a) p 0 := by
  constructor
  · rintro ⟨h,e,peak⟩
    have cl := fun i => (data_stream ex i).1
    have paid : ∀ i, Paid 0 1 (s i) := by
      intro i
      induction i with
      | zero =>
        rw [ex.start]
        suffices ∀ m n, Paid 0 n (fill ([] : Batch Q Empty r) m) from this _ _
        intro m
        induction m with
        | zero => exact fun _ => trivial
        | succ m ih => exact fun _ => ⟨by simp [Valid],by simp,ih _⟩
      | succ i ih => exact preserve_real (ex.steps i) (cl i) (size_range _).2 ih (raw_real _)
    obtain ⟨z,l,hz,leg,win⟩ := record_run
      (execution_record ex (fun i => (paid_evidence (cl i) (paid i) le_rfl).2) peak) e
    exact ⟨z,l,hz,fun i => ⟨(fun u => nomatch u),(leg i).2⟩,win⟩
  · intro run
    refine forward_trace ex ?_ pos run
    intro i
    induction i with
    | zero => rw [ex.start]; exact (initial _ _).2.1
    | succ i ih => exact preserve_zero (ex.steps i) ih (raw_cover _ _)

end Pipeline
end Parity
