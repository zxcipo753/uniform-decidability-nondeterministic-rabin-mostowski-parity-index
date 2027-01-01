module
public import Parity.Stage

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

def Tower (A : Type) : ℕ → Type :=
  Nat.rec.{2} Unit fun _ prev => A × prev

instance {A : Type} [Fintype A] : (m : ℕ) → Fintype (Tower A m) :=
  Nat.rec (motive := fun m => Fintype (Tower A m)) (inferInstanceAs (Fintype Unit))
    (fun _ rec => @instFintypeProd A _ _ rec)

def fill {A : Type} (a : A) : (m : ℕ) → Tower A m :=
  Nat.rec (motive := fun m => Tower A m) () (fun _ rec => (a,rec))

theorem fill_zero {A : Type} (a : A) : fill a 0 = () := rfl
theorem fill_succ {A : Type} (a : A) (m : ℕ) : fill a (m+1) = (a,fill a m) := rfl

def summarize : {m : ℕ} → Tower (Bank M) m → M
  | 0, _ => 1
  | _+1, (b,t) => summarize t * b.1

def compact : {m : ℕ} → Tower W m → Tower (Bank M) m
  | 0, _ => ()
  | _+1, (l,t) => (bank l,compact t)

def contents : {m : ℕ} → Tower W m → List (Letter Q C r)
  | 0, _ => []
  | _+1, (l,t) => contents t ++ word l

def pulse (p : Q) (j : ℕ) (pre b a : M) : ℕ := if Hit p pre b a then 2*j+2 else 2*j+1

-- Each emission is processed before the next input letter is read.
def cascade (p : Q) (j : ℕ) : {m : ℕ} → Tower (Bank M) m → M → Tower (Request M) m →
    Tower (Bank M) m × ℕ
  | 0, _, _, _ => ((),2*j+1)
  | m+1, (b,t), a, (d,s) =>
    let c := add b a
    match emit (m+1) c d with
    | none => ((c,t),pulse p j (summarize t * b.1) b.1 a)
    | some z =>
      let u := cascade p (j+1) t z s
      ((bank [],u.1),u.2)

def Clean : {m : ℕ} → Tower W m → Prop
  | 0, _ => True
  | m+1, (l,t) => Fits (m+1) l ∧ Clean t

def Protected (n : ℕ) : {m : ℕ} → Tower W m → Prop
  | 0, _ => True
  | _+1, (l,t) => Valid (Covers n) l ∧ (unstable (value l) → l.length ≤ limit Q C r n) ∧
      Protected n t

def Paid (k n : ℕ) : {m : ℕ} → Tower W m → Prop
  | 0, _ => True
  | _+1, (l,t) => Valid (Realizes n) l ∧ (unstable (value l) → l.length ≤ k) ∧
      Paid k (cost Q C r k n) t

inductive Move (p : Q) : (j : ℕ) → {m : ℕ} → Tower W m → Parcel Q C r → Tower W m → ℕ → Prop where
  | keep {j m} {l : W} {t : Tower W m} {a : Parcel Q C r} {d : Request M}
      (stop : emit (m+1) (bank (l++[a])) d = none) :
      Move p j (m := m+1) (l,t) a (l++[a],t)
        (pulse p j (summarize (compact t) * value l) (value l) a.2)
  | pass {j m} {l : W} {t u : Tower W m} {a : Parcel Q C r} {d : Request M} {z : M} {c}
      (out : emit (m+1) (bank (l++[a])) d = some z)
      (next : Move p (j+1) t (word (l++[a]),z) u c) :
      Move p j (m := m+1) (l,t) a ([],u) c

variable {m j c k n : ℕ} {p : Q} {a : Parcel Q C r}
  {s t : Tower (Batch Q C r) m}

theorem move_data (mv : Move p j s a t c) (cl : Clean s) (sz : size a.2 ≤ m) :
    Clean t ∧ contents t = contents s ++ a.1 ∧ 2*j+1 ≤ c ∧ c ≤ 2*(j+m) := by
  induction mv with
  | @keep j m l t a d e =>
    have f := retained (adding cl.1.1 sz) e
    refine ⟨⟨f,cl.2⟩,?_,?_⟩
    · simp only [contents,join_word,word_one,List.append_assoc]
    · unfold pulse; split <;> omega
  | @pass j m l t u a d z c e _ ih =>
    have drop := descends (adding cl.1.1 sz) (by simp) e
    obtain ⟨cu,eq,lo,hi⟩ := ih cl.2 (Nat.le_of_lt_succ drop)
    refine ⟨⟨empty_fits _,cu⟩,?_,by omega,by omega⟩
    simp only [contents,show word ([] : W) = [] from rfl,List.append_nil,eq,
      join_word,word_one,List.append_assoc]

theorem cascade_move (p : Q) (j : ℕ) (cl : Clean s) (sz : size a.2 ≤ m)
    (d : Tower (Request M) m) :
    ∃ t c, Move p j s a t c ∧ cascade p j (compact s) a.2 d = (compact t,c) := by
  induction m generalizing j a with
  | zero => exact False.elim ((size_range a.2).1.not_ge sz)
  | succ m ih =>
    obtain ⟨l,t⟩ := s
    obtain ⟨d,h⟩ := d
    cases e : emit (m+1) (bank (l++[a])) d with
    | none =>
      refine ⟨_,_,Move.keep e,?_⟩
      simp only [compact,cascade,← add_spec,e]
      rfl
    | some z =>
      have drop := descends (adding cl.1.1 sz) (by simp) e
      obtain ⟨u,c,mv,eq⟩ := ih (j+1) (a := (word (l++[a]),z)) cl.2 (Nat.le_of_lt_succ drop) h
      refine ⟨_,_,Move.pass e mv,?_⟩
      simp only [compact,cascade,← add_spec,e,eq]

theorem cascade_guard (p : Q) (j : ℕ) (cl : Clean s) (sz : size a.2 ≤ m)
    (pr : Protected n s) (v : Covers n a.1 (unpack a.2)) :
    ∃ d t c, Move p j s a t c ∧ cascade p j (compact s) a.2 d = (compact t,c) ∧ Protected n t := by
  induction m generalizing j a with
  | zero => exact False.elim ((size_range a.2).1.not_ge sz)
  | succ m ih =>
    obtain ⟨l,t⟩ := s
    have valid : Valid (Covers n) (l++[a]) := by
      intro y h
      rcases List.mem_append.mp h with h|h
      · exact pr.1 y h
      · rwa [List.mem_singleton.mp h]
    obtain ⟨d,g⟩ := guarded (adding cl.1.1 sz) valid
    unfold Guards at g
    cases e : emit (m+1) (bank (l++[a])) d with
    | none =>
      rw [e] at g
      refine ⟨(d,fill none m),_,_,Move.keep e,?_,valid,g,pr.2.2⟩
      simp only [compact,cascade,← add_spec,e]
      rfl
    | some z =>
      rw [e] at g
      have drop := descends (adding cl.1.1 sz) (by simp) e
      obtain ⟨h,u,c,mv,eq,prot⟩ := ih (j+1) (a := (word (l++[a]),z)) cl.2
        (Nat.le_of_lt_succ drop) pr.2.2 g
      refine ⟨(d,h),_,_,Move.pass e mv,?_,by simp [Valid],by simp,prot⟩
      simp only [compact,cascade,← add_spec,e,eq]

end Pipeline
end Parity
