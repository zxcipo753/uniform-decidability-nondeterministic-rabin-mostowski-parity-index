module
public import Parity.Compression

@[expose] public section
namespace Parity
open scoped Classical

variable {A X R I K : Type} {T : Term A} {E : Arena X A R} {N n : ℕ}
  {S : X → Prop} {g : A → Prop} {e : ℕ}

def Entry (T : Term A) (V : X → I → Memory T → Prop) (x : X) := ∃ i, V x i (fresh T)

def Reach (T : Term A) (V : X → I → Memory T → Prop) (x : X) := ∃ i w, V x i w

noncomputable def cutLoop (G : Table X R I (.restart g e T))
    (V : X → I → Memory T → Prop) : Table X R I T where
  entry x := if h : Entry T V x then h.choose else G.entry x
  act x i a m := G.act x i a (some m)

theorem loop_segment {G : Table X R I (.restart g e T)} {V : X → I → Memory T → Prop}
    (h : Defends E N G S (fun _ => True) V) :
    Defends (testArena E (Reach T V)) N (cutLoop G V) (Entry T V) (fun _ => True) V := by
  constructor
  · intro x z
    simp only [cutLoop,dite_eq_left z]
    exact z.choose_spec
  · intro x i q a m v o l
    have r := h.reply x i q a (some m) v o l
    exact ⟨⟨r.1,fun y d => ⟨_,_,(r.2 y d).2⟩⟩,r.2⟩
  · intro x i q a m init path
    exact h.infinite x i q a (fun j => some (m j)) init path

def closeLoop (g : A → Prop) (e : ℕ) (r : X → A → R) (F : Table X R K T)
    (E : Arena X A R) : Table X R K (.restart g e T) where
  entry := F.entry
  act x i a m := Option.elim m (r x a,(E.dest x a (r x a)).elim i F.entry) (F.act x i a)

def LoopInv (T : Term A) (U : X → Prop) (J : X → K → Memory T → Prop)
    (x : X) (i : K) (q : Memory T) := U x ∧ J x i q

theorem close_odd {r : X → A → R} {F : Table X R K T} {U B : X → Prop}
    {J : X → K → Memory T → Prop} (odd : e % 2 = 1) (dominates : ∀ m, output T m ≤ e)
    (sub : ∀ x, B x → U x)
    (win : Defends E n F B U J)
    (fireOK : ∀ x a, U x → E.offer x a → g a →
      E.ok x a (r x a) ∧ ∀ y, E.dest x a (r x a) = some y → B y) :
    Defends E n (closeLoop g e r F E) B (fun _ => True) (LoopInv T U J) := by
  constructor
  · exact fun x z => ⟨sub x z,win.init x z⟩
  · intro x i q a m v off l
    change Option (Offer T) at m
    cases m with
    | none =>
      have z := fireOK x a v.1 off l
      refine ⟨z.1,fun y d => ⟨trivial,sub _ (z.2 _ d),?_⟩⟩
      change E.dest x a (r x a) = some y at d
      change J y ((E.dest x a (r x a)).elim i F.entry) (fresh T)
      rw [d]
      exact win.init _ (z.2 _ d)
    | some m =>
      have z := win.reply x i q a m v.2 off l
      exact ⟨z.1,fun y d => ⟨trivial,z.2 y d⟩⟩
  · intro x i q a m init path w
    change ℕ → Option (Offer T) at m
    by_cases many : Often (fun j => m j = none)
    · have peak : Peak (fun j => output (.restart g e T) (m j)) e := by
        constructor
        · refine ⟨0,fun j _ => ?_⟩
          change output (.restart g e T) (m j) ≤ e
          cases m j with
          | none => exact le_rfl
          | some z => exact dominates z
        · intro j
          obtain ⟨l,h,f⟩ := many j
          exact ⟨l,h,by simp only [f]; rfl⟩
      obtain ⟨u,hu,pu⟩ := w
      have := peak_unique peak pu
      omega
    obtain ⟨k,hk⟩ := no_often many
    have parts : ∀ j, ∃ u, m (k+j) = some u := by
      intro j
      exact Option.ne_none_iff_exists'.mp (hk _ (by omega))
    choose u hu using parts
    have inv : ∀ j, LoopInv T U J (x j) (i j) (q j) := by
      intro j
      induction j with
      | zero => exact init
      | succ j ih =>
        obtain ⟨off,leg,d,b,c⟩ := path j
        rw [b,c]
        cases z : m j with
        | none =>
          rw [z] at leg d
          have good := (fireOK _ _ ih.1 off leg).2 _ d
          change E.dest (x j) (a j) (r (x j) (a j)) = some (x (j+1)) at d
          refine ⟨sub _ good,?_⟩
          change J _ ((E.dest (x j) (a j) (r (x j) (a j))).elim (i j) F.entry) (fresh T)
          rw [d]
          exact win.init _ good
        | some v =>
          rw [z] at leg d
          exact (win.reply _ _ _ _ v ih.2 off leg).2 _ d
    apply win.infinite (fun j => x (k+j)) (fun j => i (k+j)) (fun j => q (k+j))
      (fun j => a (k+j)) u (inv k).2
    · intro j
      have z := path (k+j)
      rw [hu] at z
      exact z
    · apply (wins_tail (p := fun j => output (.restart g e T) (m j)) k ?_).mp w
      intro j hj
      have v := hu (j-k)
      rw [Nat.add_sub_of_le hj] at v
      rw [v]
      rfl

theorem compress_odd (g : A → Prop) (odd : e % 2 = 1) (dominates : ∀ m, output T m ≤ e)
    (ih : Compress X R T N n K) : Compress X R (.restart g e T) N n K := by
  intro E S I G V h
  obtain ⟨F,J,body⟩ := ih _ _ _ _ _ (loop_segment (T := T) (V := V) h)
  have answers : ∀ x a, ∃ r, Reach T V x → E.offer x a → g a →
      E.ok x a r ∧ ∀ y, E.dest x a r = some y → Entry T V y := by
    intro x a
    by_cases z : Reach T V x
    · obtain ⟨i,q,v⟩ := z
      refine ⟨(G.act x i a none).1,fun _ o t => ?_⟩
      have m := h.reply x i q a none v o t
      exact ⟨m.1,fun y d => ⟨_,(m.2 y d).2⟩⟩
    · exact ⟨(G.act x (G.entry x) a none).1,fun u => False.elim (z u)⟩
  choose r hr using answers
  have z := close_odd odd dominates (fun _ b => by obtain ⟨i,v⟩ := b; exact ⟨i,_,v⟩)
    (restore_test body) hr
  exact ⟨_,_,fun x s => z.init x ⟨_,h.init x s⟩,z.reply,z.infinite⟩

end Parity
