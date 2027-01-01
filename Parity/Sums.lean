module
public import Parity.Compression

@[expose] public section
namespace Parity

variable {A X R I K L : Type} {T U : Term A} {E : Arena X A R} {N n : ℕ} {S : X → Prop}

theorem compress_leaf (g : A → Prop) (e : ℕ) :
    Compress X R (.leaf g e) N n Unit := by
  intro E S I G V h
  let F : Table X R Unit (.leaf g e) :=
    ⟨fun _ => (),fun x _ a m => ((G.act x (G.entry x) a m).1,())⟩
  refine ⟨F,fun x _ q => (q = false → S x),fun x s _ => s,?_,?_⟩
  · intro x i q a m inv off leg
    have s := inv leg.1
    have z := h.reply x _ _ a m (h.init x s) off ⟨rfl,leg.2⟩
    exact ⟨z.1,fun _ _ => ⟨trivial,fun p => by cases p⟩⟩
  · intro x i q a m _ path
    have l : q 1 = false := (path 1).2.1.1
    have u : q 1 = true := (path 0).2.2.2.2
    exact False.elim (Bool.noConfusion (l.symm.trans u))

def restring (G : Table X R I T) (f : Offer U → Offer T) : Table X R I U :=
  ⟨G.entry,fun x i a m => G.act x i a (f m)⟩

theorem restrict_defense {G : Table X R I T} {V : X → I → Memory T → Prop}
    (h : Defends E N G S (fun _ => True) V)
    (f : Offer U → Offer T) (p : Memory T → Memory U) (ok : Memory T → Prop)
    (start : ok (fresh T)) (init : p (fresh T) = fresh U)
    (priority : ∀ m, output T (f m) = output U m)
    (extendsMove : ∀ x a m, ok x → enabled N a U (p x) m →
      enabled N a T x (f m) ∧ ok (advance T x (f m)) ∧
      p (advance T x (f m)) = advance U (p x) m) :
    Defends E N (restring G f) S (fun _ => True)
      (fun x i q => ∃ w, V x i w ∧ ok w ∧ p w = q) := by
  constructor
  · exact fun x s => ⟨_,h.init x s,start,init⟩
  · rintro x i q a m ⟨w,v,y,rfl⟩ off leg
    obtain ⟨u,z,b⟩ := extendsMove w a m y leg
    have g := h.reply x i w a _ v off u
    exact ⟨g.1,fun _ d => ⟨trivial,_,(g.2 _ d).2,z,b⟩⟩
  · rintro x i q a m ⟨w,v,y,r⟩ path win
    let u := fun j => f (m j)
    let z := replayState T w u
    have link : ∀ j, ok (z j) ∧ p (z j) = q j := by
      intro j
      induction j with
      | zero => exact ⟨y,r⟩
      | succ j ih =>
        have s := extendsMove _ (a j) (m j) ih.1 (by rw [ih.2]; exact (path j).2.1)
        exact ⟨s.2.1,by rw [(path j).2.2.2.2,← ih.2]; exact s.2.2⟩
    apply h.infinite x i z a u v
    · intro j
      have s := extendsMove _ (a j) (m j) (link j).1 (by rw [(link j).2]; exact (path j).2.1)
      exact ⟨(path j).1,s.1,(path j).2.2.1,(path j).2.2.2.1,rfl⟩
    · simpa only [u,priority] using win

def combine (F : Table X R K T) (G : Table X R L U) : Table X R (K × L) (.sum T U) where
  entry x := (F.entry x,G.entry x)
  act x i a m :=
    Sum.elim (fun l => ((F.act x i.1 a l).1,(F.act x i.1 a l).2,i.2))
      (fun r => ((G.act x i.2 a r).1,i.1,(G.act x i.2 a r).2)) m

theorem combine_defense {F : Table X R K T} {G : Table X R L U}
    {V : X → K → Memory T → Prop} {W : X → L → Memory U → Prop}
    (a : Defends E n F S (fun _ => True) V) (b : Defends E n G S (fun _ => True) W) :
    Defends E n (combine F G) S (fun _ => True)
      (fun x i q => (q.1 ≠ some true → V x i.1 q.2.1) ∧
        (q.1 ≠ some false → W x i.2 q.2.2)) := by
  constructor
  · exact fun x s => ⟨fun _ => a.init x s,fun _ => b.init x s⟩
  · intro x i q l m inv off leg
    change Sum (Offer T) (Offer U) at m
    cases m with
    | inl y =>
      have s := a.reply x _ _ l y (inv.1 leg.1) off leg.2
      exact ⟨s.1,fun _ e => ⟨trivial,fun _ => (s.2 _ e).2,fun ne => False.elim (ne rfl)⟩⟩
    | inr y =>
      have s := b.reply x _ _ l y (inv.2 leg.1) off leg.2
      exact ⟨s.1,fun _ e => ⟨trivial,fun ne => False.elim (ne rfl),fun _ => (s.2 _ e).2⟩⟩
  · intro x i q l m init path win
    change ℕ → Sum (Offer T) (Offer U) at m
    cases first : m 0 with
    | inl y =>
      have all : ∀ j, ∃ z, m j = Sum.inl z := by
        intro j
        induction j with
        | zero => exact ⟨y,first⟩
        | succ j ih =>
          obtain ⟨z,e⟩ := ih
          have link := (path j).2.2.2.2
          have leg := (path (j+1)).2.1
          rw [e] at link
          rw [link] at leg
          cases g : m (j+1) with
          | inl u => exact ⟨u,rfl⟩
          | inr u => rw [g] at leg; exact False.elim (leg.1 rfl)
      choose u hu using all
      have s := (path 0).2.1
      rw [hu] at s
      apply a.infinite x (fun j => (i j).1) (fun j => (q j).2.1) l u (init.1 s.1)
      · intro j
        have z := path j
        rw [hu] at z
        exact ⟨z.1,z.2.1.2,z.2.2.1,congrArg Prod.fst z.2.2.2.1,
          congrArg (fun w : Memory (.sum T U) => w.2.1) z.2.2.2.2⟩
      · simp only [hu] at win
        exact win
    | inr y =>
      have all : ∀ j, ∃ z, m j = Sum.inr z := by
        intro j
        induction j with
        | zero => exact ⟨y,first⟩
        | succ j ih =>
          obtain ⟨z,e⟩ := ih
          have link := (path j).2.2.2.2
          have leg := (path (j+1)).2.1
          rw [e] at link
          rw [link] at leg
          cases g : m (j+1) with
          | inr u => exact ⟨u,rfl⟩
          | inl u => rw [g] at leg; exact False.elim (leg.1 rfl)
      choose u hu using all
      have s := (path 0).2.1
      rw [hu] at s
      apply b.infinite x (fun j => (i j).2) (fun j => (q j).2.2) l u (init.2 s.1)
      · intro j
        have z := path j
        rw [hu] at z
        exact ⟨z.1,z.2.1.2,z.2.2.1,congrArg Prod.snd z.2.2.2.1,
          congrArg (fun w : Memory (.sum T U) => w.2.2) z.2.2.2.2⟩
      · simp only [hu] at win
        exact win

theorem compress_sum (a : Compress X R T N n K) (b : Compress X R U N n L) :
    Compress X R (.sum T U) N n (K × L) := by
  intro E S I G V h
  have l := restrict_defense (U := T) h Sum.inl (fun w => w.2.1)
    (fun w => w.1 ≠ some true) (by simp [fresh]) rfl (fun _ => rfl)
    (fun _ _ _ ok leg => ⟨⟨ok,leg⟩,(by simp [advance,Sum.elim]),rfl⟩)
  have r := restrict_defense (U := U) h Sum.inr (fun w => w.2.2)
    (fun w => w.1 ≠ some false) (by simp [fresh]) rfl (fun _ => rfl)
    (fun _ _ _ ok leg => ⟨⟨ok,leg⟩,(by simp [advance,Sum.elim]),rfl⟩)
  obtain ⟨_,_,u⟩ := a _ _ _ _ _ l
  obtain ⟨_,_,v⟩ := b _ _ _ _ _ r
  exact ⟨_,_,combine_defense u v⟩

end Parity
