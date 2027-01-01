module
public import Parity.History
public import Parity.Inspector

@[expose] public section
namespace Parity
open Mode

variable {A : Type} {M N : Machine} {T U : Term A} {p : A → ℕ} {h d b n : ℕ}

-- Only the unmarked transition relation is used by the acceptance game.
structure Interprets (p : A → ℕ) (M : Machine) (T : Term A) where
  rel : ℕ → M.Q → Memory T → Prop
  start : ∀ n, rel n M.init (fresh T)
  perform : ∀ {n x q a m}, rel n x q → enabled n a T q m →
    ∃ y, M.move n none x (p a) (output T m) y ∧ rel n y (advance T q m)
  name : ∀ {n x q a o y}, rel n x q → M.move n none x (p a) o y →
    ∃ m, enabled n a T q m ∧ output T m = o ∧ rel n y (advance T q m)

def emptyTerm (A : Type) : Term A := .leaf (fun _ => False) 0

def dead_interpreter (p : A → ℕ) : Interprets p dead (emptyTerm A) where
  rel _ _ _ := True
  start _ := trivial
  perform _ l := False.elim l.2
  name _ l := False.elim l

def repeatTerm (p : A → ℕ) (T : Term A) (h d : ℕ) : Term A :=
  .restart (fun a => p a ≤ h ∧ fire h d (p a) none) d (.count T)

def loop_interpreter (h d : ℕ) (c : Interprets p M T) :
    Interprets p (loop M h d) (repeatTerm p T h d) where
  rel n x q := x.1 = q.1 ∧ c.rel n x.2 q.2
  start n := ⟨rfl,c.start n⟩
  perform := by
    intro n x q a m v l
    change Option (Bool × Offer T) at m
    cases m with
    | none => exact ⟨_,Or.inl ⟨l.1,l.2,rfl,rfl⟩,rfl,c.start n⟩
    | some m =>
      obtain ⟨f,u⟩ := m
      cases f
      · obtain ⟨y,e,r⟩ := c.perform v.2 (a := a) (m := u) l
        exact ⟨(x.1,y),Or.inr ⟨by simp [enter],Or.inl ⟨rfl,e⟩⟩,v.1,r⟩
      · have z : q.1 < n ∧ enabled n a T (fresh T) u := l
        obtain ⟨y,e,r⟩ := c.perform (c.start n) z.2
        exact ⟨(x.1+1,y),Or.inr ⟨by simp [enter],Or.inr
          ⟨rfl,rfl,show x.1+1 ≤ n by rw [v.1]; exact z.1,e⟩⟩,
          congrArg Nat.succ v.1,r⟩
  name := by
    rintro n x q a o y v (⟨le,f,rfl,rfl⟩|⟨_,⟨k,u⟩|⟨_,k,le,u⟩⟩)
    · exact ⟨none,⟨le,f⟩,rfl,rfl,c.start _⟩
    · obtain ⟨m,l,z,r⟩ := c.name v.2 u
      exact ⟨some (false,m),l,z,k.trans v.1,r⟩
    · obtain ⟨m,l,z,r⟩ := c.name (c.start n) u
      have t : y.1 = q.1+1 := k.trans (congrArg Nat.succ v.1)
      exact ⟨some (true,m),⟨show q.1 < n by rw [t] at le; exact le,l⟩,z,t,r⟩

def alternatives (p : A → ℕ) (T U : Term A) (h b : ℕ) : Term A :=
  .sum T (.sum U (.leaf (fun a => p a ≤ h) b))

inductive Aligned (c : Interprets p M T) (j : Interprets p N U) (h b n : ℕ) :
    Mode × M.Q × N.Q → Memory (alternatives p T U h b) → Prop where
  | start : Aligned c j h b n (free,M.init,N.init) (fresh (alternatives p T U h b))
  | l {x q} (v : c.rel n x q) : Aligned c j h b n (left,x,N.init)
      (some false,q,none,fresh U,false)
  | r {x q} (v : j.rel n x q) : Aligned c j h b n (right,M.init,x)
      (some true,fresh T,some false,q,false)
  | done : Aligned c j h b n (spent,M.init,N.init) (some true,fresh T,some true,fresh U,true)

def AllowedArm (M N : Machine) (h b n : ℕ) (x : Mode × M.Q × N.Q)
    (p o : ℕ) (y : Mode × M.Q × N.Q) :=
  p ≤ h ∧ charge x.1 y.1 = 0 ∧
    ((y.1 = left ∧ y.2.2 = N.init ∧ M.move n none x.2.1 p o y.2.1) ∨
     (y.1 = right ∧ y.2.1 = M.init ∧ N.move n none x.2.2 p o y.2.2) ∨
     (y.1 = spent ∧ o = b ∧ y.2 = (M.init,N.init)))

variable {c : Interprets p M T} {j : Interprets p N U} {x y : Mode × M.Q × N.Q}
  {q : Memory (alternatives p T U h b)} {a : A} {o : ℕ}

theorem arm_name (v : Aligned c j h b n x q) (s : AllowedArm M N h b n x (p a) o y) :
    ∃ m, enabled n a (alternatives p T U h b) q m ∧ output (alternatives p T U h b) m = o ∧
      Aligned c j h b n y (advance (alternatives p T U h b) q m) := by
  obtain ⟨mode,u,w⟩ := y
  obtain ⟨le,ch,e⟩ := s
  dsimp only at e ch
  rcases e with ⟨rfl,rfl,move⟩|⟨rfl,rfl,move⟩|⟨rfl,rfl,eq⟩
  · cases v with
    | start =>
      obtain ⟨m,l,r,v⟩ := c.name (c.start n) move
      exact ⟨.inl m,⟨fun e => (by cases e),l⟩,r,.l v⟩
    | l t =>
      obtain ⟨m,l,r,v⟩ := c.name t move
      exact ⟨.inl m,⟨fun e => (by cases e),l⟩,r,.l v⟩
    | r | done => cases ch
  · cases v with
    | start =>
      obtain ⟨m,l,r,v⟩ := j.name (j.start n) move
      exact ⟨.inr (.inl m),⟨fun e => (by cases e),fun e => (by cases e),l⟩,r,.r v⟩
    | r t =>
      obtain ⟨m,l,r,v⟩ := j.name t move
      exact ⟨.inr (.inl m),⟨fun e => (by cases e),fun e => (by cases e),l⟩,r,.r v⟩
    | l | done => cases ch
  · cases eq
    cases v with
    | start => exact ⟨.inr (.inr ()),⟨fun e => (by cases e),fun e => (by cases e),rfl,le⟩,rfl,.done⟩
    | l | r | done => cases ch

theorem arm_perform (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d)
    (v : Aligned c j h b n x q) {m : Offer (alternatives p T U h b)}
    (l : enabled n a (alternatives p T U h b) q m) :
    ∃ y, AllowedArm M N h b n x (p a) (output (alternatives p T U h b) m) y ∧
      Aligned c j h b n y (advance (alternatives p T U h b) q m) := by
  change Sum (Offer T) (Sum (Offer U) Unit) at m
  rcases m with t|t|t
  · cases v with
    | start =>
      obtain ⟨y,u,r⟩ := c.perform (c.start n) (a := a) (m := t) l.2
      exact ⟨(left,y,N.init),⟨(mc.range u).1.le,rfl,Or.inl ⟨rfl,rfl,u⟩⟩,.l r⟩
    | l z =>
      obtain ⟨y,u,r⟩ := c.perform z (a := a) (m := t) l.2
      exact ⟨(left,y,N.init),⟨(mc.range u).1.le,rfl,Or.inl ⟨rfl,rfl,u⟩⟩,.l r⟩
    | r | done => exact False.elim (l.1 rfl)
  · cases v with
    | start =>
      obtain ⟨y,u,r⟩ := j.perform (j.start n) (a := a) (m := t) l.2.2
      exact ⟨(right,M.init,y),⟨Nat.le_of_lt_succ (nc.range u).1,rfl,Or.inr (Or.inl
        ⟨rfl,rfl,u⟩)⟩,.r r⟩
    | r z =>
      obtain ⟨y,u,r⟩ := j.perform z (a := a) (m := t) l.2.2
      exact ⟨(right,M.init,y),⟨Nat.le_of_lt_succ (nc.range u).1,rfl,Or.inr (Or.inl
        ⟨rfl,rfl,u⟩)⟩,.r r⟩
    | l => exact False.elim (l.1 rfl)
    | done => exact False.elim (l.2.1 rfl)
  · cases v with
    | start => exact ⟨(spent,M.init,N.init),
        ⟨l.2.2.2,rfl,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩,.done⟩
    | l => exact False.elim (l.1 rfl)
    | r => exact False.elim (l.2.1 rfl)
    | done => cases l.2.2.1

end Parity
