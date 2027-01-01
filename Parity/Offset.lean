module
public import Parity.Ranks

@[expose] public section
namespace Parity
open scoped Classical

variable {A X R I K : Type} {T : Term A} {E : Arena X A R} {N n b k : ℕ}
  {S U : X → Prop}

theorem enabled_raise {a : A} {q : Memory T} {m : Offer T} (le : n ≤ N)
    (l : enabled n a T q m) : enabled N a T q m := by
  induction T with
  | leaf => exact l
  | sum T U t u =>
    change Sum (Offer T) (Offer U) at m
    cases m with
    | inl i => exact ⟨l.1,t (m := i) l.2⟩
    | inr i => exact ⟨l.1,u (m := i) l.2⟩
  | count T t =>
    change Bool × Offer T at m
    obtain ⟨f,i⟩ := m
    cases f
    · exact t (m := i) l
    · have z : q.1 < n ∧ enabled n a T (fresh T) i := l
      exact ⟨z.1.trans_le le,t (m := i) z.2⟩
  | restart g e T ih =>
    change Option (Offer T) at m
    cases m with
    | none => exact l
    | some i => exact ih (m := i) l

variable {W : X → I → Memory (.count T) → Prop} {G : Table X R I (.count T)}

def OffsetInv (T : Term A) (W : X → I → Memory (.count T) → Prop)
    (b k : ℕ) (x : X) (i : Bool × I) (q : Memory (.count T)) :=
  q.1 ≤ b ∧ Ready T W x (k+q.1) i q.2

noncomputable def offsetGraph (G : Table X R I (.count T))
    (W : X → I → Memory (.count T) → Prop) (k : ℕ) : Table X R (Bool × I) (.count T) where
  entry x := if e : Request T W x k then e.choose else (false,G.entry x)
  act x i a m :=
    let z := G.act x i.2 a (i.1 || m.1,m.2)
    (z.1,false,z.2)

def Shadow (T : Term A) (k : ℕ) (i : Bool) (q y : Memory (.count T)) :=
  (i = true ∧ y.1 < k+q.1 ∧ q.2 = fresh T) ∨ (i = false ∧ y.1 ≤ k+q.1 ∧ q.2 = y.2)

def forceTick (T : Term A) (f : Bool) (m : Offer (.count T)) : Offer (.count T) :=
  (f || m.1,m.2)

theorem shadow_step (room : k+b ≤ N) {i : Bool} {q y : Memory (.count T)}
    {a : A} {m : Offer (.count T)} (fit : q.1 ≤ b) (sim : Shadow T k i q y)
    (leg : enabled b a (.count T) q m) :
    enabled N a (.count T) y (forceTick T i m) ∧
    (advance (.count T) q m).1 ≤ b ∧
    Shadow T k false (advance (.count T) q m) (advance (.count T) y (forceTick T i m)) := by
  change Bool × Offer T at m
  obtain ⟨f,u⟩ := m
  rcases sim with ⟨rfl,lt,eq⟩|⟨rfl,le,eq⟩
  · cases f
    · have z : enabled b a T q.2 u := leg
      rw [eq] at z
      refine ⟨⟨show y.1 < N by omega,enabled_raise (by omega) z⟩,fit,Or.inr ⟨rfl,lt,?_⟩⟩
      change advance T q.2 u = advance T (fresh T) u
      rw [eq]
    · have z : q.1 < b ∧ enabled b a T (fresh T) u := leg
      exact ⟨⟨show y.1 < N by omega,enabled_raise (by omega) z.2⟩,z.1,
        Or.inr ⟨rfl,show y.1+1 ≤ k+(q.1+1) by omega,rfl⟩⟩
  · cases f
    · have z : enabled b a T q.2 u := leg
      rw [eq] at z
      refine ⟨enabled_raise (show b ≤ N by omega) z,fit,Or.inr ⟨rfl,le,?_⟩⟩
      change advance T q.2 u = advance T y.2 u
      rw [eq]
    · have z : q.1 < b ∧ enabled b a T (fresh T) u := leg
      exact ⟨⟨show y.1 < N by omega,enabled_raise (by omega) z.2⟩,z.1,
        Or.inr ⟨rfl,show y.1+1 ≤ k+(q.1+1) by omega,rfl⟩⟩

theorem offset_defense (room : k+b ≤ N) (h : Defends E N G S U W) :
    Defends E b (offsetGraph G W k) (fun x => Request T W x k)
      (fun y => U y ∧ Request T W y (k+b+1)) (OffsetInv T W b k) := by
  constructor
  · intro x e
    simp only [offsetGraph,dite_eq_left e]
    exact ⟨Nat.zero_le _,e.choose_spec⟩
  · rintro x i q a m ⟨fit,c,w,v,sim⟩ off leg
    obtain ⟨l,f,s⟩ := shadow_step (T := T) (i := i.1) (y := (c,w)) room fit sim leg
    have z := h.reply _ _ _ _ _ v off l
    refine ⟨z.1,fun y d => ?_⟩
    obtain ⟨u,t⟩ := z.2 y d
    let next := advance (.count T) (c,w) (forceTick T i.1 m)
    have le : next.1 ≤ k+(advance (.count T) q m).1 :=
      (s.resolve_left (fun e => Bool.noConfusion e.1)).2.1
    refine ⟨⟨u,?_⟩,f,next.1,next.2,t,s⟩
    exact ⟨(true,_),next.1,next.2,t,Or.inl ⟨rfl,by omega,rfl⟩⟩
  · rintro x i q a m ⟨fit,c,w,v,sim⟩ path win
    let u := fun j => forceTick T (i j).1 (m j)
    let y := replayState (.count T) (c,w) u
    have link : ∀ j, (q j).1 ≤ b ∧ Shadow T k (i j).1 (q j) (y j) := by
      intro j
      induction j with
      | zero => exact ⟨fit,sim⟩
      | succ j ih =>
        have z := shadow_step room ih.1 ih.2 (path j).2.1
        rw [(path j).2.2.2.1,(path j).2.2.2.2]
        exact z.2
    apply h.infinite x (fun j => (i j).2) y a u v _ win
    intro j
    exact ⟨(path j).1,(shadow_step room (link j).1 (link j).2 (path j).2.1).1,
      (path j).2.2.1,congrArg Prod.snd (path j).2.2.2.1,rfl⟩

theorem compressed_segment (room : k+b ≤ N) (h : Defends E N G S U W)
    (ih : Compress X R (.count T) b n K) :
    ∃ (F : Table X R K (.count T)) (J : X → K → Memory (.count T) → Prop),
    Defends E n F (fun x => Request T W x k)
      (fun y => U y ∧ Request T W y (k+b+1)) J := by
  have o := offset_defense room h
  let test := fun y => U y ∧ Request T W y (k+b+1)
  have adapter : Defends (testArena E test) b (offsetGraph G W k)
      (fun x => Request T W x k) (fun _ => True) (OffsetInv T W b k) := by
    refine ⟨o.init,?_,o.infinite⟩
    intro x i q a m v off leg
    have z := o.reply x i q a m v off leg
    exact ⟨⟨z.1,fun y e => (z.2 y e).1⟩,fun y e => ⟨trivial,(z.2 y e).2⟩⟩
  obtain ⟨F,J,z⟩ := ih _ _ _ _ _ adapter
  exact ⟨F,J,restore_test z⟩

end Parity
