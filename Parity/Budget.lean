module
public import Parity.Machine


@[expose] public section
namespace Parity

inductive Mode where
  | free | left | right | spent
  deriving DecidableEq

open Mode

instance : Fintype Mode where
  elems := {free,left,right,spent}
  complete m := by cases m <;> simp

def select (m : Mode) (p t h d : ℕ) : Mode :=
  if p = h then (if t = d then spent else right)
  else if t = d then left else if m = right then right else left

def charge (m r : Mode) : ℕ :=
  if m = free ∨ (m = r ∧ r ≠ spent) then 0 else 1

def potP (m : Mode) : ℕ := if m = spent ∨ m = right then 1 else 0

def potT (m : Mode) : ℕ := if m = spent then 2 else if m = right then 0 else 1

theorem potential {m r : Mode} {p t h d : ℕ} (e : r = select m p t h d) :
    (p ≠ h → charge m r + potP r ≤ potP m) ∧
    (t ≠ d → charge m r + potT r ≤ potT m) := by
  subst r
  by_cases a : p = h <;> by_cases b : t = d <;> cases m <;>
    simp [a,b,select,charge,potP,potT]

def Credit (p t : ℕ → ℕ) (h d i c : ℕ) (m : Mode) :=
  ∃ a l k, a ≤ l ∧ l ≤ i ∧ Ceiling p t h d a i ∧ Packed p t h d a l k ∧
    (¬ Hit p h l i ∨ ¬ Hit t d l i) ∧
    (¬ Hit p h l i → c + potP m ≤ 3*k+2) ∧
    (¬ Hit t d l i → c + potT m ≤ 3*k+2)

theorem credit_start (p t : ℕ → ℕ) (h d i : ℕ) : Credit p t h d i 0 free := by
  refine ⟨i,i,0,le_rfl,le_rfl,fun _ _ _ => by omega,packed_zero ..,Or.inl ?_,?_,?_⟩
  · rintro ⟨j,l,r,_⟩
    omega
  · simp [potP]
  · simp [potT]

theorem miss {p : ℕ → ℕ} {h i l : ℕ} (hi : l ≤ i) (a : ¬ Hit p h l (i+1)) :
    ¬ Hit p h l i ∧ p i ≠ h := by
  constructor
  · rintro ⟨z,r,s,e⟩
    exact a ⟨z,r,by omega,e⟩
  · exact fun e => a ⟨i,hi,by omega,e⟩

theorem credit_next {p t : ℕ → ℕ} {h d i c : ℕ} {m r : Mode}
    (cr : Credit p t h d i c m) (hp : p i ≤ h) (td : t i ≤ d)
    (e : r = select m (p i) (t i) h d) : Credit p t h d (i+1) (c + charge m r) r := by
  obtain ⟨a,l,k,al,li,b,pk,last,u,v⟩ := cr
  have bounds : Ceiling p t h d a (i+1) := by
    intro n hn ni
    by_cases z : n = i
    · exact z.symm ▸ (show p i ≤ h ∧ t i ≤ d from ⟨hp,td⟩)
    · exact b n hn (by omega)
  by_cases s : Hit p h l (i+1) ∧ Hit t d l (i+1)
  · have cost : c ≤ 3*k+2 := by
      rcases last with g|g
      · have := u g; omega
      · have := v g; omega
    have step : charge m r ≤ 1 := by unfold charge; split <;> omega
    refine ⟨a,i+1,k+1,by omega,le_rfl,bounds,packed_add pk al (by omega) s.1 s.2,Or.inl ?_,?_,?_⟩
    · rintro ⟨j,jl,jr,_⟩
      omega
    · intro _
      unfold potP
      split <;> omega
    · intro _
      unfold potT
      split_ifs <;> omega
  · refine ⟨a,l,k,al,by omega,bounds,pk,not_and_or.mp s,?_,?_⟩
    · intro g
      obtain ⟨g',ne⟩ := miss li g
      have := (potential e).1 ne
      have := u g'
      omega
    · intro g
      obtain ⟨g',ne⟩ := miss li g
      have := (potential e).2 ne
      have := v g'
      omega

theorem tick_bound {p t : ℕ → ℕ} {h d i c s : ℕ} {m : Mode}
    (sp : Sparse p t s) (odd : h % 2 = 1) (even : d % 2 = 0)
    (cr : Credit p t h d i c m) : c ≤ 3*s+2 := by
  obtain ⟨a,l,k,_,li,b,pk,last,u,v⟩ := cr
  have := sp h d a l k odd even (fun n hn nl => b n hn (by omega)) pk
  rcases last with g|g
  · have := u g; omega
  · have := v g; omega

end Parity
