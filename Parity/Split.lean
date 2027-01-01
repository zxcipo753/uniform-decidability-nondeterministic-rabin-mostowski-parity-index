module
public import Parity.Budget

@[expose] public section
namespace Parity
open Mode

abbrev Slot (M N : Machine) := ℕ × Mode × M.Q × N.Q

def resetQ (M : Machine) (c k : ℕ) (x : M.Q) := if k = c then x else M.init

def arm (M N : Machine) (b n : ℕ) (z : Option ℕ) (x : Slot M N) (p o : ℕ) (y : Slot M N) :=
  (y.2.1 = left ∧ y.2.2.2 = N.init ∧
    M.move n z (resetQ M x.1 y.1 x.2.2.1) p o y.2.2.1) ∨
  (y.2.1 = right ∧ y.2.2.1 = M.init ∧
    N.move n z (resetQ N x.1 y.1 x.2.2.2) p o y.2.2.2) ∨
  (y.2.1 = spent ∧ o = b ∧ y.2.2 = (M.init,N.init))

def fork (M N : Machine) (h b d : ℕ) : Machine where
  Q := Slot M N
  init := (0,free,M.init,N.init)
  box n := Set.Iic n ×ˢ Set.univ ×ˢ M.box n ×ˢ N.box n
  finite n := (Set.finite_Iic n).prod (Set.finite_univ.prod ((M.finite n).prod (N.finite n)))
  move n z x p o y :=
    p ≤ h ∧ x.1 + charge x.2.1 y.2.1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ y.1 ≤ n ∧
    (∀ t, z = some t → y.2.1 = select x.2.1 p t h d ∧ y.1 = x.1 + charge x.2.1 y.2.1) ∧
    arm M N b n z x p o y
  inv p t i x :=
    Credit p t h d i x.1 x.2.1 ∧ M.inv p t i x.2.2.1 ∧ N.inv p t i x.2.2.2

variable {M N : Machine} {h d b : ℕ}

theorem fork_transfer (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d)
    {n : ℕ} {f : Bool} {p t o : ℕ → ℕ} {x : ℕ → Slot M N} {a : ℕ}
    (w : ∀ i ≥ a, Walk (fork M N h b d) n f p t o x i) : Objective f p t o := by
  obtain ⟨k,hk,same⟩ := steady (u := fun i => (x i).1) (a := a) (n := n)
    (fun i hi => (w i hi).1.1) (by
      intro i hi
      have := (w i hi).2.2.1
      omega)
  have stay : ∀ i ≥ k, (x i).2.1 ≠ free →
      (x (i+1)).2.1 = (x i).2.1 ∧ (x i).2.1 ≠ spent := by
    intro i hi ne
    have l := (w i (by omega)).2.2.1
    have e := same i hi
    have c : charge (x i).2.1 (x (i+1)).2.1 = 0 := by omega
    simp [charge,ne] at c
    exact ⟨c.1.symm, c.1.symm ▸ c.2⟩
  have active : (x (k+1)).2.1 = left ∨ (x (k+1)).2.1 = right := by
    rcases (w k hk).2.2.2.2.2.2 with ⟨l,_⟩|⟨r,_⟩|⟨s,_⟩
    · exact Or.inl l
    · exact Or.inr r
    · exact False.elim ((stay (k+1) (by omega) (by simp [s])).2 s)
  have stable : ∀ i ≥ k+1, (x i).2.1 = (x (k+1)).2.1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (stay i (by omega) (by rw [ih]; rcases active with z|z <;> simp [z])).1.trans ih
  rcases active with l|r
  · apply mc.transfer (n := n) (a := k+1) (x := fun i => (x i).2.2.1)
    intro i hi
    have wi := w i (by omega)
    refine ⟨wi.1.2.2.1, ?_⟩
    have e := (stable (i+1) (by omega)).trans l
    have step := wi.2.2.2.2.2.2
    simp [arm,e,resetQ,(same i (by omega)).symm] at step
    exact step.2
  · apply nc.transfer (n := n) (a := k+1) (x := fun i => (x i).2.2.2)
    intro i hi
    have wi := w i (by omega)
    refine ⟨wi.1.2.2.2, ?_⟩
    have e := (stable (i+1) (by omega)).trans r
    have step := wi.2.2.2.2.2.2
    simp [arm,e,resetQ,(same i (by omega)).symm] at step
    exact step.2

theorem fork_extend (odd : h % 2 = 1) (even : d % 2 = 0)
    (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d)
    {p t : ℕ → ℕ} {s i : ℕ} {x : Slot M N} (sp : Sparse p t s)
    (hp : p i < h+1) (bt : b ≤ t i) (td : t i < d+1)
    (inv : (fork M N h b d).inv p t i x) :
    (∃ o y, (fork M N h b d).move (3*s+2) (some (t i)) x (p i) o y) ∧
    ∀ o y, (fork M N h b d).move (3*s+2) (some (t i)) x (p i) o y →
      (fork M N h b d).inv p t (i+1) y := by
  have choice : ∀ r, r = select x.2.1 (p i) (t i) h d →
      (r = left ∧ p i < h) ∨ (r = right ∧ t i < d) ∨ r = spent := by
    intro r e
    unfold select at e
    split_ifs at e <;> subst r <;> simp <;> omega
  have li : ∀ k, M.inv p t i (resetQ M x.1 k x.2.2.1) := by
    intro k
    unfold resetQ
    split
    · exact inv.2.1
    · exact mc.fresh _ _ _
  have ri : ∀ k, N.inv p t i (resetQ N x.1 k x.2.2.2) := by
    intro k
    unfold resetQ
    split
    · exact inv.2.2
    · exact nc.fresh _ _ _
  constructor
  · let r := select x.2.1 (p i) (t i) h d
    let k := x.1 + charge x.2.1 r
    have bd : k ≤ 3*s+2 := tick_bound sp odd even
      (credit_next (r := r) inv.1 (by omega) (by omega) rfl)
    have inc : k ≤ x.1 + 1 := by unfold k charge; split <;> omega
    suffices ∃ o u v, arm M N b (3*s+2) (some (t i)) x (p i) o (k,r,u,v) by
      obtain ⟨o,u,v,step⟩ := this
      refine ⟨o, (k,r,u,v), by omega,le_rfl,inc,bd,?_,step⟩
      intro t' eq
      cases eq
      exact ⟨rfl,rfl⟩
    rcases choice r rfl with ⟨l,pl⟩|⟨u,tr⟩|z
    · obtain ⟨o,y,a⟩ := (mc.extend sp pl bt td (li k)).1
      exact ⟨o,y,N.init,Or.inl ⟨l,rfl,a⟩⟩
    · obtain ⟨o,y,a⟩ := (nc.extend sp hp bt tr (ri k)).1
      exact ⟨o,M.init,y,Or.inr (Or.inl ⟨u,rfl,a⟩)⟩
    · exact ⟨b,M.init,N.init,Or.inr (Or.inr ⟨z,rfl,rfl⟩)⟩
  · rintro o y ⟨_,_,_,_,sel,step⟩
    obtain ⟨e,eq⟩ := sel _ rfl
    refine ⟨eq.symm ▸ credit_next inv.1 (by omega) (by omega) e, ?_⟩
    have allowed := choice _ e
    rcases step with ⟨l,g,u⟩|⟨r,g,u⟩|⟨_,_,g⟩
    · simp [l] at allowed
      rw [g]
      exact ⟨(mc.extend sp allowed bt td (li y.1)).2 _ _ u,nc.fresh ..⟩
    · simp [r] at allowed
      rw [g]
      exact ⟨mc.fresh ..,(nc.extend sp hp bt allowed (ri y.1)).2 _ _ u⟩
    · rw [g]
      exact ⟨mc.fresh ..,nc.fresh ..⟩

theorem fork_correct (bd : b ≤ d) (odd : h % 2 = 1) (even : d % 2 = 0)
    (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d) :
    Correct (fork M N h b d) (h+1) b (d+1) := by
  refine ⟨fun n => ⟨Nat.zero_le n,trivial,mc.start n,nc.start n⟩,?_,?_,?_,
    fun p t i => ⟨credit_start ..,mc.fresh ..,nc.fresh ..⟩,
    @fork_extend M N h d b odd even mc nc, @fork_transfer M N h d b mc nc⟩
  · rintro n z x p o y ⟨hp,_,_,_,_,⟨_,_,u⟩|⟨_,_,u⟩|⟨_,e,_⟩⟩
    · have := mc.range u; omega
    · have := nc.range u; omega
    · omega
  · rintro n m z x p o y nm ⟨hp,l,r,k,_,step⟩
    refine ⟨hp,l,r,k.trans nm,by simp,?_⟩
    rcases step with ⟨a,e,u⟩|⟨a,e,u⟩|g
    · exact Or.inl ⟨a,e,mc.weaken nm u⟩
    · exact Or.inr (Or.inl ⟨a,e,nc.weaken nm u⟩)
    · exact Or.inr (Or.inr g)
  · rintro n z x p o y ⟨_,_,l,r⟩ ⟨_,_,_,k,_,step⟩
    refine ⟨k,trivial,?_⟩
    rw [Set.mem_prod]
    rcases step with ⟨_,e,u⟩|⟨_,e,u⟩|⟨_,_,e⟩
    · rw [e]
      exact ⟨mc.closed (by unfold resetQ; split; exact l; exact mc.start _) u,nc.start _⟩
    · rw [e]
      exact ⟨mc.start _,nc.closed (by unfold resetQ; split; exact r; exact nc.start _) u⟩
    · rw [e]
      exact ⟨mc.start _,nc.start _⟩

end Parity
