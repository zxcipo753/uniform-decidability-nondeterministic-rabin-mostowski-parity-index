module
public import Parity.Paths

@[expose] public section
namespace Parity

variable {Q C : Type} {r n k : ℕ}
variable {A B : List (Letter Q C r)} {p q : Q} {x y : C → ℕ} {u : Label C r}
  {f g : Letter Q C r}

def Realizes (n : ℕ) (A : List (Letter Q C r)) (f : Letter Q C r) :=
  ∀ p q u, f.edge p q u → ∃ y, Travel n A p 0 q y u

def Covers (n : ℕ) (A : List (Letter Q C r)) (f : Letter Q C r) :=
  ∀ p x q y u, Travel n A p x q y u → f.edge p q u

theorem covers_from_zero
    (h : ∀ p q y u, Travel n A p 0 q y u → f.edge p q u) : Covers n A f := by
  intro p x q y u t
  obtain ⟨w,a,_⟩ := travel_shift (k := 0) t 0 (by simp)
  exact h p q w u a

theorem raise_bound (t : Travel n A p x q y u) (le : n ≤ k) : Travel k A p x q y u := by
  induction t with
  | nil b => exact .nil (fun c => (b c).trans le)
  | cons b e _ ih => exact .cons (fun c => (b c).trans le) e ih

theorem product_realizes (a : Realizes n A f) (b : Realizes k B g) :
    Realizes (n+k) (A++B) (f*g) := by
  rintro p q _ ⟨m,u,v,l,r,rfl⟩
  obtain ⟨x,t⟩ := a _ _ _ l
  obtain ⟨y,s⟩ := b _ _ _ r
  obtain ⟨z,w,_⟩ := travel_shift (k := n) s x (by simpa using travel_end t)
  rw [Nat.add_comm] at w
  exact ⟨z,travel_join (raise_bound t (by omega)) w⟩

theorem product_covers (a : Covers n A f) (b : Covers n B g) :
    Covers n (A++B) (f*g) := by
  intro p x q y u t
  obtain ⟨m,w,l,k,U,V,rfl⟩ := travel_cut t
  exact join_edge (a _ _ _ _ _ U) (b _ _ _ _ _ V)

theorem good_block (e : f.edge p p u) (h : good u) (a : Realizes n A f)
    (b : ∀ c, x c ≤ n) :
    ∃ y, Travel (2*n) A p x p y u ∧ ∀ c, y c ≤ n := by
  obtain ⟨z,t⟩ := a _ _ _ e
  obtain ⟨y,w,step⟩ := travel_shift (k := n) t x (by simpa using b)
  rw [show 2*n = n+n by omega]
  refine ⟨y,w,fun c => ?_⟩
  by_cases idle : u.2 c = 0
  · rw [← (travel_shape w c).1 idle]
    exact b c
  · have := h c
    exact ((step c).2 (Or.inl (by omega))).trans (travel_end t c)

theorem good_middle (e : f.edge p p u) (h : good u) (xs : List (List (Letter Q C r)))
    (a : ∀ W ∈ xs, Realizes n W f) (ne : xs ≠ []) (b : ∀ c, x c ≤ n) :
    ∃ y, Travel (2*n) xs.flatten p x p y u ∧ ∀ c, y c ≤ n := by
  induction xs generalizing x with
  | nil => contradiction
  | cons w ws ih =>
    obtain ⟨z,t,hz⟩ := good_block e h (a w (by simp)) b
    by_cases emp : ws = []
    · subst ws
      exact ⟨z,by simpa using t,hz⟩
    obtain ⟨y,v,hy⟩ := ih (fun W m => a W (by simp [m])) emp hz
    exact ⟨y,by simpa using travel_join t v,hy⟩

theorem sharp_realizes (xs : List (List (Letter Q C r))) (ne : xs ≠ [])
    (first : Realizes n A f) (last : Realizes n B f) (middle : ∀ W ∈ xs, Realizes n W f) :
    Realizes (3*n) (A ++ xs.flatten ++ B) (sharp good f) := by
  intro p q l H
  obtain ⟨m,a,d,b,U,D,G,V,rfl⟩ := (sharp_entry ..).mp H
  obtain ⟨z,t⟩ := first _ _ _ U
  obtain ⟨w,s,hw⟩ := good_middle D G xs middle ne (travel_end t)
  obtain ⟨y,v⟩ := last _ _ _ V
  obtain ⟨out,path,_⟩ := travel_shift (k := n) v w (by simpa using hw)
  exact ⟨out,travel_join (travel_join (raise_bound t (by omega)) (raise_bound s (by omega)))
    (raise_bound path (by omega))⟩

theorem covers_many (ff : f*f = f) (xs : List (List (Letter Q C r))) (ne : xs ≠ [])
    (cover : ∀ W ∈ xs, Covers n W f) : Covers n xs.flatten f := by
  induction xs with
  | nil => contradiction
  | cons w ws ih =>
    have a := cover w (by simp)
    by_cases e : ws = []
    · simpa [e] using a
    have z := product_covers a (ih e (fun W m => cover W (by simp [m])))
    rw [ff] at z
    exact z

end Parity
