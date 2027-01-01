module
public import Parity.Cascade

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

def NoOdd {Z : Type} (z : ℕ → Z) (c : ℕ → ℕ) :=
  ∀ i t, i < t → z i = z t → c i % 2 = 1 → (∀ h, i ≤ h → h < t → c h ≤ c i) → False

-- At inactive rounds the stage cannot change. An active round must store
-- the full arrival or pass its entire pending interval to the next stage.
def Tick (p : Q) (j : ℕ) {m : ℕ} (n : ℕ) (s t : Tower W m) (c : ℕ) :=
  (c ≤ 2*j ∧ t = s) ∨
    ∃ a : Parcel Q C r, size a.2 ≤ m ∧ Realizes n a.1 (unpack a.2) ∧ Move p j s a t c

variable {m n j k : ℕ} {p : Q} {c : ℕ → ℕ}
  {l : ℕ → Batch Q C r} {u : ℕ → Tower (Batch Q C r) m}
  {Z : Type} [Fintype Z] {z : ℕ → Z}

-- For an unstable nonempty list every later retention at this level has
-- the odd priority. The first arrival may have used the identity as prefix.
theorem unstable_length (no : NoOdd z c) (init : l 0 = [])
    (cl : ∀ i, Fits (m+1) (l i))
    (steps : ∀ i, Tick p j (m := m+1) n (l i,u i) (l (i+1),u (i+1)) (c i))
    (t : ℕ) (bad : unstable (value (l t))) : (l t).length ≤ Fintype.card Z + 1 := by
  have hist : ∀ t, unstable (value (l t)) → ∀ h, 0 < h → h < (l t).length →
      ∃ i, i < t ∧ (l i).length = h ∧ c i = 2*j+1 ∧
        ∀ v, i ≤ v → v < t → c v ≤ 2*j+1 := by
    intro b
    induction b with
    | zero => simp [init]
    | succ b ih =>
      intro ub h hp hb
      rcases steps b with ⟨small,eq⟩|⟨a,_,_,mv⟩
      · have e : l (b+1) = l b := congrArg Prod.fst eq
        rw [e] at ub hb
        obtain ⟨i,r,g,y,w⟩ := ih ub h hp hb
        refine ⟨i,by omega,g,y,fun v x f => ?_⟩
        rcases (show v ≤ b by omega).eq_or_lt with rfl|lt
        · omega
        · exact w _ x lt
      generalize e : c b = col at mv
      generalize e₁ : l (b+1) = v at mv ub hb
      generalize e₂ : u (b+1) = y at mv
      cases mv with
      | pass => simp at hb
      | keep =>
        simp only [List.length_append,List.length_singleton] at hb
        have ne : l b ≠ [] := by intro nil; simp [nil] at hb; omega
        have ok := cl (b+1)
        rw [e₁] at ok
        have pair := factor_class ok.1 (ok.2 (by simp)) ⟨[],[a],by simp⟩ ne
        have un := unstable_of_same pair.1 pair.2 ub
        have y : c b = 2*j+1 := by
          rw [e,pulse,ite_eq_right (fun h => h.1 un)]
        rcases (show h ≤ (l b).length by omega).eq_or_lt with eq|lt
        · exact ⟨b,by omega,eq.symm,y,fun v x f => by rw [show v = b by omega,y]⟩
        obtain ⟨i,r,g,t,w⟩ := ih un h hp lt
        refine ⟨i,by omega,g,t,fun v x f => ?_⟩
        rcases (show v ≤ b by omega).eq_or_lt with rfl|lt
        · omega
        · exact w _ x lt
  let N := (l t).length - 1
  choose f ht len odd high using fun h : Fin N =>
    hist t bad (h.val+1) (by omega) (by have := h.isLt; unfold N at this; omega)
  have inj : Function.Injective (z ∘ f) := by
    intro a b eq
    rcases lt_trichotomy (f a) (f b) with lt|e|lt
    · exact False.elim (no _ _ lt eq (by rw [odd]; omega) (fun v x g => by
        rw [odd]; exact high a v x (g.trans (ht b))))
    · apply Fin.ext
      have h := len a
      rw [e,len] at h
      omega
    · exact False.elim (no _ _ lt eq.symm (by rw [odd]; omega) (fun v x g => by
        rw [odd]; exact high b v x (g.trans (ht a))))
  have b := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at b
  unfold N at b
  omega

theorem payment {s : ℕ → Tower W m} (no : NoOdd z c) (init : s 0 = fill [] m)
    (cl : ∀ i, Clean (s i)) (steps : ∀ i, Tick p j n (s i) (s (i+1)) (c i)) :
    ∀ i, Paid (Fintype.card Z + 1) n (s i) := by
  induction m generalizing j n with
  | zero => exact fun _ => trivial
  | succ m ih =>
    let l := fun i => (s i).1
    let u := fun i => (s i).2
    have li : l 0 = [] := by simp [l,init,fill_succ]
    have ui : u 0 = fill [] m := by change (s 0).2 = fill [] m; rw [init,fill_succ]
    have bound := unstable_length (l := l) (u := u) no li (fun i => (cl i).1) steps
    have val : ∀ i, Valid (Realizes n) (l i) := by
      intro i
      induction i with
      | zero => simp [li,Valid]
      | succ i ind =>
        rcases steps i with ⟨_,e⟩|⟨a,_,ok,mv⟩
        · change Valid _ (s (i+1)).1
          rw [e]; exact ind
        generalize e : s (i+1) = w at mv
        change Valid _ (s (i+1)).1
        rw [e]
        generalize e' : s i = b at mv
        change Valid _ (s i).1 at ind
        rw [e'] at ind
        generalize g : c i = d at mv
        cases mv with
        | pass => simp [Valid]
        | keep =>
          intro v h
          rcases List.mem_append.mp h with h|h
          · exact ind v h
          · rwa [List.mem_singleton.mp h]
    have sub : ∀ i, Tick p (j+1) (cost Q C r (Fintype.card Z+1) n) (u i) (u (i+1)) (c i) := by
      intro i
      rcases steps i with ⟨lo,e⟩|⟨a,sz,ok,mv⟩
      · exact Or.inl ⟨by omega,congrArg Prod.snd e⟩
      have clean := (cl i).1
      have v := val i
      have b := bound i
      unfold u l at *
      generalize e : s (i+1) = w at mv ⊢
      generalize f : s i = y at mv clean v b ⊢
      generalize g : c i = d at mv ⊢
      cases mv with
      | keep =>
        left
        exact ⟨by unfold pulse; split <;> omega,rfl⟩
      | pass out next =>
        exact Or.inr ⟨_,Nat.le_of_lt_succ (descends (adding clean.1 sz) (by simp) out),
          emit_cost clean sz v b ok out,next⟩
    exact fun i => ⟨val i,bound i,ih ui (fun h => (cl h).2) sub i⟩

end Pipeline
end Parity
