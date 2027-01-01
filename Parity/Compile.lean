module
public import Parity.Interpreter

@[expose] public section
namespace Parity
open Mode

variable {A : Type} {M N : Machine} {T U : Term A} {p : A → ℕ} {h d b n : ℕ}

def fork_interpreter (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d)
    (c : Interprets p M T) (j : Interprets p N U) :
    Interprets p (fork M N h b d) (.count (alternatives p T U h b)) where
  rel n x q := x.1 = q.1 ∧ x.1 ≤ n ∧ Aligned c j h b n x.2 q.2
  start _ := ⟨rfl,Nat.zero_le _,.start⟩
  perform := by
    intro n x q a m v l
    change Bool × Offer (alternatives p T U h b) at m
    obtain ⟨f,u⟩ := m
    cases f
    · obtain ⟨y,⟨le,z,k⟩,r⟩ := arm_perform mc nc v.2.2 (a := a) (m := u) l
      refine ⟨(x.1,y),⟨le,?_,Nat.le_succ _,v.2.1,by simp,?_⟩,v.1,v.2.1,r⟩
      · exact Nat.le_of_eq (congrArg (x.1 + ·) z)
      · simp only [arm,resetQ,↓reduceIte]
        exact k
    · have t : q.1 < n ∧ enabled n a (alternatives p T U h b) (fresh _) u := l
      obtain ⟨y,⟨le,_,k⟩,r⟩ := arm_perform mc nc (c := c) (j := j) .start t.2
      have lt : x.1 + 1 ≤ n := by rw [v.1]; exact t.1
      refine ⟨(x.1+1,y),⟨le,?_,le_rfl,lt,by simp,?_⟩,congrArg Nat.succ v.1,lt,r⟩
      · apply Nat.add_le_add_left
        unfold charge
        split <;> decide
      · simp only [arm,resetQ,Nat.succ_ne_self,↓reduceIte]
        exact k
  name := by
    intro n x q a o y v step
    obtain ⟨le,lo,hi,fit,_,k⟩ := step
    have e := v.1
    by_cases same : y.1 = x.1
    · have s : AllowedArm M N h b n x.2 (p a) o y.2 := by
        refine ⟨le,show charge x.2.1 y.2.1 = 0 by omega,?_⟩
        simpa only [arm,resetQ,same,↓reduceIte] using k
      obtain ⟨m,l,r,z⟩ := arm_name v.2.2 s
      exact ⟨(false,m),l,r,same.trans e,fit,z⟩
    · have s : AllowedArm M N h b n (free,M.init,N.init) (p a) o y.2 := by
        refine ⟨le,rfl,?_⟩
        simpa only [arm,resetQ,same,↓reduceIte] using k
      obtain ⟨m,l,r,z⟩ := arm_name (c := c) (j := j) .start s
      exact ⟨(true,m),⟨show q.1 < n by omega,l⟩,r,show y.1 = q.1+1 by omega,fit,z⟩

def syntaxOf (p : A → ℕ) (b : ℕ) : ℕ → ℕ → ℕ → Term A :=
  Nat.rec (fun _ _ => emptyTerm A) fun _ rec h d =>
    Nat.casesOn h (emptyTerm A) fun h' =>
      Nat.casesOn d (emptyTerm A) fun d' =>
        if d' < b then emptyTerm A else
        if d' % 2 = 1 ∨ h' % 2 = 0 then repeatTerm p (rec (subH h' d') (subD d')) h' d'
        else .count (alternatives p (rec h' (d'+1)) (rec (h'+1) d') h' b)

theorem syntaxOf_zero_l (p : A → ℕ) (b h d : ℕ) : syntaxOf p b 0 h d = emptyTerm A := rfl
theorem syntaxOf_zero_m (p : A → ℕ) (b k d : ℕ) : syntaxOf p b (k+1) 0 d = emptyTerm A := rfl
theorem syntaxOf_zero_r (p : A → ℕ) (b k h : ℕ) : syntaxOf p b (k+1) (h+1) 0 = emptyTerm A := rfl
theorem syntaxOf_step (p : A → ℕ) (b k h d : ℕ) :
    syntaxOf p b (k+1) (h+1) (d+1) =
      (if d < b then emptyTerm A else
       if d % 2 = 1 ∨ h % 2 = 0 then repeatTerm p (syntaxOf p b k (subH h d) (subD d)) h d
       else .count (alternatives p (syntaxOf p b k h (d+1)) (syntaxOf p b k (h+1) d) h b)) := rfl

def Parsed (p : A → ℕ) (M : Machine) (T : Term A) (D : ℕ) :=
  Formed T ∧ (∀ m, output T m = 0 ∨ output T m < D) ∧ Nonempty (Interprets p M T)

theorem empty_parsed (p : A → ℕ) (D : ℕ) : Parsed p dead (emptyTerm A) D :=
  ⟨trivial,fun _ => Or.inl rfl,⟨dead_interpreter p⟩⟩

theorem repeat_parsed (h d : ℕ) (s : Parsed p M T (subD d)) :
    Parsed p (loop M h d) (repeatTerm p T h d) (d+1) := by
  have dom : ∀ m, output (.count T) m ≤ d := by
    intro m
    have z := s.2.1 m.2
    change output T m.2 ≤ d
    unfold subD at z
    split at z <;> omega
  refine ⟨⟨s.1,dom,fun _ => ⟨T,rfl⟩⟩,?_,⟨loop_interpreter h d s.2.2.some⟩⟩
  intro m
  change Option (Offer (.count T)) at m
  cases m with
  | none => exact Or.inr (Nat.lt_succ_self _)
  | some u => exact Or.inr (Nat.lt_succ_of_le (dom u))

theorem fork_parsed (mc : Correct M h b (d+1)) (nc : Correct N (h+1) b d) (le : b ≤ d)
    (s : Parsed p M T (d+1)) (t : Parsed p N U d) :
    Parsed p (fork M N h b d) (.count (alternatives p T U h b)) (d+1) := by
  refine ⟨⟨s.1,t.1,trivial⟩,?_,⟨fork_interpreter mc nc s.2.2.some t.2.2.some⟩⟩
  intro m
  change Bool × Sum (Offer T) (Sum (Offer U) Unit) at m
  rcases m with ⟨_,l|r|_⟩
  · exact s.2.1 l
  · exact (t.2.1 r).imp_right (fun e => e.trans (Nat.lt_succ_self _))
  · exact Or.inr (Nat.lt_succ_of_le le)

theorem syntax_parsed (p : A → ℕ) (b k H D : ℕ) (enough : H+D ≤ k) :
    Parsed p (build b k H D) (syntaxOf p b k H D) D := by
  induction k generalizing H D with
  | zero => rw [build,syntaxOf_zero_l]; exact empty_parsed _ _
  | succ k ih =>
    cases H with
    | zero => rw [build,syntaxOf_zero_m]; exact empty_parsed _ _
    | succ h =>
      cases D with
      | zero => rw [build,syntaxOf_zero_r]; exact empty_parsed _ _
      | succ d =>
        rw [build,syntaxOf_step]
        split
        · exact empty_parsed _ _
        split
        · apply repeat_parsed
          apply ih
          unfold subD subH
          split <;> omega
        · exact fork_parsed (build_correct _ _ _ _ (by omega)) (build_correct _ _ _ _ (by omega))
            (by omega) (ih _ _ (by omega)) (ih _ _ (by omega))

def monitorTerm (p : A → ℕ) (h b d : ℕ) := syntaxOf p b (h+1+(d+1)) (h+1) (d+1)

theorem monitor_parsed (p : A → ℕ) (h b d : ℕ) :
    Formed (monitorTerm p h b d) ∧ Nonempty (Interprets p (monitor h b d) (monitorTerm p h b d)) :=
  let z := syntax_parsed p b (h+1+(d+1)) (h+1) (d+1) le_rfl
  ⟨z.1,z.2.2⟩

theorem finite_offers (T : Term A) : Finite (Offer T) := by
  induction T with
  | leaf => exact inferInstanceAs (Finite Unit)
  | sum _ _ l r => rw [Offer]; infer_instance
  | count _ ih => rw [Offer]; infer_instance
  | restart _ _ _ ih => rw [Offer]; infer_instance

end Parity
