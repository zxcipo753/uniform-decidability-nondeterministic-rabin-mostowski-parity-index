module
public import Parity.Determinize
public import Parity.Acceptance

@[expose] public section
namespace Parity
namespace Pipeline

structure Pairs (A I : Type) where
  green : I → A → Bool
  red : I → A → Bool

variable {A I Q D S : Type} (P : Pairs A I)

def Meets (w : ℕ → A) := ∃ i, Often (fun j => P.green i (w j) = true) ∧
  ∃ b, ∀ j ≥ b, P.red i (w j) = false

def mark (i : I) (a : A) : Fin 4 := if P.red i a then 3 else if P.green i a then 2 else 1

theorem mark_iff (i : I) (w : ℕ → A) :
    Wins (fun j => (mark P i (w j)).val) ↔ Often (fun j => P.green i (w j) = true) ∧
      ∃ b, ∀ j ≥ b, P.red i (w j) = false := by
  constructor
  · rintro ⟨h,even,⟨b,small⟩,often⟩
    have bound : h = 2 := by
      obtain ⟨j,_,e⟩ := often 0
      change (mark P i (w j)).val = h at e
      unfold mark at e
      split_ifs at e <;> omega
    refine ⟨fun t => ?_,b,fun j hj => ?_⟩
    · obtain ⟨j,le,e⟩ := often t
      refine ⟨j,le,?_⟩
      change (mark P i (w j)).val = h at e
      unfold mark at e
      split_ifs at e <;> first | assumption | omega
    · have e := small j hj
      cases v : P.red i (w j)
      · rfl
      · simp [mark,v] at e
        omega
  · rintro ⟨many,b,red⟩
    refine ⟨2,rfl,⟨b,fun j hj => ?_⟩,fun a => ?_⟩
    · change (mark P i (w j)).val ≤ 2
      simp only [mark,red j hj,Bool.false_eq_true,↓reduceIte]; split <;> omega
    · obtain ⟨j,hj,g⟩ := many (max a b)
      exact ⟨j,by omega,by simp [mark,red j (by omega),g]⟩

def pairChoices [DecidableEq I] : Choices A (Option I) 4 where
  init := none
  step q a t l :=
    match t with
    | none => false
    | some i => decide ((q = none ∨ q = some i) ∧ l = mark P i a)

theorem pairs_iff [DecidableEq I] (w : ℕ → A) :
    Admits (pairChoices P) w ↔ Meets P w := by
  constructor
  · rintro ⟨z,c,init,steps,win⟩
    have each : ∀ j, ∃ i, z (j+1) = some i ∧ (z j = none ∨ z j = some i) ∧
        c j = mark P i (w j) := by
      intro j
      have v := steps j
      cases e : z (j+1) with
      | none => simp [pairChoices,e] at v
      | some i => exact ⟨i,rfl,by simpa [pairChoices,e] using v⟩
    choose i eq parent label using each
    have same : ∀ j, i j = i 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have e := parent (j+1)
        simp [eq] at e
        exact e.symm.trans ih
    exact ⟨i 0,(mark_iff P (i 0) w).mp (by simpa only [label,same] using win)⟩
  · rintro ⟨i,h⟩
    refine ⟨prepend none (fun _ => some i),fun j => mark P i (w j),rfl,?_,(mark_iff P i w).mpr h⟩
    rintro (_|j) <;> simp [pairChoices,prepend]

def RabinLang (R : TreeAut D S Q) (F : Pairs Q I) (t : List D → S) :=
  ∃ y, Run R t y ∧ ∀ u, Branch u → Meets F (y ∘ u)

variable [Fintype I] [DecidableEq I]

def toParity (R : TreeAut D S Q) (F : Pairs Q I) :
    TreeAut D S (Q × Atlas (Option I) 4) :=
  let T := determinize (pairChoices F)
  { start := (R.start,T.init)
    color := fun q => (T.color q.2).val
    edge := fun q a f => R.edge q.1 a (fun d => (f d).1) ∧
      ∀ d, (f d).2 = T.step q.2 q.1 }

theorem rabin_conversion (R : TreeAut D S Q) (F : Pairs Q I) (t : List D → S) :
    Lang (toParity R F) t ↔ RabinLang R F t := by
  let T := determinize (pairChoices F)
  have read : ∀ (y : List D → Q) (v : List D → Atlas (Option I) 4),
      v [] = T.init → (∀ a d, v (d::a) = T.step (v a) (y a)) →
      (AllWin (fun a => (T.color (v a)).val) ↔ ∀ u, Branch u → Meets F (y ∘ u)) := by
    intro y v ini eq
    have path : ∀ u, Branch u → (Meets F (y ∘ u) ↔ Wins (fun j => (T.color (v (u j))).val)) := by
      intro u br
      rw [← pairs_iff,← determinize_iff]
      apply scans_iff T _ (v ∘ u)
      · simp [br.1,ini]
      · intro i
        obtain ⟨d,e⟩ := br.2 i
        simp [e,eq]
    exact ⟨fun h u br => (path u br).mpr (h _ br),fun h u br => (path u br).mp (h _ br)⟩
  constructor
  · rintro ⟨r,⟨a,b⟩,win⟩
    exact ⟨fun x => (r x).1,⟨congrArg Prod.fst a,fun x => (b x).1⟩,
      (read _ (fun x => (r x).2) (congrArg Prod.snd a) (fun x => (b x).2)).mp win⟩
  · rintro ⟨y,⟨a,b⟩,win⟩
    let v := fun x : List D => List.rec (motive := fun _ => Atlas (Option I) 4)
      T.init (fun _ u s => T.step s (y u)) x
    exact ⟨fun x => (y x,v x),⟨Prod.ext a rfl,fun x => ⟨b x,fun _ => rfl⟩⟩,
      (read y v rfl (fun _ _ => rfl)).mpr win⟩

end Pipeline
end Parity
