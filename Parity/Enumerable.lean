module
public import Parity.Banks

@[expose] public section
namespace Parity
namespace Pipeline

variable {A : Type}

structure EnumData (X : Type) where
  items : Fintype X
  equal : DecidableEq X

def enumeration (X : Type) [Fintype X] [DecidableEq X] : EnumData X := ⟨inferInstance,inferInstance⟩

def pairData {X Y : Type} (x : EnumData X) (y : EnumData Y) : EnumData (X × Y) :=
  let _ := x.items
  let _ := y.items
  let _ := x.equal
  let _ := y.equal
  enumeration _

def sumData {X Y : Type} (x : EnumData X) (y : EnumData Y) : EnumData (X ⊕ Y) :=
  let _ := x.items
  let _ := y.items
  let _ := x.equal
  let _ := y.equal
  enumeration _

def optionData {X : Type} (x : EnumData X) : EnumData (Option X) :=
  let _ := x.items
  let _ := x.equal
  enumeration _

def registersData : (T : Term A) → EnumData (CellsOf T) :=
  termRec (C := fun T => EnumData (CellsOf T)) (fun _ _ => enumeration Empty)
    (fun _ _ a b => sumData a b) (fun _ a => optionData a) (fun _ _ _ a => a)

def stateData : (T : Term A) → EnumData (States T) :=
  termRec (C := fun T => EnumData (States T)) (fun _ _ => enumeration Bool)
    (fun _ _ a b => pairData (enumeration (Option Bool)) (pairData a b))
    (fun _ a => a) (fun _ _ _ a => a)

def offerData : (T : Term A) → EnumData (Offer T) :=
  termRec (C := fun T => EnumData (Offer T)) (fun _ _ => enumeration Unit)
    (fun _ _ a b => sumData a b) (fun _ a => pairData (enumeration Bool) a)
    (fun _ _ _ a => optionData a)

structure Pointed (X : Type) extends EnumData X where
  pick : X

def points {X Y : Type} (x : Pointed X) (y : Pointed Y) : Pointed (X × Y) :=
  ⟨pairData x.toEnumData y.toEnumData,(x.pick,y.pick)⟩

def pointedCells {X : Type} (x : Pointed X) : (w : ℕ) → Pointed (Cells X w) :=
  Nat.rec (motive := fun w => Pointed (Cells X w)) ⟨enumeration Unit,()⟩
    (fun _ rec => points ⟨enumeration (Fin 6),⟨0,Nat.zero_lt_succ 5⟩⟩ (points x rec))

def slotsData (w : ℕ) : (T : Term A) → Pointed (widthSlots w T) :=
  termRec (C := fun T => Pointed (widthSlots w T)) (fun _ _ => ⟨enumeration Unit,()⟩)
    (fun _ _ a b => points a b) (fun _ a => points ⟨enumeration Bool,false⟩ a)
    (fun _ e _ a => by
      rw [widthSlots_restart]
      split
      · exact pointedCells a w
      · exact a)

instance (T : Term A) : Fintype (CellsOf T) := (registersData T).items
instance (T : Term A) : DecidableEq (CellsOf T) := (registersData T).equal
instance (T : Term A) : Fintype (States T) := (stateData T).items
instance (T : Term A) : DecidableEq (States T) := (stateData T).equal
instance (T : Term A) : Fintype (Offer T) := (offerData T).items
instance (T : Term A) : DecidableEq (Offer T) := (offerData T).equal
instance (w : ℕ) (T : Term A) : Fintype (widthSlots w T) := (slotsData w T).items
instance (w : ℕ) (T : Term A) : DecidableEq (widthSlots w T) := (slotsData w T).equal

def GuardsOf : Term A → Type :=
  Term.rec.{2} (fun g _ => DecidablePred g) (fun _ _ a b => a × b) (fun _ a => a) (fun g _ _ a => DecidablePred g × a)

def allows (a : A) : (T : Term A) → GuardsOf T → (s : States T) → (m : Offer T) →
    Decidable (permits a T s m)
  | .leaf g _, h, s, _ => by
    change Decidable (s = false ∧ g a)
    exact @instDecidableAnd _ _ (Bool.decEq s false) (h a)
  | .sum T U, h, s, .inl l => by
    let _ := allows a T h.1 s.2.1 l
    change Decidable (s.1 ≠ some true ∧ permits a T s.2.1 l)
    infer_instance
  | .sum T U, h, s, .inr l => by
    let _ := allows a U h.2 s.2.2 l
    change Decidable (s.1 ≠ some false ∧ permits a U s.2.2 l)
    infer_instance
  | .count T, h, s, m => allows a T h (if m.1 then beginAt T else s) m.2
  | .restart _ _ _, h, _, none => h.1 a
  | .restart _ _ T, h, s, some l => allows a T h.2 s l

def programGuards (p : A → ℕ) (b : ℕ) : (k h d : ℕ) → GuardsOf (syntaxOf p b k h d) :=
  Nat.rec (motive := fun k => ∀ h d, GuardsOf (syntaxOf p b k h d)) (fun _ _ _ => isFalse id)
    fun k rec h d =>
      Nat.casesOn (motive := fun h => GuardsOf (syntaxOf p b (k+1) h d)) h (fun _ => isFalse id)
        fun h' =>
          Nat.casesOn (motive := fun d => GuardsOf (syntaxOf p b (k+1) (h'+1) d)) d (fun _ => isFalse id)
            fun d' => by
              rw [syntaxOf_step]
              split
              · exact fun _ => isFalse id
              split
              · refine ⟨?_,rec (subH h' d') (subD d')⟩
                intro a
                apply decidable_of_iff (p a ≤ h' ∧ (d'%2 = 1 ∨ d'%2 = 0 ∧ p a = h'))
                simp [fire]
              · exact ⟨rec h' (d'+1),rec (h'+1) d',fun _ => inferInstance⟩

def gameGuards {D S Q : Type} (G : TreeAut D S Q) (h b d : ℕ) : GuardsOf (gameTerm G h b d) :=
  programGuards (readColor G) b (h+1+(d+1)) (h+1) (d+1)

end Pipeline
end Parity
