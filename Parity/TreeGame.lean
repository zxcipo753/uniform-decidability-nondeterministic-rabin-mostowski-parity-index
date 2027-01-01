module
public import Parity.Compile

@[expose] public section
namespace Parity
open scoped Classical

abbrev Action (D Q : Type) := Q × (D → Q)
variable {D S Q : Type} {A : TreeAut D S Q} {T : Term (Action D Q)} {n h b d : ℕ}
  {t : List D → S} {M : Machine}

def readColor (A : TreeAut D S Q) (a : Action D Q) := A.color a.1
def offered (r : List D → Q) (v : List D) : Action D Q := (r v,fun j => r (j::v))

def treeGame (A : TreeAut D S Q) (t : List D → S) : Arena (Place D Q) (Action D Q) D where
  offer x a := a.1 = x.2 ∧ A.edge x.2 (t x.1) a.2
  ok _ _ _ := True
  dest x a j := some (j::x.1,a.2 j)

theorem tree_layers (A : TreeAut D S Q) (t : List D → S) : Layered (treeGame A t) := by
  intro x a z y e
  cases e
  exact ⟨z,rfl⟩

def TreePlay (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (t : List D → S) :=
  ∃ (r : List D → Q) (q : List D → Memory T) (m : List D → Offer T),
    Run A t r ∧ q [] = fresh T ∧
    (∀ v, enabled n (offered r v) T (q v) (m v) ∧
      ∀ j, q (j::v) = advance T (q v) (m v)) ∧
    AllWin (output T ∘ m)

-- Dependent recursion supplies a single choice to all children of a node.
def propagate {X : List D → Type} (root : X [])
    (next : ∀ v, X v → ∀ j, X (j::v)) : ∀ v, X v
  | [] => root
  | j::v => next v (propagate root next v) j

theorem tree_names (c : Interprets (readColor A) M T) (ok : Carries A M n t) :
    TreePlay A T n t := by
  obtain ⟨r,x,o,run,start,steps,win⟩ := ok
  choose y s child using steps
  let X := fun v => {q // c.rel n (x v) q}
  let root : X [] := ⟨fresh T,by rw [start]; exact c.start n⟩
  have each : ∀ v (z : X v), ∃ m, enabled n (offered r v) T z.val m ∧ output T m = o v ∧
      c.rel n (y v) (advance T z.val m) :=
    fun v z => c.name (a := offered r v) z.property (s v)
  choose move leg using each
  let next : ∀ v, X v → ∀ j, X (j::v) := fun v z j =>
    ⟨advance T z.val (move v z),by rw [child]; exact (leg v z).2.2⟩
  let state := propagate root next
  refine ⟨r,fun v => (state v).val,fun v => move v (state v),run,rfl,
    fun v => ⟨(leg _ _).1,fun _ => rfl⟩,fun u br => ?_⟩
  simp only [Function.comp_apply,fun v => (leg v (state v)).2.1]
  exact win u br

theorem names_tree (c : Interprets (readColor A) M T) (ok : TreePlay A T n t) :
    Carries A M n t := by
  obtain ⟨r,q,m,run,start,steps,win⟩ := ok
  let X := fun v => {x // c.rel n x (q v)}
  let root : X [] := ⟨M.init,by rw [start]; exact c.start n⟩
  have each : ∀ v (z : X v), ∃ y, M.move n none z.val (A.color (r v)) (output T (m v)) y ∧
      c.rel n y (advance T (q v) (m v)) := fun v z => c.perform z.property (steps v).1
  choose y leg using each
  let next : ∀ v, X v → ∀ j, X (j::v) := fun v z j =>
    ⟨y v z,by rw [(steps v).2]; exact (leg v z).2⟩
  let state := propagate root next
  exact ⟨r,fun v => (state v).val,output T ∘ m,run,rfl,fun v =>
    ⟨y v (state v),(leg v (state v)).1,fun _ => rfl⟩,win⟩

def gameTerm (A : TreeAut D S Q) := monitorTerm (readColor A)

theorem tree_game_iff (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) (n : ℕ) (t : List D → S) :
    Lang (approx A h bd n) t ↔ TreePlay A (gameTerm A h b d) n t := by
  let c := (monitor_parsed (readColor A) h b d).2.some
  exact (approx_iff ..).trans ⟨tree_names c,names_tree c⟩

end Parity
