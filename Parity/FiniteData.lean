module
public import Parity.Acceptance
public import Parity.Solve

@[expose] public section
namespace Parity

-- A finite list of transition rows, with arbitrary repetitions and missing rows.
structure TreeCode (d s q m h : ℕ) where
  root : Fin q
  priority : Fin q → Fin h
  source : Fin m → Fin q
  symbol : Fin m → Fin s
  sons : Fin m → Fin d → Fin q

variable {d s q m h : ℕ} (C : TreeCode d s q m h)

def interpretCode : TreeAut (Fin d) (Fin s) (Fin q) where
  start := C.root
  color z := (C.priority z).val
  edge z a t := ∃ i, C.source i = z ∧ C.symbol i = a ∧ C.sons i = t

def searchGame : Contest (Fin q) (Fin m) (Fin d) where
  legal z i := C.source i = z
  next _ i j := C.sons i j
  color i := (C.priority (C.source i)).val
  result _ _ _ := none

def searchMenu : Menu (searchGame C) where
  actions := List.finRange m
  replies := List.finRange d
  enabled z i := C.source i == z
  actions_all _ := by simp
  replies_all _ := by simp
  spec _ _ := beq_iff_eq

theorem search_limit : GameCeiling (searchGame C) h :=
  fun _ i _ _ => (C.priority (C.source i)).isLt

def nonemptyTree := solveParity h (searchGame C) (searchMenu C) C.root

theorem search_run (ok : CanForce (searchGame C) true C.root) :
    ∃ t, Lang (interpretCode C) t := by
  obtain ⟨F,i,init⟩ := ok
  have chooseRow : ∀ z, ∃ a, C.source a = F.atPos z ∧
      ∀ j, ∃ y, F.edge z a j y ∧ F.atPos y = C.sons a j := by
    intro z
    obtain ⟨a,l,v⟩ := F.act z
    exact ⟨a,l,fun j => ((v j).resolve_left (fun h => by cases h)).2⟩
  choose a src paths using chooseRow
  choose next edge pos using paths
  let z : List (Fin d) → F.Z := fun v => List.rec (motive := fun _ => F.Z)
    i (fun j _ w => next w j) v
  refine ⟨C.symbol ∘ a ∘ z,F.atPos ∘ z,⟨init,fun v => ⟨a (z v),src _,rfl,
    funext fun j => (pos (z v) j).symm⟩⟩,?_⟩
  intro u br
  choose j child using br.2
  have path : ∀ n, F.edge (z (u n)) (a (z (u n))) (j n) (z (u (n+1))) := by
    intro n
    rw [child]
    exact edge _ _
  have win := (F.forever (z ∘ u) (a ∘ z ∘ u) j path).mpr rfl
  change Wins (fun j => (C.priority (C.source (a (z (u j))))).val) at win
  simp only [src] at win
  exact win

theorem run_search (ok : ∃ t, Lang (interpretCode C) t) :
    CanForce (searchGame C) true C.root := by
  obtain ⟨t,r,⟨init,steps⟩,win⟩ := ok
  change ∀ v, ∃ i, C.source i = r v ∧ C.symbol i = t v ∧ C.sons i = fun j => r (j::v) at steps
  choose a src _label child using steps
  let e := fun v i j w => i = a v ∧ w = j::v
  refine ⟨⟨List (Fin d),r,e,?_,?_⟩,[],init⟩
  · intro v
    exact ⟨a v,src _,fun j => Or.inr ⟨rfl,j::v,⟨rfl,rfl⟩,(congrFun (child v) j).symm⟩⟩
  · intro v i j path
    have chain : Chain v := fun n => ⟨j n,(path n).2⟩
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    have eq : ∀ n, i n = a (v n) := fun n => (path n).1
    have h := chain_win win chain
    change Wins (fun n => (C.priority (C.source (i n))).val)
    simp only [eq,src]
    exact h

theorem nonempty_iff : nonemptyTree C = true ↔ ∃ t, Lang (interpretCode C) t :=
  (solve_iff (search_limit C) (searchMenu C) C.root).trans ⟨search_run C,run_search C⟩

def emptyCode (d s b : ℕ) : TreeCode d s 1 0 (b+1) where
  root := 0
  priority _ := ⟨b,Nat.lt_succ_self _⟩
  source := Fin.elim0
  symbol := Fin.elim0
  sons := Fin.elim0

theorem empty_code_spec (d s b : ℕ) :
    Uses (interpretCode (emptyCode d s b)) b b ∧
    ∀ t, ¬ Lang (interpretCode (emptyCode d s b)) t := by
  refine ⟨fun _ => ⟨le_rfl,le_rfl⟩,?_⟩
  rintro t ⟨_,⟨_,steps⟩,_⟩
  obtain ⟨i,_⟩ := steps []
  exact Fin.elim0 i

theorem odd_singleton_empty {D S Q : Type} [Nonempty D] {A : TreeAut D S Q} {b : ℕ}
    (odd : b % 2 = 1) (uses : Uses A b b) (t : List D → S) : ¬ Lang A t := by
  rintro ⟨r,_,win⟩
  let v : ℕ → D := fun _ => Classical.arbitrary D
  obtain ⟨j,e,p⟩ := win _ (nodes_branch v)
  have bpeak : Peak (fun i => A.color (r (nodes v i))) b :=
    ⟨⟨0,fun _ _ => (uses _).2⟩,fun i => ⟨i,le_rfl,le_antisymm (uses _).2 (uses _).1⟩⟩
  have := peak_unique bpeak p
  omega

-- This branch of the index problem includes a finite witness on success.
def oddIndex (b : ℕ) : Option (TreeCode d s 1 0 (b+1)) :=
  if nonemptyTree C then none else some (emptyCode d s b)

theorem odd_index_spec [NeZero d] (b : ℕ) (odd : b % 2 = 1) :
    ((oddIndex C b).isSome = true ↔ Feasible (Lang (interpretCode C)) b b) ∧
    ∀ W, oddIndex C b = some W →
      Uses (interpretCode W) b b ∧ Lang (interpretCode W) = Lang (interpretCode C) := by
  have witness : ∀ W, oddIndex C b = some W →
      Uses (interpretCode W) b b ∧ Lang (interpretCode W) = Lang (interpretCode C) := by
    intro W eq
    unfold oddIndex at eq
    split at eq
    · cases eq
    · rename_i no
      cases eq
      refine ⟨(empty_code_spec ..).1,funext fun t => propext ⟨fun p =>
        False.elim ((empty_code_spec ..).2 t p),fun p => ?_⟩⟩
      exact False.elim (no ((nonempty_iff C).mpr ⟨t,p⟩))
  refine ⟨⟨?_,?_⟩,witness⟩
  · intro yes
    cases e : oddIndex C b with
    | none => rw [e] at yes; cases yes
    | some W => exact ⟨Fin 1,inferInstance,interpretCode W,witness W e⟩
  · rintro ⟨R,_,B,uses,eq⟩
    unfold oddIndex
    split
    · rename_i nonempty
      obtain ⟨t,ok⟩ := (nonempty_iff C).mp nonempty
      rw [← eq] at ok
      exact False.elim (odd_singleton_empty odd uses t ok)
    · rfl

end Parity
