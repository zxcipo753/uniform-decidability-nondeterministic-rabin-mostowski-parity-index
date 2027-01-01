module
public import Parity.Representative

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {Z A X : Type} {S : Finset ℕ} {P : Pairs A ℕ} {E : Z → A → Z → Prop}

theorem empty_graph (safe : SafeGraph P ∅ E) (x : Z → X) :
    ∃ f : Z → Z, Conforms x f ∧ SafeGraph P ∅ (fun z => E (f z)) := by
  let F := fun z y b => b = true ∧ ∃ a, E z a y
  have wf : WellFounded (desc F) := by
    apply restart_wf
    intro z b path _
    choose a h using fun i => (path i).2
    obtain ⟨i,m,_⟩ := safe z a h
    exact Finset.notMem_empty i m
  obtain ⟨d,dec⟩ := restart_height F wf
  obtain ⟨f,ok,le⟩ := choose_minimum x d
  refine ⟨f,ok,fun z a path => ?_⟩
  have drop : ∀ i, d (z (i+1)) < d (z i) := fun i =>
    ((dec _ _ true ⟨rfl,_,path i⟩).2 rfl).trans_le (le _)
  obtain ⟨b,h⟩ := settles (d ∘ z) (fun i => (drop i).le)
  exact False.elim ((drop b).ne (h _ (Nat.le_succ _)))

theorem shift_pairs {a : ℕ → A} {b : ℕ} {i : ℕ}
    (h : FairPairs P (S.erase i) (fun n => a (b+n))) : FairPairs P S a := by
  obtain ⟨u,m,o,k,t⟩ := h
  refine ⟨u,(Finset.mem_erase.mp m).2,fun j => ?_,b+k,fun j le => ?_⟩
  · obtain ⟨n,l,e⟩ := o j
    exact ⟨b+n,by omega,e⟩
  · simpa [Nat.add_sub_of_le (by omega : b ≤ j)] using t (j-b) (by omega)

-- At each ordinary position use one representative of the strategy memory.
-- Ties in its minimum rank are resolved recursively after deleting the
-- current pair. This works even if the original graph has infinitely many vertices.
theorem rabin_positional (safe : SafeGraph P S E) (x : Z → X) :
    ∃ f : Z → Z, Conforms x f ∧ SafeGraph P S (fun z => E (f z)) := by
  induction S using Finset.strongInductionOn generalizing E X with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact empty_graph safe x
    obtain ⟨d,g,B,ok,eq,best,mem,step⟩ := progress safe ne x
    let j := fun z => (ofLex (d z)).2
    let tag := fun z => (x z,decide (B z))
    let F := fun i z a y => E z a y ∧ P.green i a = false
    have sub : ∀ i : ↥S, ∃ f : Z → Z, Conforms tag f ∧
        SafeGraph P (S.erase i.val) (fun z => F i.val (f z)) := by
      intro i
      apply ih _ (Finset.erase_ssubset i.property)
      intro z a path
      obtain ⟨v,m,o,k⟩ := safe z a (fun t => (path t).1)
      have diff : v ≠ i.val := by
        rintro rfl
        obtain ⟨t,_,e⟩ := o 0
        exact Bool.noConfusion ((path t).2.symm.trans e)
      exact ⟨v,Finset.mem_erase.mpr ⟨diff,m⟩,o,k⟩
    choose f con win using sub
    let idAt := fun z => (⟨j z,mem z⟩ : ↥S)
    let act := fun z => f (idAt z) (g z)
    have rep : ∀ z, x (act z) = x z ∧ B (act z) := by
      intro z
      have h := (con (idAt z)).1 (g z)
      exact ⟨(congrArg Prod.fst h).trans (ok.1 z),of_decide_eq_true
        ((congrArg Prod.snd h).trans (decide_eq_true (best z)))⟩
    have key : ∀ z, d (act z) = d z := fun z => eq _ _ (rep z).1
    refine ⟨act,⟨fun z => (rep z).1,?_⟩,?_⟩
    · intro v w e
      have same : idAt v = idAt w := Subtype.ext (congrArg (fun t : Level => (ofLex t).2) (eq v w e))
      unfold act
      rw [same,ok.2 _ _ e]
    intro z a path
    have prog := fun i => step _ _ _ (rep (z i)).2 (path i)
    obtain ⟨b,h⟩ := settles (d ∘ z) (fun i => (prog i).1.trans_eq (key _))
    let idx := idAt (z b)
    have tail : ∀ i ≥ b, B (z (i+1)) ∧ P.red idx.val (a i) = false ∧ idAt (z i) = idx := by
      intro i le
      have e : d (act (z i)) = d (z b) := (key _).trans (h i le)
      have r := (prog i).2 ((h (i+1) (by omega)).trans e.symm)
      rw [e] at r
      exact ⟨r.1,r.2,Subtype.ext (congrArg (fun t : Level => (ofLex t).2) (h i le))⟩
    by_cases o : Often (fun i => P.green idx.val (a i) = true)
    · exact ⟨idx,idx.property,o,b,fun i l => (tail i l).2.1⟩
    obtain ⟨k,hk⟩ := no_often o
    let t := b+k+1
    apply shift_pairs (b := t) (i := idx.val)
    apply win idx (fun i => z (t+i))
    intro i
    have before : B (z (t+i)) := by
      rw [show t+i=b+k+i+1 by unfold t; omega]
      exact (tail _ (by omega)).1
    have id : f idx (z (t+i)) = act (z (t+i)) := by
      unfold act
      rw [(tail _ (by unfold t; omega : t+i ≥ b)).2.2]
      apply (con idx).2
      simp [tag,before,ok.1,best]
    exact ⟨by rw [id]; exact path _,Bool.eq_false_iff.mpr (hk _ (by unfold t; omega))⟩

end Pipeline
end Parity
