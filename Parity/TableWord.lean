module
public import Parity.Enumerable
public import Parity.Either
public import Parity.Dual

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S Q K : Type} {r n b : ℕ}

abbrev News (D S Q K : Type) (T : Term (Action D Q)) :=
  S × (D → Q) × Answers D Q K (Offer T)
abbrev Agent (Q K : Type) {D : Type} (T : Term (Action D Q)) :=
  Q × K × MainState T
abbrev Registers {Q D : Type} (T : Term (Action D Q)) := CellsOf T × Bool

variable [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q] [DecidableEq K]
  (G : Program D S Q r) {T : Term (Action D Q)} (g : GuardsOf T)

def permitted (g : GuardsOf T) (a : Action D Q) (s : States T) (m : Offer T) :=
  @decide (permits a T s m) (allows a T g s m)

def tableWord (g : GuardsOf T) (b : ℕ) (a : News D S Q K T) (d : D) :
    B (Agent Q K T) (Registers T) b :=
  ⟨fun u v l => decide (∃ (t : D → Q) (m : Offer T),
    G.test u.1 a.1 t = true ∧ permitted g (u.1,t) u.2.2.1 m = true ∧
    a.2.2 u.1 u.2.1 t m = (d,v.2.1) ∧ v.1 = t d ∧ v.2.2 = runStep T u.2.2 m ∧
    l.1.val = output T m + 1 ∧ l.2 = emitOps T u.2.2 m)⟩

theorem table_spec (a : News D S Q K T) (d : D) (u v : Agent Q K T) (l : Label (Registers T) b) :
    (tableWord G g b a d).cell u v l = true ↔ ∃ (t : D → Q) (m : Offer T),
    G.aut.edge u.1 a.1 t ∧ permits (u.1,t) T u.2.2.1 m ∧
    a.2.2 u.1 u.2.1 t m = (d,v.2.1) ∧ v.1 = t d ∧ v.2.2 = runStep T u.2.2 m ∧
    l.1.val = output T m + 1 ∧ l.2 = emitOps T u.2.2 m := by
  have e : ∀ a s m, permitted g a s m = true ↔ permits a T s m :=
    fun a s m => @decide_eq_true_iff _ (allows a T g s m)
  simp only [tableWord]
  rw [decide_eq_true_eq]
  simp only [e,G.correct]

variable (k : K) (a : List D → News D S Q K T) (δ : ℕ → D)

def heard (a : List D → News D S Q K T) (δ : ℕ → D) (i : ℕ) := a (nodes δ i)

def tableList (g : GuardsOf T) (b : ℕ) (a : List D → News D S Q K T) (δ : ℕ → D) :=
  fun i => tableWord G g b (heard a δ i) (δ i)

theorem table_iff (bound : ∀ m, output T m < b) :
    AcceptsAt (unpack ∘ tableList G g b a δ) (G.aut.start,k,boot T) n ↔
    Follows G.aut T n k (fun x => (a x).1) (fun x => (a x).2.2) (nodes δ) := by
  constructor
  · rintro ⟨z,l,init,path,win⟩
    let q := fun j => (z j).1.1
    let h := fun j => (z j).1.2.1
    let s := fun j => (z j).1.2.2
    have legal := fun j => (table_spec G g (b := b) (heard a δ j) (δ j)
      (z j).1 (z (j+1)).1 (l j)).mp (path j).2.1
    choose t m edge leg ans dst step color op using legal
    have qe : q 0 = G.aut.start := by simp [q,init]
    have he : h 0 = k := by simp [h,init]
    let u := fun j => (q j,t j)
    have run : Executes T n u m := by
      refine ⟨s,fun j => (z j).2,by simp [s,init],congrArg Prod.snd init,fun j =>
        ⟨(path j).1,leg j,step j,?_⟩⟩
      have e := (path j).2.2
      unfold updateAll at e
      rw [op] at e
      exact e
    obtain ⟨v,f,ok⟩ := (counters_exact T n u m).mp run
    refine ⟨q,h,v,m,qe,he,f,?_,fun j =>
      ⟨t j,δ j,edge j,(ok j).1,ans j,rfl,dst j,(ok j).2⟩⟩
    simpa only [Function.comp_def,color,Nat.add_sub_cancel] using win
  · rintro ⟨q,h,v,m,qe,he,f,win,path⟩
    choose t d edge legal ans dir state next using path
    have same : ∀ i, d i = δ i := fun i => (List.cons.inj (dir i)).1.symm
    let u := fun j => (q j,t j)
    obtain ⟨s,z,ini,zero,steps⟩ := (counters_exact T n u m).mpr
      ⟨v,f,fun j => ⟨legal j,next j⟩⟩
    let l : ℕ → Label (Registers T) b :=
      fun j => (⟨_,Nat.succ_lt_succ (bound (m j))⟩,emitOps T (s j) (m j))
    refine ⟨fun j => ((q j,h j,s j),z j),l,Prod.ext (Prod.ext qe (Prod.ext he ini)) zero,
      fun j => ⟨(steps j).1,?_,(steps j).2.2.2⟩,win⟩
    apply (table_spec G g (b := b) (heard a δ j) (δ j) _ _ _).mpr
    exact ⟨t j,m j,edge j,(steps j).2.1,by rw [← same]; exact ans j,
      by rw [← same]; exact state j,(steps j).2.2.1,rfl,rfl⟩

end Pipeline
end Parity
