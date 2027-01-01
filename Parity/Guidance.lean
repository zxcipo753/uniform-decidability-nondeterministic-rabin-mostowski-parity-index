module
public import Parity.Dual

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S R Q : Type} {r h : ℕ}

abbrev Joint (D S R Q : Type) := (R × Q) × S × (D → R) × (D → Q)

def together (B : TreeAut D S R) (G : TreeAut D S Q) : Board (R × Q) (Joint D S R Q) D where
  start := (B.start,G.start)
  legal x a := a.1 = x ∧ B.edge x.1 a.2.1 a.2.2.1 ∧ G.edge x.2 a.2.1 a.2.2.2
  next _ a d := (a.2.2.1 d,a.2.2.2 d)

def eitherReject (B : TreeAut D S R) (G : TreeAut D S Q) : Pairs (Joint D S R Q) ℕ :=
  reject (fun a => B.color a.1.1) (fun a => G.color a.1.2)

theorem joint_iff {B : TreeAut D S R} {G : TreeAut D S Q} (b : ∀ u, B.color u ≤ h)
    (g : ∀ q, G.color q ≤ h) :
    Branching (together B G) (fun a => ¬ FairPairs (eitherReject B G) (tests h) a) ↔
    ∃ t, Lang B t ∧ Lang G t := by
  let p := fun a : Joint D S R Q => B.color a.1.1
  let q := fun a : Joint D S R Q => G.color a.1.2
  have eq : ∀ a, (¬ FairPairs (eitherReject B G) (tests h) a) ↔ Wins (p ∘ a) ∧ Wins (q ∘ a) :=
    fun a => (not_congr (reject_iff (u := p) (v := q) (a := a) (fun _ => b _)
      (fun _ => g _))).trans not_not
  constructor
  · rintro ⟨x,a,start,step,win⟩
    have e : ∀ v, (a v).1 = x v := fun v => (step v).1.1
    have child : ∀ v d, x (d::v) = ((a v).2.2.1 d,(a v).2.2.2 d) :=
      fun v d => (step v).2 d
    refine ⟨fun v => (a v).2.1,
      ⟨fun v => (x v).1,⟨congrArg Prod.fst start,fun v => ?_⟩,fun u br => ?_⟩,
      ⟨fun v => (x v).2,⟨congrArg Prod.snd start,fun v => ?_⟩,fun u br => ?_⟩⟩
    · simp only [child]; exact (step v).1.2.1
    · simpa only [Function.comp_def,p,e] using ((eq _).mp (win _ br)).1
    · simp only [child]; exact (step v).1.2.2
    · simpa only [Function.comp_def,q,e] using ((eq _).mp (win _ br)).2
  · rintro ⟨t,⟨y,run,w⟩,z,rg,v⟩
    exact ⟨fun x => (y x,z x),fun x => ((y x,z x),t x,fun d => y (d::x),fun d => z (d::x)),
      Prod.ext run.1 rg.1,fun x => ⟨⟨rfl,run.2 x,rg.2 x⟩,fun _ => rfl⟩,
      fun u br => (eq _).mpr ⟨w _ br,v _ br⟩⟩

theorem finite_ceiling {T : Type} [Finite T] (c : T → ℕ) : ∃ h, ∀ x, c x ≤ h := by
  classical
  let := Fintype.ofFinite T
  exact ⟨Finset.univ.sup c,fun x => Finset.le_sup (Finset.mem_univ x)⟩

variable [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Q] [DecidableEq Q]
  (G : Program D S Q r)

theorem dual_guidable : Guidable (dual G).aut := by
  intro R fin B incl
  obtain ⟨n,bd⟩ := finite_ceiling B.color
  let h := max n r
  have b : ∀ u, B.color u ≤ h := fun u => (bd u).trans (le_max_left ..)
  have g : ∀ q, G.aut.color q ≤ h := fun q => (G.bound q).le.trans (le_max_right ..)
  have no : ¬ Branching (together B G.aut)
      (fun a => ¬ FairPairs (eitherReject B G.aut) (tests h) a) := by
    intro z
    obtain ⟨t,l,m⟩ := (joint_iff b g).mp z
    exact (dual_iff G t).mp (incl t l) m
  obtain ⟨f,ref⟩ := rabin_response _ no
  let sel := fun (u : R) (a : S) (v : D → R) (q : Q) (l : D → Q) =>
    f (u,q) ((u,q),a,v,l)
  refine ⟨fun x u a v => send G x a (sel u a v),?_⟩
  intro t x y run win start guided
  let next := fun z d => y (d::z)
  let F := fun z => sel (y z) (t z) (next z)
  have emit : Emits G x t F := ⟨start,guided⟩
  refine ⟨⟨start,fun z => ⟨F z,funext (guided z)⟩⟩,(sent_iff G emit).mpr ?_⟩
  intro u br q v d ini leg path
  let a := fun i => ((y (u i),q i),t (u i),next (u i),v i)
  have forced := ref (fun i => (y (u i),q i)) a
    (Prod.ext ((congrArg y br.1).trans run.1) ini) (fun i => by
      obtain ⟨e,dir,s,k⟩ := leg i
      refine ⟨⟨rfl,run.2 _,e⟩,?_⟩
      change (y (u (i+1)),q (i+1)) =
        (next (u i) (F (u i) (q i) (v i)),v i (F (u i) (q i) (v i)))
      rw [dir,k,s])
  exact (reject_iff (a := a) (h := h) (u := fun a : Joint D S R Q => B.color a.1.1)
    (v := fun a : Joint D S R Q => G.aut.color a.1.2) (fun _ => b _) (fun _ => g _)).mp forced ⟨win _ br,path⟩

theorem presentation :
    Guidable (dual (dual G)).aut ∧ Lang (dual (dual G)).aut = Lang G.aut := by
  refine ⟨dual_guidable _,funext fun t => propext ?_⟩
  rw [dual_iff,dual_iff,not_not]

end Pipeline
end Parity
