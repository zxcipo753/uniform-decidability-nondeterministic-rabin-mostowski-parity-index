module
public import Parity.Response

@[expose] public section
namespace Parity
namespace Pipeline

open scoped Classical

variable {A D S Q R : Type}

def reject (u v : A → ℕ) : Pairs A ℕ :=
  let c := fun i a => if i%2 = 0 then u a else v a
  ⟨fun i a => decide (c i a = i/2 ∧ (i/2)%2 = 1),fun i a => decide (i/2 < c i a)⟩

def tests (h : ℕ) := Finset.range (2*(h+1))

theorem odd_peak {a : ℕ → ℕ} {h : ℕ} (bd : ∀ i, a i ≤ h) (lose : ¬ Wins a) :
    ∃ k, k ≤ h ∧ k%2 = 1 ∧ Peak a k := by
  obtain ⟨k,e⟩ := bounded_peak a bd
  obtain ⟨j,_,eq⟩ := e.2 0
  exact ⟨k,eq ▸ bd j,by have : k%2 ≠ 0 := fun z => lose ⟨_,z,e⟩; omega,e⟩

theorem reject_iff {u v : A → ℕ} {h : ℕ} {a : ℕ → A}
    (hu : ∀ i, u (a i) ≤ h) (hv : ∀ i, v (a i) ≤ h) :
    FairPairs (reject u v) (tests h) a ↔ ¬ (Wins (u ∘ a) ∧ Wins (v ∘ a)) := by
  let c := fun (b : ℕ) => if b%2 = 0 then u else v
  have code : ∀ b, (Often (fun j => (reject u v).green b (a j) = true) ∧
      ∃ t, ∀ j ≥ t, (reject u v).red b (a j) = false) ↔
      (b/2)%2 = 1 ∧ Peak (c b ∘ a) (b/2) := by
    intro b
    simp only [reject,c,Function.comp_def,decide_eq_true_eq,decide_eq_false_iff_not,not_lt,Peak,Often]
    split
    all_goals
      constructor
      · rintro ⟨o,t⟩
        obtain ⟨_,_,_,e⟩ := o 0
        exact ⟨e,t,fun i => by obtain ⟨k,m,f,_⟩ := o i; exact ⟨k,m,f⟩⟩
      · rintro ⟨e,t,o⟩
        exact ⟨fun i => by obtain ⟨k,m,f⟩ := o i; exact ⟨k,m,f,e⟩,t⟩
  constructor
  · rintro ⟨b,_,r⟩ ⟨w,z⟩
    obtain ⟨odd,p⟩ := (code b).mp r
    have win : Wins (c b ∘ a) := by unfold c; split <;> assumption
    obtain ⟨k,even,t⟩ := win
    have := peak_unique p t
    omega
  · intro no
    by_cases g : Wins (u ∘ a)
    · obtain ⟨k,le,o,p⟩ := odd_peak (a := v ∘ a) hv (fun z => no ⟨g,z⟩)
      exact ⟨2*k+1,Finset.mem_range.mpr (by omega),(code _).mpr (by
        unfold c; rw [show (2*k+1)/2=k by omega,ite_eq_right (by omega)]; exact ⟨o,p⟩)⟩
    obtain ⟨k,le,o,p⟩ := odd_peak hu g
    exact ⟨2*k,Finset.mem_range.mpr (by omega),(code _).mpr (by
      unfold c; rw [show 2*k/2=k by omega,ite_eq_left (by omega)]; exact ⟨o,p⟩)⟩

abbrev Selector (D Q : Type) := Q → (D → Q) → D

def fixedBoard (B : TreeAut D S Q) (t : List D → S) : Board (List D × Q) (Action D Q) D where
  start := ([],B.start)
  legal x a := x.2 = a.1 ∧ B.edge x.2 (t x.1) a.2
  next x a d := (d::x.1,a.2 d)

def Excludes (B : TreeAut D S Q) (t : List D → S) (f : List D → Selector D Q) :=
  ∀ (u : ℕ → List D), Branch u → ∀ (q : ℕ → Q) (v : ℕ → D → Q) (d : ℕ → D),
    q 0 = B.start → (∀ i, B.edge (q i) (t (u i)) (v i) ∧ f (u i) (q i) (v i) = d i ∧
      q (i+1) = v i (d i) ∧ u (i+1) = d i :: u i) → ¬ Wins (B.color ∘ q)

theorem exclude_tree [Nonempty D] {B : TreeAut D S Q} {h : ℕ} {t : List D → S}
    (bd : ∀ q, B.color q ≤ h) (no : ¬ Lang B t) : ∃ f, Excludes B t f := by
  let c := fun a : Action D Q => B.color a.1
  have bad : ¬ Branching (fixedBoard B t) (fun a => ¬ FairPairs (reject c c) (tests h) a) := by
    rintro ⟨x,a,ini,leg,win⟩
    have node : ∀ v, (x v).1 = v := by
      intro v
      induction v with
      | nil => exact congrArg Prod.fst ini
      | cons d v ih => exact (congrArg Prod.fst ((leg v).2 d)).trans (congrArg (List.cons d) ih)
    have src : ∀ v, (x v).2 = (a v).1 := fun v => (leg v).1.1
    apply no
    refine ⟨fun v => (x v).2,⟨congrArg Prod.snd ini,fun v => ?_⟩,fun u br => ?_⟩
    · have child : (fun d => (x (d::v)).2) = (a v).2 :=
        funext fun d => congrArg Prod.snd ((leg v).2 d)
      rw [child]
      have e : B.edge (x v).2 (t (x v).1) (a v).2 := (leg v).1.2
      rwa [node] at e
    · simp only [Function.comp_apply,src]
      by_contra lose
      exact win u br ((reject_iff (fun _ => bd _) (fun _ => bd _)).mpr (fun w => lose w.1))
  obtain ⟨f,good⟩ := rabin_response (fixedBoard B t) bad
  refine ⟨fun v q a => f (v,q) (q,a),?_⟩
  intro u br q v d st step w
  apply (reject_iff (u := c) (v := c) (a := fun i => (q i,v i))
    (fun _ => bd _) (fun _ => bd _)).mp _ ⟨w,w⟩
  apply good (fun i => (u i,q i)) _ (Prod.ext br.1 st)
  intro i
  obtain ⟨e,r,s,k⟩ := step i
  exact ⟨⟨rfl,e⟩,Prod.ext (k.trans (by rw [← r]; rfl)) (s.trans (congrArg (v i) r.symm))⟩

end Pipeline
end Parity
