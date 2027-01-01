module
public import Parity.TreeGame

@[expose] public section
namespace Parity
open scoped Classical

variable {D S Q K : Type} {A : TreeAut D S Q} {T : Term (Action D Q)}
  {t : List D → S} {n N w h b d : ℕ} {k : K}

def Follows (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (k : K)
    (t : List D → S) (F : List D → Answers D Q K (Offer T)) (u : ℕ → List D) :=
  ∃ (q : ℕ → Q) (i : ℕ → K) (v : ℕ → Memory T) (m : ℕ → Offer T),
    q 0 = A.start ∧ i 0 = k ∧ v 0 = fresh T ∧ Wins (output T ∘ m) ∧
    ∀ j, ∃ (l : D → Q) (a : D), A.edge (q j) (t (u j)) l ∧
      enabled n (q j,l) T (v j) (m j) ∧ F (u j) (q j) (i j) l (m j) = (a,i (j+1)) ∧
      u (j+1) = a :: u j ∧ q (j+1) = l a ∧ v (j+1) = advance T (v j) (m j)

def Passes (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (k : K)
    (t : List D → S) (r : List D → Q) (F : List D → Answers D Q K (Offer T)) (u : ℕ → List D) :=
  (¬ Wins (fun j => A.color (r (u j)))) ∨ Follows A T n k t F u

def BranchTest (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (k : K) :=
  ∀ t r, Run A t r → ∀ F, ∃ u, Branch u ∧ Passes A T n k t r F u

def OnlineTest (A : TreeAut D S Q) (T : Term (Action D Q)) (n : ℕ) (k : K) :=
  ∃ σ : Inspector D S Q K (Offer T), ∀ t r, Run A t r → ∀ F,
    Passes A T n k t r F (inspected σ t r F)

theorem online_branch (ok : OnlineTest A T n k) : BranchTest A T n k := by
  obtain ⟨σ,win⟩ := ok
  exact fun t r z F => ⟨_,chase_branch _ _,win t r z F⟩

theorem trace_offers (k : K) (F : List D → Answers D Q K (Offer T)) (ok : TreePlay A T n t) :
    ∃ u, Branch u ∧ Follows A T n k t F u := by
  obtain ⟨r,v,m,run,init,step,win⟩ := ok
  let l := fun x j => r (j::x)
  let reply := fun x i => F x (r x) i (l x) (m x)
  let u := fun j => (chase k reply j).1
  let i := fun j => (chase k reply j).2
  have br : Branch u := chase_branch k reply
  refine ⟨u,br,r ∘ u,i,v ∘ u,m ∘ u,run.1,rfl,init,win u br,fun j => ?_⟩
  let a := (reply (u j) (i j)).1
  have eq : u (j+1) = a :: u j := rfl
  exact ⟨l (u j),a,run.2 _,(step _).1,rfl,eq,rfl,(step _).2 a⟩

theorem inclusion_branch (bd : b ≤ d) (k : K)
    (incl : ∀ t, Lang A t → Lang (approx A h bd n) t) :
    BranchTest A (gameTerm A h b d) n k := by
  intro t r run F
  by_cases win : AllWin (A.color ∘ r)
  · obtain ⟨u,br,path⟩ := trace_offers k F ((tree_game_iff ..).mp (incl t ⟨r,run,win⟩))
    exact ⟨u,br,Or.inr path⟩
  · unfold AllWin at win
    push Not at win
    obtain ⟨u,br,bad⟩ := win
    exact ⟨u,br,Or.inl bad⟩

-- Every copy of the root can serve as the initial copy. A nonroot
-- announcement uses exactly the local slot referenced by the parent.
noncomputable def atNode (G : Table (Place D Q) D K T) (x : Place D Q) (i : K) :=
  if x.1 = [] then G.entry x else i

noncomputable def broadcast (G : Table (Place D Q) D K T) :
    List D → Answers D Q K (Offer T) :=
  fun u q i l m => G.act (u,q) (atNode G (u,q) i) (q,l) m

theorem table_exclusion {G : Table (Place D Q) D K T}
    {J : Place D Q → K → Memory T → Prop} {P : Place D Q → Prop}
    (defense : Defends (treeGame A t) n G P (fun _ => True) J) (entry : P ([],A.start))
    {u : ℕ → List D} (br : Branch u) (path : Follows A T n k t (broadcast G) u) : False := by
  obtain ⟨q,i,v,m,start,_,init,win,steps⟩ := path
  choose l a z using steps
  let x := fun j => (u j,q j)
  let slot := fun j => atNode G (x j) (i j)
  apply defense.infinite x slot v (fun j => (q j,l j)) m _ _ win
  · simp only [slot,atNode,x,br.1,start,init,↓reduceIte]
    exact defense.init _ entry
  · intro j
    obtain ⟨edge,leg,ans,next,state,mem⟩ := z j
    change G.act (x j) (slot j) (q j,l j) (m j) = (a j,i (j+1)) at ans
    refine ⟨⟨rfl,edge⟩,leg,?_,?_,mem⟩
    · rw [ans]
      change some (a j::u j,l j (a j)) = some (u (j+1),q (j+1))
      rw [next,state]
    · rw [ans]
      simp [slot,atNode,x,next]

theorem width_refutation [Fintype Q] [Nonempty D] (width : Fintype.card Q ≤ w)
    (formed : Formed T) {k : widthSlots w T} (test : BranchTest A T n k)
    (room : capBound w n T ≤ N) (ok : Lang A t) :
    ¬ HistoryWin (treeGame A t) T N ([],A.start) := by
  intro victory
  obtain ⟨_,_,G,_,defense⟩ := response_width (tree_layers A t) width formed room
  obtain ⟨r,run,win⟩ := ok
  obtain ⟨u,br,hp⟩ := test t r run (broadcast G)
  exact table_exclusion defense victory br (hp.resolve_left (fun bad => bad (win u br)))

theorem inspector_refutation [Fintype Q] [Nonempty D] (width : Fintype.card Q ≤ w)
    {k : widthSlots w (gameTerm A h b d)} (online : OnlineTest A (gameTerm A h b d) n k)
    (ok : Lang A t) :
    ¬ HistoryWin (treeGame A t) (gameTerm A h b d)
      (capBound w n (gameTerm A h b d)) ([],A.start) :=
  width_refutation width (monitor_parsed _ _ _ _).1 (online_branch online) le_rfl ok

theorem builder_alphabet [Finite D] [Finite Q] [Finite S] (w : ℕ) (T : Term (Action D Q)) :
    Finite (Announcement D S Q (widthSlots w T) (Offer T)) := by
  obtain ⟨_,f,_⟩ := slot_size w T
  have := finite_offers T
  exact finite_announcements

end Parity
