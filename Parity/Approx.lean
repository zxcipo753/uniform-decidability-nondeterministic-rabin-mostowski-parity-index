module
public import Parity.Monitor

@[expose] public section
namespace Parity

variable {D S Q : Type} {h b d n : ℕ}

abbrev ProductQ (Q : Type) (h b d n : ℕ) :=
  Q × ↥((monitor h b d).box n) × ↥(Set.Icc b d)

theorem product_finite [Finite Q] (h b d n : ℕ) : Finite (ProductQ Q h b d n) := by
  let := ((monitor h b d).finite n).to_subtype
  let := (Set.finite_Icc b d).to_subtype
  unfold ProductQ
  infer_instance

def approx (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) (n : ℕ) :
    TreeAut D S (ProductQ Q h b d n) where
  start := (A.start, ⟨_, (monitor_correct h b d).start n⟩, ⟨b,le_rfl,bd⟩)
  color q := q.2.2.val
  edge q l z := A.edge q.1 l (fun j => (z j).1) ∧
    ∃ o y, (monitor h b d).move n none q.2.1.val (A.color q.1) o y ∧
      ∀ j, (z j).2.1.val = y ∧ (z j).2.2.val = o

theorem approx_uses (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) (n : ℕ) :
    Uses (approx A h bd n) b d := fun q => q.2.2.property

theorem delay_win {x o : List D → ℕ} (e : ∀ v c, x (c :: v) = o v) :
    AllWin x ↔ AllWin o := by
  have path : ∀ u, Branch u → (Wins (fun i => x (u i)) ↔ Wins (fun i => o (u i))) := by
    intro u br
    apply wins_tail 1
    rintro (_|i) hi
    · omega
    · obtain ⟨j,hj⟩ := br.2 i
      rw [hj,e]
      rfl
  exact ⟨fun w u br => (path u br).mp (w u br), fun w u br => (path u br).mpr (w u br)⟩

def previous (b : ℕ) (o : List D → ℕ) : List D → ℕ
  | [] => b
  | _ :: v => o v

theorem approx_iff (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) (n : ℕ) (T : List D → S) :
    Lang (approx A h bd n) T ↔ Carries A (monitor h b d) n T := by
  constructor
  · rintro ⟨z,⟨init,edges⟩,win⟩
    choose o y move child using fun v => (edges v).2
    refine ⟨fun v => (z v).1,fun v => (z v).2.1.val,o,
      ⟨by dsimp; rw [init]; rfl,fun v => (edges v).1⟩,by dsimp; rw [init]; rfl,
      fun v => ⟨y v,move v,fun j => (child v j).1⟩,?_⟩
    exact (delay_win (x := fun v => (z v).2.2.val) (o := o)
      (fun v j => (child v j).2)).mp win
  · rintro ⟨r,x,o,⟨init,edges⟩,fresh,step,win⟩
    have c := monitor_correct h b d
    have fit : ∀ v, x v ∈ (monitor h b d).box n := by
      intro v
      induction v with
      | nil => rw [fresh]; exact c.start _
      | cons j v ih =>
        obtain ⟨y,m,e⟩ := step v
        rw [e]
        exact c.closed ih m
    have colors : ∀ v, previous b o v ∈ Set.Icc b d := by
      rintro (_|⟨j,v⟩)
      · exact ⟨le_rfl,bd⟩
      · obtain ⟨_,m,_⟩ := step v
        exact ⟨(c.range m).2.1,Nat.le_of_lt_succ (c.range m).2.2⟩
    let z := fun v => (r v, (⟨x v,fit v⟩ : ↥((monitor h b d).box n)),
      (⟨previous b o v,colors v⟩ : ↥(Set.Icc b d)))
    refine ⟨z,⟨?_,fun v => ?_⟩,(delay_win (x := previous b o) (o := o) (fun _ _ => rfl)).mpr win⟩
    · exact Prod.ext init (Prod.ext (Subtype.ext fresh) (Subtype.ext rfl))
    · obtain ⟨y,m,e⟩ := step v
      exact ⟨edges v,o v,y,m,fun j => ⟨e j,rfl⟩⟩

theorem approx_increasing (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) {n m : ℕ} (nm : n ≤ m)
    (T : List D → S) : Lang (approx A h bd n) T → Lang (approx A h bd m) T :=
  fun z => (approx_iff ..).mpr (carries_mono nm ((approx_iff ..).mp z))

theorem approx_sub (A : TreeAut D S Q) (h : ℕ) (bd : b ≤ d) (n : ℕ) (T : List D → S) :
    Lang (approx A h bd n) T → Lang A T :=
  fun z => carries_sound ((approx_iff ..).mp z)

theorem approx_feasible [Nonempty D] [Finite Q] {A : TreeAut D S Q}
    (fixed : Guidable A) (top : ∀ q, A.color q ≤ h) (bd : b ≤ d) :
    Feasible (Lang A) b d ↔ ∃ n, ∀ T, Lang A T → Lang (approx A h bd n) T := by
  constructor
  · rintro ⟨R,finite,B,uses,eq⟩
    let := Fintype.ofFinite Q
    let := Fintype.ofFinite R
    obtain ⟨g,guide⟩ := fixed R B (by rw [eq]; exact fun _ x => x)
    refine ⟨3*(Fintype.card Q * Fintype.card R)+2,fun T ok => (approx_iff ..).mpr ?_⟩
    exact monitor_complete guide top uses (by rw [eq]; exact ok)
  · rintro ⟨m,incl⟩
    exact ⟨_,product_finite h b d m,approx A h bd m,approx_uses A h bd m,
      funext fun T => propext ⟨approx_sub A h bd m T,incl T⟩⟩

end Parity
