module
public import Parity.Returns

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

abbrev Parcel (Q C : Type) (r : ℕ) := List (Letter Q C r) × B Q C r
abbrev Batch (Q C : Type) (r : ℕ) := List (Parcel Q C r)
local notation "W" => Batch Q C r

def word (l : W) := (l.map Prod.fst).flatten
def seq (l : W) := l.map Prod.snd
def value (l : W) := (seq l).prod
def Small (m : ℕ) (l : W) := ∀ a ∈ l, size a.2 ≤ m

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem join_word (l k : W) : word (l++k) = word l ++ word k := by simp [word]
theorem join_value (l k : W) : value (l++k) = value l * value k := by simp [value,seq]
theorem value_one (a : Parcel Q C r) : value [a] = a.2 := by simp [value,seq]
omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem word_one (a : Parcel Q C r) : word [a] = a.1 := by simp [word]

theorem bound_value {l : W} {m : ℕ} (sm : Small m l) (ne : l ≠ []) : size (value l) ≤ m := by
  obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil l ne
  exact (sm a h).trans' (smaller (below_mem (List.mem_map_of_mem h)))

theorem same_member {l : W} {m : ℕ} (sm : Small m l) (le : m ≤ size (value l)) :
    ∀ x ∈ seq l, Below x (value l) := by
  intro x hx
  apply same_class (below_mem hx)
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp hx
  exact (sm a h).trans le

theorem factor_class {l t : W} {m : ℕ} (sm : Small m l) (le : m ≤ size (value l))
    (h : ∃ a b, l = a ++ t ++ b) (ne : t ≠ []) :
    Below (value l) (value t) ∧ Below (value t) (value l) := by
  obtain ⟨a,b,rfl⟩ := h
  have low : Below (value (a ++ t ++ b)) (value t) :=
    ⟨value a,value b,by rw [join_value,join_value]⟩
  exact ⟨low,same_class low ((bound_value (fun x u => sm x (by simp [u])) ne).trans le)⟩

theorem times (x y : M) : unpack (x*y) = unpack x * unpack y := unpack_mul x y

theorem unit_val : unpack (1 : M) = 1 := unpack_one

def Valid (H : List (Letter Q C r) → Letter Q C r → Prop) (l : W) :=
  ∀ a ∈ l, H a.1 (unpack a.2)

theorem cover_batch {l : W} {n : ℕ} (v : Valid (Covers n) l) :
    Covers n (word l) (unpack (value l)) := by
  induction l with
  | nil =>
    rw [show value ([] : W) = 1 from rfl,unit_val]
    intro p x q y u t
    cases t
    exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [show a::l = [a]++l from rfl,join_word,join_value,word_one,value_one,times]
    exact product_covers (v a (by simp)) (ih (fun b m => v b (by simp [m])))

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem realize_up {n k : ℕ} {s : List (Letter Q C r)} {a : Letter Q C r}
    (h : Realizes n s a) (le : n ≤ k) : Realizes k s a :=
  fun p q l e => (h p q l e).imp fun _ t => raise_bound t le

theorem realize_batch {l : W} {n : ℕ} (v : Valid (Realizes n) l) :
    Realizes (l.length*n) (word l) (unpack (value l)) := by
  induction l with
  | nil =>
    rw [show value ([] : W) = 1 from rfl,unit_val]
    rintro p q u ⟨rfl,rfl⟩
    exact ⟨0,.nil (by simp)⟩
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,show a::l = [a]++l from rfl,
      join_word,join_value,word_one,value_one,times]
    exact product_realizes (v a (by simp)) (ih (fun b m => v b (by simp [m])))

theorem pieces_batch {l : W} (ne : l ≠ []) :
    Pieces (fun s x => ∃ a ∈ l, s = a.1 ∧ x = unpack a.2) (word l) (unpack (value l)) := by
  suffices ∀ t : W, t ≠ [] → (∀ x ∈ t, x ∈ l) →
      Pieces (fun s x => ∃ a ∈ l, s = a.1 ∧ x = unpack a.2) (word t) (unpack (value t)) from
    this _ ne (fun _ h => h)
  intro t
  induction t with
  | nil => simp
  | cons a t ih =>
    intro _ sub
    by_cases e : t = []
    · subst t
      rw [word_one,value_one]
      exact .one ⟨_,sub a (by simp),rfl,rfl⟩
    rw [show a::t = [a]++t from rfl,join_word,join_value,word_one,value_one,times]
    exact .more ⟨_,sub a (by simp),rfl,rfl⟩ (ih e (fun b h => sub b (by simp [h])))

noncomputable def heightFactor (Q C : Type) (r : ℕ) :=
  3^(3*Nat.card (Letter Q C r × Letter Q C r))

theorem stable_batch {l t : W} {n m : ℕ} (sm : Small m l) (le : m ≤ size (value l))
    (st : ¬ unstable (value l)) (v : Valid (Realizes n) l)
    (sub : ∃ a b, l = a ++ t ++ b) :
    Realizes (heightFactor Q C r * n) (word t) (unpack (value t)) := by
  obtain ⟨a,b,rfl⟩ := sub
  by_cases e : t = []
  · subst t
    exact realize_up (realize_batch (n := n) (l := []) (by simp [Valid])) (by simp)
  refine stable_product (pieces_batch e) (order_iff.mp (factor_class sm le ⟨a,b,rfl⟩ e).1) ?_ ?_
  · rintro _ _ ⟨u,h,rfl,rfl⟩
    have mem : u ∈ a++t++b := by simp [h]
    exact ⟨order_iff.mp (same_member sm le _ (List.mem_map_of_mem mem)),v u mem⟩
  · intro f left right idf
    by_contra bad
    apply st
    refine ⟨pack f,order_iff.mpr (by rw [unpack_pack]; exact right),
      order_iff.mpr (by rw [unpack_pack]; exact left),
      bits_injective (by rw [times,unpack_pack,idf]),fun h => bad ?_⟩
    have z := congrArg unpack h
    rwa [compute_sharp,unpack_pack] at z

end Pipeline
end Parity
