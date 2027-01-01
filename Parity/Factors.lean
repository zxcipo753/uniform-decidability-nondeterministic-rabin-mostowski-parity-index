module
public import Parity.Batch

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
local notation "M" => B Q C r

local notation "W" => Batch Q C r

variable {A D : Type}

theorem split_map {f : A → D} {l : List A} {x y : List D} (e : l.map f = x ++ y) :
    ∃ u v, l = u ++ v ∧ u.map f = x ∧ v.map f = y := by
  refine ⟨l.take x.length,l.drop x.length,(List.take_append_drop ..).symm,?_,?_⟩
  · rw [List.map_take,e,List.take_left]
  · rw [List.map_drop,e,List.drop_left]

theorem split_flat {f : A → D} {l : List A} {xs : List (List D)}
    (e : l.map f = xs.flatten) :
    ∃ ts : List (List A), l = ts.flatten ∧ ts.map (List.map f) = xs := by
  induction xs generalizing l with
  | nil =>
    simp at e
    exact ⟨[],e,rfl⟩
  | cons x xs ih =>
    obtain ⟨u,v,rfl,h,k⟩ := split_map e
    obtain ⟨ts,rfl,rfl⟩ := ih k
    exact ⟨u::ts,rfl,by simp [h]⟩

abbrev Request (G : Type) := Option (G × G × G)

def Ready (l : W) (x f y : M) :=
  f*f = f ∧ Below (value l) f ∧ Below f (value l) ∧
    reads (factorReader x f y) (seq l) = true

theorem ready_split {l : W} {x f y : M} (h : Ready l x f y) :
    ∃ a b c d e : W, l = a ++ b ++ c ++ d ++ e ∧ value a = x ∧ value e = y ∧
      value b = f ∧ value c = f ∧ value d = f := by
  obtain ⟨a,b,c,d,e,eq,u,v,i,_,j,_,k,_⟩ := (factor_spec ..).mp h.2.2.2
  obtain ⟨l₁,E,rfl,t,z⟩ := split_map eq
  obtain ⟨l₂,D',rfl,t',z'⟩ := split_map t
  obtain ⟨l₃,C',rfl,t'',z''⟩ := split_map t'
  obtain ⟨A',B',rfl,w,q⟩ := split_map t''
  exact ⟨_,_,_,_,_,rfl,by rw [value,seq,w,u],by rw [value,seq,z,v],
    by rw [value,seq,q,i],by rw [value,seq,z'',j],by rw [value,seq,z',k]⟩

theorem short_cost {l : W} {x f y : M} {n : ℕ} (h : Ready l x f y) (v : Valid (Realizes n) l) :
    Realizes (3*(l.length*n)) (word l) (unpack (x * bitsSharp noInc f * y)) := by
  obtain ⟨a,b,c,d,e,rfl,rfl,rfl,k,t,u⟩ := ready_split h
  have all : ∀ z : W, (∀ w ∈ z, w ∈ a++b++c++d++e) →
      Realizes (z.length*n) (word z) (unpack (value z)) :=
    fun z sub => realize_batch (fun w m => v w (sub w m))
  let m := b.length*n+c.length*n+d.length*n
  have F : Realizes m (word b) (unpack f) := by
    rw [← k]; exact realize_up (all b (by simp; grind)) (by unfold m; omega)
  have G : Realizes m (word c) (unpack f) := by
    rw [← t]; exact realize_up (all c (by simp; grind)) (by unfold m; omega)
  have H : Realizes m (word d) (unpack f) := by
    rw [← u]; exact realize_up (all d (by simp; grind)) (by unfold m; omega)
  have mid := sharp_realizes [word c] (by simp) F H (by simpa using G)
  have out := product_realizes (product_realizes (all a (by simp; grind)) mid) (all e (by simp; grind))
  rw [times,times,compute_sharp]
  simp only [List.flatten_singleton,List.append_assoc] at out
  simp only [join_word,List.append_assoc]
  exact realize_up out (by simp only [List.length_append,Nat.add_mul,m]; omega)

def threshold (Q C : Type) [Fintype Q] [Fintype C] (n : ℕ) :=
  Fintype.card Q * (n+1)^Fintype.card C + 3

noncomputable def limit (Q C : Type) [Fintype Q] [Fintype C] (r n : ℕ) :=
  (threshold Q C n)^(3*Nat.card (Letter Q C r × Letter Q C r))

theorem long_cover {l : W} {m n : ℕ} (sm : Small m l) (le : m ≤ size (value l))
    (v : Valid (Covers n) l) (large : limit Q C r n < l.length) :
    ∃ x f y, Ready l x f y ∧ Covers n (word l) (unpack (x * bitsSharp noInc f * y)) := by
  have all : ∀ a ∈ (seq l).map unpack, Below a (unpack (value l)) := by
    intro a h
    obtain ⟨b,j,rfl⟩ := List.mem_map.mp h
    exact order_iff.mp (same_member sm le _ j)
  have same : Below (unpack (value l)) ((seq l).map unpack).prod := by
    rw [← unpack_prod]
    exact below_self _
  have big : (threshold Q C n)^(3*Nat.card (Letter Q C r × Letter Q C r)) <
      ((seq l).map unpack).length := by simpa [seq,limit] using large
  obtain ⟨P,L,S,f,eq,len,idf,lo,hi,each⟩ :=
    long_product (by unfold threshold; omega : 2 ≤ threshold Q C n) all same big
  have eo : l.map (unpack ∘ Prod.snd) = P ++ L.flatten ++ S := by
    simpa [seq] using eq
  obtain ⟨k,b,e,u,t⟩ := split_map eo
  obtain ⟨a,c,j,d,o⟩ := split_map u
  obtain ⟨ts,g,i⟩ := split_flat o
  have dec : l = a ++ ts.flatten ++ b := by rw [e,j,g]
  have ce : ∀ z ∈ ts, seq z ≠ [] ∧ value z = pack f := by
    intro z h
    have m := each _ (i ▸ List.mem_map_of_mem h)
    constructor
    · intro emp
      apply m.1
      rw [← List.map_map,show z.map Prod.snd = [] from emp,List.map_nil]
    · apply bits_injective
      rw [unpack_pack,value,unpack_prod,seq,List.map_map,m.2]
  have count : threshold Q C n ≤ ts.length := by rw [← i,List.length_map] at len; exact len
  have idem : pack f * pack f = pack f := bits_injective (by rw [times,unpack_pack,idf])
  obtain ⟨x,y,z,split',facts⟩ := three_factors (Q := Q) (C := C) (r := r)
    (L := L) (by unfold threshold at len; omega) idf each
  have mapseq : seq l = (P.map pack) ++ x.map pack ++ y.map pack ++ z.map pack ++ S.map pack := by
    have ee := congrArg (List.map pack) eq
    simpa [split',List.map_map,Function.comp_def,pack_unpack,List.append_assoc] using ee
  have eqprod : ∀ w : List (Letter Q C r), (w.map pack).prod = pack w.prod := by
    intro w
    apply bits_injective
    simp [unpack_prod,unpack_pack,List.map_map,Function.comp_def]
  have left : (P.map pack).prod = value a := by
    rw [← d,List.map_map]
    simp [Function.comp_def,pack_unpack,value,seq]
  have right : (S.map pack).prod = value b := by
    rw [← t,List.map_map]
    simp [Function.comp_def,pack_unpack,value,seq]
  refine ⟨value a,pack f,value b,⟨idem,order_iff.mpr (by rw [unpack_pack]; exact lo),
    order_iff.mpr (by rw [unpack_pack]; exact hi),(factor_spec ..).mpr
    ⟨_,_,_,_,_,mapseq,left,right,?_⟩⟩,?_⟩
  · simp only [eqprod,ne_eq,List.map_eq_nil_iff]
    exact ⟨by rw [facts.1],facts.2.1,by rw [facts.2.2.1],facts.2.2.2.1,
      by rw [facts.2.2.2.2.1],facts.2.2.2.2.2⟩
  · rw [dec] at v ⊢
    rw [join_word,join_word,times,times,compute_sharp,unpack_pack]
    apply product_covers _ (cover_batch (fun w h => v w (by simp [h])))
    apply product_covers (cover_batch (fun w h => v w (by simp [h])))
    have flat : word ts.flatten = (ts.map word).flatten := by
      clear v g i dec ce count
      induction ts with
      | nil => rfl
      | cons z zs ih => simp only [List.flatten_cons,join_word,List.map_cons,ih]
    rw [flat]
    apply sharp_covers idf
    · intro w hw
      obtain ⟨z,h,rfl⟩ := List.mem_map.mp hw
      have cov := cover_batch (n := n) (l := z) (fun w j => v w (by
        have : w ∈ ts.flatten := List.mem_flatten.mpr ⟨z,h,j⟩
        simp [this]))
      rwa [(ce z h).2,unpack_pack] at cov
    · rw [List.length_map]
      unfold threshold at count
      omega

end Pipeline
end Parity
