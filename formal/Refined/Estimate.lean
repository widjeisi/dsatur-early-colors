module
public import Refined.Reduce

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}


def tailSet (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) (m : ℕ) :=
  univ.filter (fun j => j ∉ s.image f ∧ (rest f S j).card ≤ m)

namespace Book
variable (B : Book G f s S e)
include B

theorem tail_size (m : ℕ) : (tailSet f s S m).card ≤ m := by
  by_cases h : (tailSet f s S m).Nonempty
  · obtain ⟨i,hi,first⟩ := exists_min_image _ (fun j => (S j).card) h
    obtain ⟨ni,small⟩ := (mem_filter.mp hi).2
    have sub : tailSet f s S m ⊆ rest f S i := by
      intro j hj
      have nj := (mem_filter.mp hj).2.1
      obtain ⟨_,v,eq,L⟩ := B.tr.node j nj
      have uj : j ∉ (S j).image f := by simpa only [eq] using L.fresh
      exact mem_sdiff.mpr ⟨mem_univ _,fun a =>
        uj (image_subset_image (B.earlier ni nj (first j hj)) a)⟩
    exact (card_le_card sub).trans small
  simp [not_nonempty_iff_eq_empty.mp h]

theorem rare (L : ℕ) : (huge f L).card ≤ (e+2)/(L+1) := by
  have h (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 + (if i ∈ huge f L then L+1 else 0) ≤
      (cls f i).card + (if i ∈ s.image f then 1 else 0) := by
    split
    · rename_i m
      have := (mem_filter.mp m).2
      omega
    split
    · rename_i m
      obtain ⟨x,_,eq⟩ := mem_image.mp m
      have : 0 < (cls f i).card := card_pos.mpr ⟨x,mem_cls.mpr eq⟩
      omega
    rename_i n
    have := B.paid_two n
    omega
  have a := sum_le_sum h
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size] at a
  simp at a
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem cover_size (roots : Roots G f s S) (L : ℕ) :
    ∃ W : Finset V, W.card ≤ e+4+(e+2)/(L+1) ∧ (∀ w ∈ W, Full G f w) ∧
    (∀ i ∈ large f, ∀ j, Request G f s S i j → cutoff e L < (rest f S j).card →
      ∃ w ∈ W, Twice G f w j) := by
  classical
  choose U bound cover full using B.budget roots L
  let W := univ.biUnion U
  have sz : W.card ≤ ∑ i, (U i).card := card_biUnion_le
  have a := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => bound i)
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size] at a
  simp at a
  have := B.rare L
  refine ⟨W,by omega,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact full i w hi
  intro i hi j R n
  obtain ⟨w,mem,tw⟩ := (cover i hi).2 j R n
  exact ⟨w,mem_biUnion.mpr ⟨i,mem_univ _,mem⟩,tw⟩

theorem refined (roots : Roots G f s S) (L : ℕ) :
    k ≤ (e+1)*(e+8+10*(L+1)+(e+2)/(L+1))+5 := by
  classical
  obtain ⟨W,sz,full,cover⟩ := B.cover_size roots L
  let T := tailSet f s S (cutoff e L)
  have all : (univ : Finset (Fin k)) ⊆ s.image f ∪ large f ∪ T ∪ W.biUnion (targets G f) := by
    intro j _
    by_cases hj : j ∈ s.image f
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
    by_cases cj : 2 < (cls f j).card
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,cj⟩)))
    by_cases n : (rest f S j).card ≤ cutoff e L
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,n⟩))
    obtain ⟨_,v,eq,M⟩ := B.tr.node j hj
    obtain ⟨i,hi,miss⟩ := M.avail
    by_cases ci : 2 < (cls f i).card
    · have R : Request G f s S i j := ⟨hj,by omega,hi,v,eq,M,miss⟩
      obtain ⟨w,hw,tw⟩ := cover i (mem_filter.mpr ⟨mem_univ _,ci⟩) j R (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,tw⟩⟩)
    have tail := B.suffix hj eq M hi miss (by omega) (by omega)
    unfold rest cutoff at n
    simp only [Nat.add_mul, Nat.one_mul] at n
    omega
  have cap : (W.biUnion (targets G f)).card ≤ (e+1)*(e+4+(e+2)/(L+1)) := by
    refine card_biUnion_le.trans ?_
    have t := sum_le_card_nsmul W (fun w => (targets G f w).card)
      (e+1) (fun w hw => B.few_of_full w (full w hw))
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (e+1) sz)
  have a := (card_le_card all).trans (card_union_le _ _)
  have b := card_union_le (s.image f ∪ large f) T
  have c := card_union_le (s.image f) (large f)
  rw [card_univ,Fintype.card_fin] at a
  have t := B.two
  have l := B.large_count
  have r : T.card ≤ cutoff e L := B.tail_size _
  unfold cutoff at r
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,show 2*5 = (10 : ℕ) by decide,
    Nat.mul_comm,Nat.mul_left_comm] at cap r ⊢
  omega
end Book
end EarlyColors.Graph.Growth

namespace EarlyColors.Compact
open Finset Graph Graph.Growth
set_option autoImplicit false

theorem refined_lower {k e : ℕ} (hk : 3 ≤ k) (att : Attained k (2*k+e)) (L : ℕ) :
    k ≤ (e+1)*(e+8+10*(L+1)+(e+2)/(L+1))+5 := by
  obtain ⟨V,eq,fin,G,size,conn,low,⟨f,hf,_,_⟩,hard⟩ := att
  have linked : G.Connected := by
    intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := conn s hs ne
    exact ⟨v,out,u,hu,G.symm _ _ hv⟩
  have no2 : ¬ ∃ g : V → Fin 2, G.Proper g := by
    rintro ⟨g,hg⟩
    have := low 2 g hg
    omega
  have H : G.Hard f := ⟨hk,linked,no2,hf,hard⟩
  obtain ⟨g,s,S,B,roots⟩ := assemble H size
  exact B.refined roots L

theorem refined_min {k n : ℕ} (hk : 3 ≤ k) (min : LeastSize k n)
    {b : ℕ} (hb : 1 ≤ b) :
    let e := n-2*k
    k ≤ (e+1)*(e+8+10*b+(e+2)/b)+5 := by
  have lo := strong_lower hk min.1
  let e := n-2*k
  have eq : n = 2*k+e := by unfold e; omega
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact refined_lower (e := e) hk (eq ▸ min.1) L

end EarlyColors.Compact

