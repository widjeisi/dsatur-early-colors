module
public import Growth.Suffix

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w : V} {i j t : Fin k}

variable [Fintype V] {e : ℕ} {S : Fin k → Finset V}

def large (f : V → Fin k) := univ.filter (fun i => 2 < (cls f i).card)

def finalPart (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) (e : ℕ) :=
  univ.filter (fun j => j ∉ s.image f ∧ (univ \ (S j).image f).card ≤ 4*e+5)

/-- A possible witness belongs to a large colour class, and is still
unvisited at some opening after the first visit to its own class. -/
noncomputable def pool (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) : Finset V := by
  classical
  exact univ.filter (fun w => f w ∈ large f ∧ Full G f w ∧
    ∃ j, j ∉ s.image f ∧ f w ∈ (S j).image f ∧ w ∉ S j)

noncomputable def targets (G : Graph V) (f : V → Fin k) (w : V) : Finset (Fin k) := by
  classical
  exact univ.filter (Twice G f w)

namespace Book
variable (B : Book G f s S e)
include B

theorem earlier (hi : i ∉ s.image f) (hj : j ∉ s.image f)
    (le : (S i).card ≤ (S j).card) : S i ⊆ S j := by
  by_cases eq : i = j
  · rw [eq]
  rcases B.tr.ordered i hi j hj eq with ⟨sub,_⟩|⟨sub,_⟩
  · exact sub
  exact (eq_of_subset_of_card_le sub le).symm.subset

theorem final_count : (finalPart f s S e).card ≤ 4*e+5 := by
  by_cases h : (finalPart f s S e).Nonempty
  · obtain ⟨i,hi,first⟩ := exists_min_image _ (fun j => (S j).card) h
    obtain ⟨ni,small⟩ := (mem_filter.mp hi).2
    have sub : finalPart f s S e ⊆ univ \ (S i).image f := by
      intro j hj
      have nj := (mem_filter.mp hj).2.1
      obtain ⟨_,v,eq,L⟩ := B.tr.node j nj
      have uj : j ∉ (S j).image f := by simpa only [eq] using L.fresh
      exact mem_sdiff.mpr ⟨mem_univ _,fun a =>
        uj (image_subset_image (B.earlier ni nj (first j hj)) a)⟩
    exact (card_le_card sub).trans small
  simp [not_nonempty_iff_eq_empty.mp h]

theorem large_count : (large f).card ≤ e+2 := by
  have hm (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 + (if i ∈ large f then 1 else 0) ≤
      (cls f i).card + (if i ∈ s.image f then 1 else 0) := by
    by_cases h : i ∈ s.image f
    · obtain ⟨v,_,eq⟩ := mem_image.mp h
      have small : 0 < (cls f i).card := card_pos.mpr ⟨v,mem_cls.mpr eq⟩
      simp only [large,mem_filter,mem_univ,true_and]
      split <;> omega
    have big := B.paid_two h
    simp only [large,mem_filter,mem_univ,true_and]
    split <;> omega
  have a := sum_le_sum hm
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size] at a
  simp at a
  omega

theorem omit_one (i : Fin k) (hi : i ∈ large f) :
    ((pool G f s S).filter (fun w => f w = i)).card + 1 ≤ (cls f i).card := by
  classical
  let R := univ.filter (fun j => j ∉ s.image f ∧ i ∈ (S j).image f)
  let W := (pool G f s S).filter (fun w => f w = i)
  by_cases live : R.Nonempty
  · obtain ⟨j,hj,first⟩ := exists_min_image R (fun x => (S x).card) live
    obtain ⟨nj,hit⟩ := (mem_filter.mp hj).2
    obtain ⟨v,hv,eq⟩ := mem_image.mp hit
    have sub : insert v W ⊆ cls f i := by
      intro w hw
      rcases mem_insert.mp hw with rfl|a
      · exact mem_cls.mpr eq
      exact mem_cls.mpr (mem_filter.mp a).2
    have out : v ∉ W := by
      intro h
      have w := (mem_filter.mp h).1
      unfold pool at w
      obtain ⟨t,nt,ht,off⟩ := (mem_filter.mp w).2.2.2
      have m : t ∈ R := mem_filter.mpr ⟨mem_univ _,nt,by rwa [← eq]⟩
      exact off (B.earlier nj nt (first t m) hv)
    have h := card_le_card sub
    rw [card_insert_of_notMem out] at h
    exact h
  have emp : W = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    unfold pool at a
    obtain ⟨t,nt,ht,_⟩ := (mem_filter.mp a).2.2.2
    exact live ⟨t,mem_filter.mpr ⟨mem_univ _,nt,by rwa [← b]⟩⟩
  change W.card + 1 ≤ _
  rw [emp,card_empty]
  exact le_trans (by decide : 1 ≤ 3) (mem_filter.mp hi).2

theorem pool_count : (pool G f s S).card ≤ 2*(e+2) := by
  classical
  let W (i : Fin k) := ((pool G f s S).filter (fun w => f w = i)).card
  have hm (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 + W i ≤ (cls f i).card + (if i ∈ s.image f then 1 else 0) +
        (if i ∈ large f then 1 else 0) := by
    by_cases h : i ∈ large f
    · have a : W i + 1 ≤ (cls f i).card := B.omit_one i h
      simp only [h,ite_true]
      omega
    have no : W i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨a,b⟩ := mem_filter.mp hw
      unfold pool at a
      exact h (b ▸ (mem_filter.mp a).2.1)
    rw [no]
    by_cases d : i ∈ s.image f
    · obtain ⟨v,_,eq⟩ := mem_image.mp d
      have small : 0 < (cls f i).card := card_pos.mpr ⟨v,mem_cls.mpr eq⟩
      simp only [d,ite_true]
      omega
    have big := B.paid_two d
    omega
  have eq : ∑ i, W i = (pool G f s S).card :=
    (card_eq_sum_card_fiberwise (s := pool G f s S) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm
  have a := sum_le_sum hm
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size,eq] at a
  simp at a
  have := B.large_count
  omega

theorem target_count (w) (hw : w ∈ pool G f s S) :
    (targets G f w).card ≤ e+1 := by
  classical
  unfold pool at hw
  have full := (mem_filter.mp hw).2.2.1
  have hm (i) (_ : i ∈ (univ : Finset (Fin k))) :
      1 + (if i ∈ targets G f w then 1 else 0) ≤
      cnt G f w i + (if i = f w then 1 else 0) := by
    split
    · rename_i h
      unfold targets at h
      have a := two_cnt (mem_filter.mp h).2
      omega
    split
    · omega
    rename_i ne
    exact one_cnt (full i ne)
  have a := sum_le_sum hm
  simp only [sum_add_distrib,weight,point,sum_cnt] at a
  simp at a
  have := B.degree w
  omega
end Book
end EarlyColors.Graph.Growth

