module
public import Growth.Edges

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w : V} {i j t : Fin k}

variable [Fintype V] {e : ℕ} {S : Fin k → Finset V}

theorem weight {m n : ℕ} (a : Finset (Fin m)) :
    (∑ i : Fin m, if i ∈ a then n else 0) = a.card * n := by
  rw [← sum_filter]
  simp

theorem point {m n : ℕ} (i : Fin m) :
    (∑ j : Fin m, if j = i then n else 0) = n := by
  simpa using weight (n := n) ({i} : Finset (Fin m))

namespace Book
variable (B : Book G f s S e)
include B

theorem later (hj : j ∉ s.image f) (jv : f v = j) (L : Locked G f (S j) v)
    (hi : i ∈ (S j).image f) (miss : i ∉ G.seen f (S j) v)
    (ht : t ∉ (S j).image f) (nj : t ≠ j) :
    5 ≤ edges G f i t + edges G f j t := by
  have nt : t ∉ s.image f := fun a => ht (image_subset_image (B.tr.node j hj).1 a)
  obtain ⟨_,u,eu,U⟩ := B.tr.node t nt
  have jt : j ∈ (S t).image f := by
    rcases B.tr.ordered j hj t nt nj.symm with ⟨_,a⟩|⟨_,a⟩
    · exact a
    exact False.elim (ht a)
  have st : S j ⊆ S t := by
    rcases B.tr.ordered j hj t nt nj.symm with ⟨a,_⟩|⟨_,a⟩
    · exact a
    exact False.elim (ht a)
  have it : i ∈ (S t).image f := image_subset_image st hi
  obtain ⟨z,ez,r⟩ := L.third B.good hi miss ht (by rwa [jv])
  rw [swap _ _ i,swap _ _ j,← eu]
  rw [← jv] at jt ⊢
  rcases r with r|r
  · exact Nat.add_le_add (extra_edge U B.good it z (ez.trans eu.symm) r)
      (min_edges U B.good jt)
  exact Nat.add_le_add (min_edges U B.good it)
    (extra_edge U B.good jt z (ez.trans eu.symm) r)

/-- There can be at most 4(e+1) further classes after a pair-to-pair obstruction. -/
theorem suffix (hj : j ∉ s.image f) (jv : f v = j) (L : Locked G f (S j) v)
    (hi : i ∈ (S j).image f) (miss : i ∉ G.seen f (S j) v)
    (ci : (cls f i).card ≤ 2) (cj : (cls f j).card ≤ 2) :
    (univ \ (S j).image f).card ≤ 4*e+5 := by
  obtain ⟨w,fw,ow,full,_⟩ := L.witness B.good hi miss
  let R := (univ \ (S j).image f).erase j
  have h (t) (_ : t ∈ (univ : Finset (Fin k))) :
      4 + (if t ∈ R then 1 else 0) ≤
      edges G f i t + edges G f j t + (if t = i then 2 else 0) + (if t = j then 2 else 0) := by
    by_cases h : t ∈ R
    · obtain ⟨n,out⟩ := mem_erase.mp h
      have m := B.later hj jv L hi miss (mem_sdiff.mp out).2 n
      simp only [h,ite_true]
      omega
    have a : 2 ≤ edges G f i t + (if t = i then 2 else 0) := by
      split
      · omega
      rename_i n
      exact B.witness_separation hj fw ow full (Ne.symm n)
    have b : 2 ≤ edges G f j t + (if t = j then 2 else 0) := by
      split
      · omega
      rename_i n
      exact B.separation hj (Ne.symm n)
    simp only [h,ite_false]
    omega
  have bound := sum_le_sum h
  simp only [sum_add_distrib,weight,point,sum_const,card_univ,Fintype.card_fin] at bound
  simp at bound
  have ti := B.total i ci
  have tj := B.total j cj
  have fresh : j ∉ (S j).image f := by simpa only [jv] using L.fresh
  have count : R.card = (univ \ (S j).image f).card - 1 :=
    card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _,fresh⟩)
  omega

end Book
end EarlyColors.Graph.Growth

