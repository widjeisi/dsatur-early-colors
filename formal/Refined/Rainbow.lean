module
public import Refined.Capacity

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace Rigid
variable {x y : V} {I : Finset (Fin k)} {z : Fin k → V} {M d a b : ℕ}


namespace Panel
variable (P : Panel G f x y I z)
include P

theorem lower_pair (hi : i ∈ I) : 2 ≤ (cls f i).card := by
  obtain ⟨p,ep,fp⟩ := touch P.good (P.left i hi).rev
  obtain ⟨q,eq,fq⟩ := touch P.good (P.right i hi).rev
  have ne : p ≠ q := fun e => P.sep p ep (e.symm ▸ eq)
  have sub : ({p,q} : Finset V) ⊆ cls f i :=
    insert_subset (mem_cls.mpr (fp.trans (P.labels i hi)))
      (singleton_subset_iff.mpr (mem_cls.mpr (fq.trans (P.labels i hi))))
  exact (card_pair ne).symm.le.trans (card_le_card sub)

theorem extra (size : Fintype.card V = 2*I.card+2+M) :
    (I ∩ large f).card ≤ M := by
  have h (i) (hi : i ∈ I) :
      2 + (if i ∈ large f then 1 else 0) ≤ (cls f i).card := by
    have := P.lower_pair hi
    simp only [large,mem_filter,mem_univ,true_and]
    split <;> omega
  have a := sum_le_sum h
  have hx : f x ∉ I := fun m => P.left _ m f P.good (P.labels _ m)
  have hy : f y ∉ insert (f x) I := by
    intro m
    rcases mem_insert.mp m with n|n
    · exact P.good _ _ P.xy n
    exact P.right _ n f P.good (P.labels _ n)
  have b := sum_le_sum_of_subset_of_nonneg (f := fun i => (cls f i).card)
    (subset_univ (insert (f y) (insert (f x) I))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hy,sum_insert hx,sum_cls,size] at b
  have cx : 0 < (cls f (f x)).card := card_pos.mpr ⟨x,mem_cls.mpr rfl⟩
  have cy : 0 < (cls f (f y)).card := card_pos.mpr ⟨y,mem_cls.mpr rfl⟩
  rw [sum_add_distrib,←sum_filter] at a
  have eq : I.filter (fun i => i ∈ large f) = I ∩ large f := by ext; simp
  rw [eq] at a
  simp at a
  omega

theorem dense_size (dx : G.deg x = I.card+1+d) (hi : i ∈ I)
    (sm : (cls f i).card ≤ 2) :
    (I ∩ dense G f i).card ≤ 2*d := by
  have ev := P.labels i hi
  have locked : ∃ A, Locked G f A (z i) := by
    by_cases h : z i ∈ G.N x
    · exact ⟨_,lock P.good (P.right i hi) (P.sep _ h)⟩
    exact ⟨_,lock P.good (P.left i hi) h⟩
  obtain ⟨_,L⟩ := locked
  have sm' : (cls f (f (z i))).card ≤ 2 := by rwa [ev]
  obtain ⟨u,eu,uv,fu⟩ := second P.good L sm'
  have h (t) (ht : t ∈ I) :
      2 + (if t ∈ dense G f i then 1 else 0) ≤
      edges G f i t + (if t = i then 2 else 0) := by
    split
    · rename_i he
      have := (mem_filter.mp he).2
      omega
    split
    · omega
    rename_i ne
    have lab := P.labels t ht
    have e1 := one_cnt (touch P.good (P.independent i hi t ht (Ne.symm ne)))
    have e2 := one_cnt (fu t (by rwa [eu,ev]))
    rw [lab] at e1
    have := count_two (G := G) (j := t) u (z i) (eu.trans ev) ev uv
    omega
  have hx : f x ∉ I := fun m => P.left _ m f P.good (P.labels _ m)
  have hy : f y ∉ insert (f x) I := by
    intro m
    rcases mem_insert.mp m with n|n
    · exact P.good _ _ P.xy n
    exact P.right _ n f P.good (P.labels _ n)
  have base (w) (h : Apart G k (z i) w) : 2 ≤ edges G f i (f w) := by
    have a := one_cnt (touch P.good h)
    have b := one_cnt (fu (f w) (by rw [eu]; exact (h f P.good).symm))
    exact (Nat.add_le_add b a).trans (count_two _ _ (eu.trans ev) ev uv)
  have x2 := base x (P.left i hi)
  have y2 := base y (P.right i hi)
  have bound : ∑ j ∈ insert (f y) (insert (f x) I), edges G f i j ≤ 2*(I.card+1+d) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
    unfold edges
    rw [sum_comm]
    simp only [sum_cnt]
    have l := sum_le_card_nsmul (cls f i) G.deg (I.card+1+d) (fun w _ => (P.max w).trans dx.le)
    exact l.trans (by simpa using Nat.mul_le_mul_right (I.card+1+d) sm)
  have sum := sum_le_sum h
  have eq : I.filter (fun t => t ∈ dense G f i) = I ∩ dense G f i := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,eq] at sum
  have p : (∑ t ∈ I, if t = i then 2 else 0) = 2 := by
    rw [← sum_filter,show I.filter (fun t => t = i) = {i} by ext; simp; grind]
    simp
  rw [p] at sum
  rw [sum_insert hy,sum_insert hx] at bound
  simp at sum
  omega

theorem order_bound (size : Fintype.card V = 2*I.card+2+M) :
    4*(I.card+2)+4 ≤ (M+4)*(M+4) := by
  have cx := spare P.good P.xy P.labels P.left P.right (G.N x) (Subset.refl _)
  have cy := spare P.good (G.symm _ _ P.xy) P.labels P.right P.left (G.N y) (Subset.refl _)
  let d := G.deg x - (I.card+1)
  let b := G.deg y - (I.card+1)
  have dx : G.deg x = I.card+1+d := by unfold d deg; omega
  have dy : G.deg y = I.card+1+b := by unfold b deg; omega
  have dis : Disjoint (G.N x) (G.N y) := disjoint_left.mpr (fun _ a => P.sep _ a)
  have s := card_le_univ (G.N x ∪ G.N y)
  rw [card_union_of_disjoint dis] at s
  have dm : d ≤ M := by unfold deg at dx dy; omega
  obtain ⟨lx,ly⟩ := P.capacities dx dy size
  have many := P.extra size
  have fin : I.card ≤ M + 2*d + d*(M-d) := by
    by_cases empty : I ⊆ large f
    · rw [inter_eq_left.mpr empty] at many
      omega
    obtain ⟨i,hi,sm⟩ := not_subset.mp empty
    have small : (cls f i).card ≤ 2 :=
      le_of_not_gt (fun a => sm (mem_filter.mpr ⟨mem_univ _,a⟩))
    have few := P.dense_size dx hi small
    let A := (I ∩ large f) ∪ (I ∩ dense G f i)
    have cnt : A.card ≤ M+2*d :=
      (card_union_le _ _).trans (Nat.add_le_add many few)
    by_cases h : z i ∈ G.N x
    · have sub : I ⊆ A ∪ absent G I z y := by
        intro j hj
        by_cases n : z j ∈ G.N y
        · by_cases big : j ∈ large f
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hj,big⟩))
          have ne : i ≠ j := by rintro rfl; exact P.sep _ h n
          have off : z j ∉ G.N x := fun hg => P.sep _ hg n
          have zsm : (cls f (f (z j))).card ≤ 2 := by
            rw [P.labels j hj]
            exact le_of_not_gt (fun l => big (mem_filter.mpr ⟨mem_univ _,l⟩))
          have hit := opposite P.good (P.right i hi) (P.left j hj) (P.independent _ hi _ hj ne)
            (fun w wy wx => P.sep w wx wy) (P.sep _ h) off (by rwa [P.labels i hi]) zsm
          rw [P.labels i hi,P.labels j hj] at hit
          exact mem_union_left _ (mem_union_right _
            (mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,hit⟩⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨hj,n⟩)
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add cnt ly))
    have sub : I ⊆ A ∪ absent G I z x := by
      intro j hj
      by_cases n : z j ∈ G.N x
      · by_cases big : j ∈ large f
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hj,big⟩))
        have ne : i ≠ j := by rintro rfl; exact h n
        have zsm : (cls f (f (z j))).card ≤ 2 := by
          rw [P.labels j hj]
          exact le_of_not_gt (fun l => big (mem_filter.mpr ⟨mem_univ _,l⟩))
        have hit := opposite P.good (P.left i hi) (P.right j hj) (P.independent _ hi _ hj ne)
          P.sep h (P.sep _ n) (by rwa [P.labels i hi]) zsm
        rw [P.labels i hi,P.labels j hj] at hit
        exact mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,hit⟩⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hj,n⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add cnt lx))
  have quad (p q : ℕ) : 4*(p*q) ≤ (p+q)*(p+q) := by
    rcases le_total p q with le|le
    · have := Nat.mul_le_mul_left p le
      have := Nat.mul_le_mul_right q le
      have t := Nat.mul_le_mul_left (q-p) le
      rw [Nat.sub_mul,Nat.sub_mul] at t
      simp only [Nat.mul_add,Nat.mul_comm] at *
      omega
    have := Nat.mul_le_mul_left q le
    have := Nat.mul_le_mul_right p le
    have t := Nat.mul_le_mul_left (p-q) le
    rw [Nat.sub_mul,Nat.sub_mul] at t
    simp only [Nat.mul_add,Nat.mul_comm] at *
    omega
  have h := quad d (M-d+2)
  rw [show d+(M-d+2) = M+2 by omega,Nat.mul_add d, Nat.mul_two] at h
  simp only [Nat.mul_add,Nat.add_mul] at h ⊢
  omega
end Panel
end Rigid
end EarlyColors.Graph.Growth

