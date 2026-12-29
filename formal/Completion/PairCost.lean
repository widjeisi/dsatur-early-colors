module
public import Completion.PairCover

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1000000

omit [Fintype V] in
theorem local_degree (x : V) (h : Full G f x) :
    (targets G f x).card + k ≤ G.deg x + 1 := by
  classical
  have c (a) (_ : a ∈ (univ : Finset (Fin k))) :
      1 + (if a ∈ targets G f x then 1 else 0) ≤ cnt G f x a +
      (if a = f x then 1 else 0) := by
    split
    · rename_i n
      unfold targets at n
      have := two_cnt (mem_filter.mp n).2
      omega
    split
    · omega
    rename_i ne
    have := one_cnt (h _ ne)
    omega
  have a := sum_le_sum c
  simp only [sum_add_distrib,weight,point,sum_cnt] at a
  simp at a
  omega

namespace Book
variable (B : Book G f s S e)
include B

theorem pair_cost (A : Greedy G f s S) (roots : Roots G f s S)
    (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2) (L : ℕ) (i : Fin k) :
    ∃ U : Finset V, U.card + 2 ≤ edges G f t i + (if i = t then 2 else 0) +
        (if i ∈ huge f L then 1 else 0) ∧
      (∀ x ∈ U, Full G f x) ∧
      ∀ j, Wanted G f s S e i t j → cutoff e L < (rest f S j).card → ∃ x ∈ U, Twice G f x j := by
  classical
  have far : 4*e+5 ≤ cutoff e L := by
    unfold cutoff
    rw [Nat.add_mul]
    omega
  by_cases hi : i ∈ (S t).image f
  · obtain ⟨W,sz,select⟩ := B.pairCover A ht sm hi
    refine ⟨W.filter (Full G f),?_,fun _ m => (mem_filter.mp m).2,?_⟩
    · have := card_filter_le W (Full G f)
      omega
    intro j r _
    obtain ⟨x,m,_,_,h,tw⟩ := select j r
    exact ⟨x,mem_filter.mpr ⟨m,h⟩,tw⟩
  by_cases big : i ∈ large f
  · have ti : t ≠ i := by
      have : 2 < (cls f i).card := (mem_filter.mp big).2
      rintro rfl; omega
    obtain ⟨out,old⟩ := B.later_paid ht hi ti.symm
    have le : (cls f i).card ≤ edges G f t i := by
      rw [swap]
      have m := sum_le_sum (s:=cls f i) (fun x hx =>
        one_cnt (A.touch B.good out old (mem_cls.mp hx)))
      simpa [edges] using m
    obtain ⟨U,b,c,d⟩ := B.budget roots L i
    rw [ite_eq_right out] at b
    exact ⟨U,by omega,d,fun j r n => (c big).2 j r.1 n⟩
  refine ⟨∅,?_,by simp,?_⟩
  · rw [card_empty]
    split
    · omega
    rename_i n
    have := B.separation ht (Ne.symm n)
    omega
  intro j r n
  obtain ⟨v,ev,l,m⟩ := r.1.node
  have le : (cls f i).card ≤ 2 := le_of_not_gt (fun a => big (mem_filter.mpr ⟨mem_univ _,a⟩))
  exact False.elim (n.not_ge ((B.suffix r.1.paid ev l r.1.old m le r.1.small).trans far))

theorem weightedCover (A : Greedy G f s S) (roots : Roots G f s S)
    (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2) (L : ℕ) {c : ℕ}
    (cost : (∑ i, edges G f t i) + 2 ≤ 2*k+c) :
    ∃ W : Finset V, W.card ≤ c + (e+2)/(L+1) ∧ (∀ x ∈ W, Full G f x) ∧
      k ≤ e + 5 + cutoff e L + c + (W.biUnion (targets G f)).card := by
  classical
  choose U sz full cover using B.pair_cost A roots ht sm L
  let W := univ.biUnion U
  have n : W.card ≤ ∑ i, (U i).card := card_biUnion_le
  have b := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => sz i)
  simp only [sum_add_distrib,weight,point] at b
  simp at b
  have := B.rare L
  refine ⟨W,by omega,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact full i x h
  let T := tailSet f s S (cutoff e L)
  have a (i) (_ : i ∈ (univ : Finset (Fin k))) :
      2 + (if i ∈ dense G f t then 1 else 0) ≤ edges G f t i + (if i = t then 2 else 0) := by
    split
    · rename_i h
      have : 3 ≤ edges G f t i := (mem_filter.mp h).2
      omega
    split
    · omega
    rename_i h
    have := B.separation ht (Ne.symm h)
    omega
  have dn := sum_le_sum a
  simp only [sum_add_distrib,weight,point] at dn
  simp at dn
  have sub : (univ : Finset (Fin k)) ⊆ insert t (s.image f ∪ large f ∪ T ∪ dense G f t ∪
      W.biUnion (targets G f)) := by
    intro j _
    by_cases eq : j = t
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    simp only [mem_union]
    by_cases out : j ∈ s.image f
    · exact .inl (.inl (.inl (.inl out)))
    by_cases big : 2 < (cls f j).card
    · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨mem_univ _,big⟩))))
    by_cases short : (rest f S j).card ≤ cutoff e L
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_univ _,out,short⟩)))
    by_cases high : 3 ≤ edges G f t j
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,high⟩))
    obtain ⟨_,v,ev,l⟩ := B.tr.node j out
    obtain ⟨i,hi,miss⟩ := l.avail
    have two := B.separation ht (Ne.symm eq)
    have far : 4*e+5 ≤ cutoff e L := by unfold cutoff; rw [Nat.add_mul];omega
    obtain ⟨x,m,tw⟩ := cover i j ⟨⟨out,by omega,hi,v,ev,l,miss⟩,Ne.symm eq,by omega,by omega⟩ (by omega)
    exact .inr (mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨i,mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,tw⟩⟩)
  have h := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_univ,Fintype.card_fin] at h
  have := card_union_le (s.image f ∪ large f ∪ T ∪ dense G f t) (W.biUnion (targets G f))
  have := card_union_le (s.image f ∪ large f ∪ T) (dense G f t)
  have := card_union_le (s.image f ∪ large f) T
  have := card_union_le (s.image f) (large f)
  have := B.two
  have := B.large_count
  have : T.card ≤ cutoff e L := B.tail_size _
  omega

theorem weightedBound (A : Greedy G f s S) (roots : Roots G f s S)
    (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2) (L : ℕ) {c d : ℕ}
    (cost : (∑ i, edges G f t i) + 2 ≤ 2*k+c) (top : ∀ x, G.deg x ≤ k+d) :
    k ≤ e+5+cutoff e L+c+(d+1)*(c+(e+2)/(L+1)) := by
  obtain ⟨W,b,full,h⟩ := B.weightedCover A roots ht sm L cost
  have sz : (W.biUnion (targets G f)).card ≤ (d+1)*(c+(e+2)/(L+1)) := by
    refine card_biUnion_le.trans ?_
    have a := sum_le_card_nsmul W (fun w => (targets G f w).card)
      (d+1) (fun w hw => by have := local_degree w (full _ hw); have := top w; omega)
    exact a.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d+1) b)
  omega
end Book
end EarlyColors.Graph.Growth
