module
public import Refined.Estimate

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}



def pastCount (f : V → Fin k) (s : Finset V) (i : Fin k) :=
  (s.filter (fun x => f x = i)).card

omit [Fintype V] [DecidableEq V] in
theorem past_sum (f : V → Fin k) (s : Finset V) : ∑ i, pastCount f s i = s.card := by
  simpa [pastCount] using (sum_fiberwise s f (fun _ => (1:ℕ)))

namespace Book
variable (B : Book G f s S e)
include B

theorem length_budget (roots : Roots G f s S) (L : ℕ) (i : Fin k) :
    ∃ U : Finset V,
      U.card + pastCount f s i + 2 ≤ (cls f i).card + (if i ∈ s.image f then 2 else 0) +
        (if i ∈ huge f L then 1 else 0) ∧
      (i ∈ large f → Covers G f s S i (cutoff e L) U) ∧
      (∀ x ∈ U, Full G f x) := by
  classical
  by_cases hi : i ∈ s.image f
  · let U := (cls f i \ s).filter (Full G f)
    let P := s.filter (fun x => f x = i)
    have a : Disjoint U P := disjoint_left.mpr fun x hx h =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp h).1
    have b : U ∪ P ⊆ cls f i := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (mem_sdiff.mp (mem_filter.mp h).1).1
      exact mem_cls.mpr (mem_filter.mp h).2
    have c := card_le_card b
    rw [card_union_of_disjoint a] at c
    have full (x) (hx : x ∈ U) : Full G f x := (mem_filter.mp hx).2
    refine ⟨U,?_,fun _ => ⟨full,?_⟩,full⟩
    · change U.card + P.card + 2 ≤ _
      simp only [hi,ite_true]
      omega
    intro j R _
    obtain ⟨x,fx,out,fl,tw⟩ := R.some B.good
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_cls.mpr fx,fun xs =>
      out ((B.tr.node j R.paid).1 xs)⟩,fl⟩,tw⟩
  obtain ⟨U,b,c,d⟩ := B.budget roots L i
  have z : pastCount f s i = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    (fun x hx => hi (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)))
  exact ⟨U,by simpa [hi,z] using b,c,d⟩

theorem prefixCover (roots : Roots G f s S) (L : ℕ) :
    ∃ W : Finset V, W.card + s.card ≤ e+4+(e+2)/(L+1) ∧ (∀ w ∈ W, Full G f w) ∧
    (∀ i ∈ large f, ∀ j, Request G f s S i j → cutoff e L < (rest f S j).card →
      ∃ w ∈ W, Twice G f w j) := by
  classical
  choose U bound cover full using B.length_budget roots L
  let W := univ.biUnion U
  have sz : W.card ≤ ∑ i, (U i).card := card_biUnion_le
  have a := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => bound i)
  simp only [sum_add_distrib,past_sum,weight,sum_cls,B.two,B.size] at a
  simp at a
  have := B.rare L
  refine ⟨W,by omega,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
    exact full i w hi
  intro i hi j R n
  obtain ⟨w,mem,tw⟩ := (cover i hi).2 j R n
  exact ⟨w,mem_biUnion.mpr ⟨i,mem_univ _,mem⟩,tw⟩

theorem prefix_bound (roots : Roots G f s S) (L : ℕ) :
    k + (e+1)*s.card ≤ (e+1)*(e+8+10*(L+1)+(e+2)/(L+1))+5 := by
  classical
  obtain ⟨W,sz,full,cover⟩ := B.prefixCover roots L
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
  have cap : (W.biUnion (targets G f)).card + (e+1)*s.card ≤ (e+1)*(e+4+(e+2)/(L+1)) := by

    have t := sum_le_card_nsmul W (fun w => (targets G f w).card)
      (e+1) (fun w hw => B.few_of_full w (full w hw))
    have y := Nat.mul_le_mul_left (e+1) sz
    rw [Nat.mul_add] at y
    refine le_trans ?_ y
    apply Nat.add_le_add_right
    exact card_biUnion_le.trans (by simpa [Nat.mul_comm] using t)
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

