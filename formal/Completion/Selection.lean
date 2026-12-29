module
public import Completion.TripleDirection

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1800000

def earlyPairs (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V) (e L : ℕ) :=
  univ.filter (fun j => j ∉ s.image f ∧ (cls f j).card = 2 ∧ cutoff e L < (rest f S j).card)

structure Allocation (G : Graph V) (f : V → Fin k) (s : Finset V) (S : Fin k → Finset V)
    (e L : ℕ) (W : Finset V) (J : V → Finset (Fin k)) : Prop where
  mass : k ≤ e+4+cutoff e L+∑ w ∈ W, (J w).card
  size : W.card ≤ e+2+(e+2)/(L+1)
  full : ∀ w ∈ W, Full G f w
  limit : ∀ i, pastCount f W i + 2 ≤ (cls f i).card +
    (if i ∈ s.image f then 1 else 0) + (if i ∈ huge f L then 1 else 0)
  hit : ∀ w, ∀ j ∈ J w, j ∈ earlyPairs f s S e L ∧
    Request G f s S (f w) j ∧ Supports G f S (f w) j w
  sep : ∀ w v j, j ∈ J w → j ∈ J v → w = v

namespace Book
variable (B : Book G f s S e)
include B

theorem enough_pairs (L : ℕ) : k ≤ e+4+cutoff e L+(earlyPairs f s S e L).card := by
  let T := tailSet f s S (cutoff e L)
  have sub : (univ : Finset (Fin k)) ⊆ s.image f ∪ large f ∪ T ∪ earlyPairs f s S e L := by
    intro j _
    simp only [mem_union]
    by_cases hj : j ∈ s.image f
    · exact .inl (.inl (.inl hj))
    by_cases cj : 2 < (cls f j).card
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_univ _,cj⟩)))
    by_cases n : (rest f S j).card ≤ cutoff e L
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,hj,n⟩))
    have := B.paid_two hj
    exact .inr (mem_filter.mpr ⟨mem_univ _,hj,by omega,by omega⟩)
  have m := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (s.image f ∪ large f) T
  have := card_union_le (s.image f) (large f)
  rw [card_univ,Fintype.card_fin] at m
  have := B.two
  have := B.large_count
  have : T.card ≤ cutoff e L := B.tail_size _
  omega

theorem allocate (roots : Roots G f s S) (L : ℕ) :
    ∃ W J, Allocation G f s S e L W J := by
  classical
  choose U bound cover full using B.withinBudget roots L
  let W := univ.biUnion U
  let D := earlyPairs f s S e L
  have card : W.card ≤ ∑ i, (U i).card := card_biUnion_le
  have sum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => bound i)
  simp only [sum_add_distrib,weight,sum_cls,B.two,B.size] at sum
  simp at sum
  have rare := B.rare L
  have existsW (j) (m : j ∈ D) : ∃ w ∈ W,
      Request G f s S (f w) j ∧ Supports G f S (f w) j w := by
    obtain ⟨hj,small,long⟩ := (mem_filter.mp m).2
    obtain ⟨_,v,eq,M⟩ := B.tr.node j hj
    obtain ⟨i,hi,miss⟩ := M.avail
    have big : i ∈ large f := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! lo
      have r := B.suffix hj eq M hi miss lo small.le
      have far : 4*e+5 ≤ cutoff e L := by unfold cutoff;rw [Nat.add_mul];omega
      exact long.not_ge (r.trans far)
    have R : Request G f s S i j := ⟨hj,small.le,hi,v,eq,M,miss⟩
    obtain ⟨w,hw,tw⟩ := (cover i big).2 j R long
    obtain ⟨fl,fw⟩ := full i w hw
    have notIn : w ∉ S j := by
      obtain ⟨u,fu,uv,_⟩ := M.after B.good (i:=i) (by intro e;exact M.fresh (e ▸ hi))
      have adj := (one_of_two (w:=w) v (eq.symm ▸ tw)
        (fun a ha => pair_cases small.le eq (fu.trans eq) uv _ (ha.trans eq))).1
      exact fun h => miss (mem_image.mpr ⟨w,mem_inter.mpr ⟨G.symm _ _ adj,h⟩,fw⟩)
    exact ⟨w,mem_biUnion.mpr ⟨i,mem_univ _,hw⟩,fw.symm ▸ R,rfl,notIn,fl,tw⟩
  have pos : s.Nonempty := by
    by_contra no
    have b := B.two
    simp [not_nonempty_iff_eq_empty.mp no] at b
  obtain ⟨r,_⟩ := pos
  have chooseAll (j : Fin k) : ∃ w, j ∈ D →
      w ∈ W ∧ Request G f s S (f w) j ∧ Supports G f S (f w) j w := by
    by_cases m : j ∈ D
    · obtain ⟨w,h⟩ := existsW j m
      exact ⟨w,fun _ => h⟩
    exact ⟨r,fun h => False.elim (m h)⟩
  choose owner good using chooseAll
  let J (w : V) := D.filter (fun j => owner j = w)
  have total : D.card ≤ ∑ w ∈ W, (J w).card := by
    have sub : D ⊆ W.biUnion J := fun j hj => mem_biUnion.mpr ⟨owner j,(good j hj).1,mem_filter.mpr ⟨hj,rfl⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  refine ⟨W,J, (B.enough_pairs L).trans (Nat.add_le_add_left total _),by omega,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hw
    exact (full i _ m).1
  · intro i
    apply le_trans _ (bound i)
    apply Nat.add_le_add_right
    apply card_le_card
    intro w hw
    obtain ⟨m,fw⟩ := mem_filter.mp hw
    obtain ⟨j,_,a⟩ := mem_biUnion.mp m
    exact ((full j _ a).2.symm.trans fw) ▸ a
  · intro w j m
    obtain ⟨hj,rfl⟩ := mem_filter.mp m
    exact ⟨hj,(good j hj).2⟩
  intro w v j m n
  exact (mem_filter.mp m).2.symm.trans (mem_filter.mp n).2
end Book
end EarlyColors.Graph.Growth
