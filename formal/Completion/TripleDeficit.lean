module
public import Completion.TripleGaps

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

theorem Study.near_dense (D : Study G f x y S d a) (p : PairAt f x y t)
    (one : (cls f t ∩ G.N x).Nonempty) (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    (dense G f t).card ≤ d+a+2 := by
  obtain ⟨c,h,b⟩ := D.pair_sums p one best
  have m (j) (_ : j ∈ (univ : Finset (Fin k))) :
      2 + (if j ∈ dense G f t then 1 else 0) ≤
      edges G f t j + (if j = t then 2 else 0) := by
    split
    · rename_i e
      have := (mem_filter.mp e).2
      omega
    split
    · omega
    rename_i n
    exact D.book.separation p.1 (Ne.symm n)
  have u := sum_le_sum m
  simp only [sum_add_distrib,weight,point] at u
  simp at u
  omega

structure Rich (T : Finset V) (J : V → Finset (Fin k)) (s a : ℕ) : Prop where
  large : 16 ≤ s
  small : 4*a ≤ s
  many : 3*s ≤ 4*T.card
  long : ∀ w ∈ T, 3*s ≤ 4*(J w).card

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

variable (R : Rich T J (d+a) a)
include R

theorem deficit (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) (p : PairAt f x y t) :
    (gapsAt G f T t).card ≤ if t ∈ misses G f x y then 3 else 0 := by
  have c := F.charge D p R.long
  have := R.many
  have := R.large
  split
  · have b := D.book.few_dense p.1 p.2.le
    by_contra! n
    nlinarith [Nat.mul_le_mul (show 8 ≤ 3*(d+a) by omega) (show 4 ≤ (gapsAt G f T t).card by omega)]
  rename_i u
  have one : (cls f t ∩ G.N x).Nonempty := ne_empty_iff_nonempty.mp
    (fun eq => u (mem_filter.mpr ⟨paired_iff.mpr p,eq⟩))
  have := D.near_dense p one best
  by_contra! n
  nlinarith [Nat.mul_le_mul (show 8 ≤ 3*(d+a) by omega) (show 1 ≤ (gapsAt G f T t).card by omega)]

theorem losses (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y)
    (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) :
    (∑ t ∈ paired f x y, (gapsAt G f T t).card) ≤ 3*(d+2*a+4) := by
  have b := sum_le_sum (fun t (h : t ∈ paired f x y) => F.deficit D R best (paired_iff.mp h))
  rw [←sum_filter, sum_const,smul_eq_mul] at b
  have sub : ((paired f x y).filter fun t => t ∈ misses G f x y) ⊆ misses G f x y :=
    fun _ h => (mem_filter.mp h).2
  rw [Nat.mul_comm]
  exact b.trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans (D.miss_count no)))

theorem links (m : w ∈ T) (r : u ∈ T) (ne : w ≠ u)
    (sw : ¬ Twice G f w (f u)) (su : ¬ Twice G f u (f w))
    (old : f w ∈ (S (f u)).image f) :
    u ∉ G.N w ∧ (∃ z ∈ G.N w, f z = f u ∧ z ∈ G.N x ∧ Twice G f z (f w)) ∧
      4 ≤ edges G f (f w) (f u) := by
  have := R.large
  have := R.small
  have := R.long w m
  have := R.long u r
  have off := F.independent D m r sw su (by omega)
  have diff : f u ≠ f w := fun n => ne (F.injective m r n.symm)
  obtain ⟨v,hv,fv⟩ := (F.touch _ m).2.1 _ diff
  have low := (Allocation.single_out D (F.touch _ r).1 (F.touch _ r).2.2).2 v fv
    (fun e => off (e ▸ hv))
  have tw := F.second D m hv low (by rw [fv];exact F.nonroot r)
    (by rw [fv]; exact old) (by rw [fv]; exact F.size r) (by rw [fv];exact sw) (by omega)
  refine ⟨off,⟨v,hv,fv,low,tw⟩,?_⟩
  have p : v ∈ cls f (f u) := mem_cls.mpr fv
  have h (q) (hq : q ∈ cls f (f u)) :
      1 + (if q = v then 1 else 0) ≤ cnt G f q (f w) := by
    split
    · rename_i e
      subst q
      exact two_cnt tw
    exact one_cnt (D.greedy.touch D.book.good (F.nonroot r) old (mem_cls.mp hq))
  have z := sum_le_sum h
  rw [sum_add_distrib,sum_const,F.size r,←sum_filter,filter_eq' _ v,ite_eq_left p] at z
  rw [swap]
  simpa [edges] using z

end Family
end EarlyColors.Graph.Growth
