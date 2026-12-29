module
public import Completion.PairCost

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

variable {x y : V} {d a : ℕ}

structure Study (G : Graph V) (f : V → Fin k) (x y : V)
    (S : Fin k → Finset V) (d a : ℕ) : Prop where
  book : Book G f {y,x} S (d+a)
  greedy : Greedy G f {y,x} S
  roots : Roots G f {y,x} S
  dx : G.deg x = k+d
  max : ∀ z, G.deg z ≤ k+d
  xy : y ∈ G.N x
  apart : Disjoint (G.N x) (G.N y)
  low : ∀ z ∈ G.N x, G.deg z ≤ k+a

theorem investigate (h : G.Hard f) (size : Fintype.card V = 2*k+e) (first : G.First x)
    (edge : y ∈ G.N x) (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    ∃ (g : V → Fin k) (S : Fin k → Finset V) (d a : ℕ),
      e = d+a ∧ 1 ≤ d ∧ Study G g x y S d a := by
  have low := h.large first
  have bd := (prepare h size).1
  have mx := bd x
  obtain ⟨apart,dy⟩ := disjoint_starts h.proper first edge best (h.cost f h.proper)
  have ab := G.symm _ _ edge
  have T := h.starts first edge best
  have tight : Tight G f {y,x} := by
    intro q hq eq m r
    have b := T.block q hq eq m r
    have pair : (({y,x} : Finset V).image q).card = 2 := by simp [(hq y x ab).symm]
    omega
  obtain ⟨g,S,hg,_,tr,roots,cheap⟩ := chooseTrace h.proper tight
  let d := G.deg x - k
  let a := e - d
  have p : G.deg x = k+d := by unfold d;omega
  have z : e = d+a := by unfold a;omega
  have B : Book G g {y,x} S e := by
    refine ⟨hg,by simp [(hg y x ab).symm],tr,?_,size,bd⟩
    intro i hi j hj ne
    obtain ⟨u,hu,iu⟩ := mem_image.mp hi
    obtain ⟨v,hv,jv⟩ := mem_image.mp hj
    refine ⟨u,hu,v,hv,iu,jv,?_⟩
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      first | assumption | exact False.elim (ne (iu.symm.trans jv))
  exact ⟨g,S,d,a,z,by omega,⟨z ▸ B,cheap,roots,p,fun u => (first u).trans_eq p,edge,
    apart,fun u hu => by have := best u hu; omega⟩⟩

def PairAt (f : V → Fin k) (x y : V) (t : Fin k) :=
  t ∉ ({y,x} : Finset V).image f ∧ (cls f t).card = 2

namespace Study
variable (D : Study G f x y S d a)
include D

theorem lowpair_bound (h : PairAt f x y t) (inside : cls f t ⊆ G.N x) (L : ℕ) :
    k ≤ (d+a)+5+cutoff (d+a) L+2*(a+1)+(d+1)*(2*(a+1)+(d+a+2)/(L+1)) := by
  apply D.book.weightedBound D.greedy D.roots h.1 h.2.le L _ D.max
  unfold edges
  rw [sum_comm]
  simp only [sum_cnt]
  have b := sum_le_card_nsmul (cls f t) G.deg (k+a) (fun z hz => D.low z (inside hz))
  rw [h.2] at b
  simp at b
  change (cls f t).sum G.deg + 2 ≤ _
  omega

theorem mixed_bound (h : PairAt f x y t) (one : (cls f t ∩ G.N x).Nonempty)
    (L : ℕ) {c : ℕ} (sum : ∀ z ∈ G.N x, G.deg z+d+2 ≤ k+c) :
    k ≤ (d+a)+5+cutoff (d+a) L+c+(d+1)*(c+(d+a+2)/(L+1)) := by
  apply D.book.weightedBound D.greedy D.roots h.1 h.2.le L _ D.max
  obtain ⟨v,m⟩ := one
  obtain ⟨mv,av⟩ := mem_inter.mp m
  obtain ⟨u,fu,ne⟩ := D.book.another h.1 (mem_cls.mp mv)
  have sub : ({v,u} : Finset V) ⊆ cls f t :=
    insert_subset mv (singleton_subset_iff.mpr (mem_cls.mpr fu))
  have eq := eq_of_subset_of_card_le sub (by rw [h.2,card_pair ne])
  unfold edges
  rw [sum_comm]
  simp only [sum_cnt,←eq]
  rw [sum_insert (by simp [ne]),sum_singleton]
  have := D.max u
  have := sum v av
  omega
end Study
end EarlyColors.Graph.Growth
