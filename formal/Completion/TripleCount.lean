module
public import Completion.Selection

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1800000
variable {x y : V} {d a L : ℕ} {W : Finset V} {J : V → Finset (Fin k)}

def triples (f : V → Fin k) (s X : Finset V) :=
  (bulk f s X).filter (fun i => (cls f i).card = 3)

theorem Study.trip_count (D : Study G f x y S d a) :
    2*(bulk f {y,x} (G.N x)).card ≤ d+a+2+(triples f {y,x} (G.N x)).card := by
  let s : Finset V := {y,x}
  let X := G.N x
  have h (i : Fin k) (_ : i ∈ univ) :
      2 + (if i ∈ bulk f s X then 2 else 0) ≤ (cls f i).card +
      (if i ∈ s.image f then 1 else 0) + (if i ∈ triples f s X then 1 else 0) := by
    split
    · rename_i hit
      have big := (mem_filter.mp hit).2.2.1
      by_cases m : (cls f i).card = 3
      · rw [ite_eq_left (show i ∈ triples f s X from mem_filter.mpr ⟨hit,m⟩)]
        omega
      omega
    split
    · rename_i m
      obtain ⟨v,_,fv⟩ := mem_image.mp m
      have pos : 0 < (cls f i).card := card_pos.mpr ⟨v,mem_cls.mpr fv⟩
      omega
    rename_i n
    have := D.book.paid_two n
    omega
  have z := sum_le_sum h
  have two : (s.image f).card = 2 := D.book.two
  simp only [sum_add_distrib,weight,sum_cls,two,D.book.size] at z
  simp at z
  change 2*(bulk f s X).card ≤ d+a+2+(triples f s X).card
  omega

def outsideTriples (f : V → Fin k) (s X W : Finset V) :=
  W.filter (fun v => f v ∉ triples f s X)

theorem Allocation.outside (h : Allocation G f s S e L W J) (B : Book G f s S e) (X : Finset V) :
    (outsideTriples f s X W).card + (triples f s X).card ≤ e+2+(e+2)/(L+1) := by
  let Z := outsideTriples f s X W
  have m (i : Fin k) (_ : i ∈ univ) :
      pastCount f Z i + 2 + (if i ∈ triples f s X then 1 else 0) ≤ (cls f i).card +
        (if i ∈ s.image f then 1 else 0) + (if i ∈ huge f L then 1 else 0) := by
    split
    · rename_i hit
      have size := (mem_filter.mp hit).2
      have empty : pastCount f Z i = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨vZ,fv⟩ := mem_filter.mp hv
        exact (mem_filter.mp vZ).2 (fv.symm ▸ hit)
      omega
    have sub : pastCount f Z i ≤ pastCount f W i :=
      card_le_card (filter_subset_filter _ (filter_subset _ W))
    have := h.limit i
    omega
  have z := sum_le_sum m
  simp only [sum_add_distrib,weight,past_sum,sum_cls,B.two,B.size] at z
  simp at z
  have := B.rare L
  change Z.card + _ ≤ _
  omega

theorem Allocation.one (h : Allocation G f s S e L W J) (hL : 1 ≤ L) {X : Finset V}
    (hit : i ∈ triples f s X) : pastCount f W i ≤ 1 := by
  have a := h.limit i
  obtain ⟨b,c⟩ := mem_filter.mp hit
  have no := (mem_filter.mp b).2.1
  have small : i ∉ huge f L := fun m => by have := (mem_filter.mp m).2; omega
  rw [ite_eq_right no,ite_eq_right small] at a
  omega

theorem Study.pair_meets (D : Study G f x y S d a) (big : 3*(d+a)+8 < k) :
    ∃ t, PairAt f x y t ∧ (cls f t ∩ G.N x).Nonempty := by
  classical
  by_contra! no
  let s : Finset V := {y,x}
  let X := G.N x
  have aux (i : Fin k) (_ : i ∈ univ) :
      pastCount f X i + 2 ≤ (cls f i).card +
      (if i ∈ s.image f then 2 else 0) + (if i ∈ large f then 2 else 0) := by
    have := disjoint_counts f X ∅ i
    split
    · omega
    rename_i h
    split
    · omega
    rename_i n
    have t : PairAt f x y i := ⟨h,le_antisymm (le_of_not_gt
      (fun a => n (mem_filter.mpr ⟨mem_univ _,a⟩))) (D.book.paid_two h)⟩
    have p : pastCount f X i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      exact (ne_empty_iff_nonempty.mpr (show (cls f i ∩ G.N x).Nonempty from ⟨v,mem_inter.mpr ⟨mem_cls.mpr b,a⟩⟩)) (no i t)
    rw [t.2,p]
  have h := sum_le_sum aux
  have two : (s.image f).card = 2 := D.book.two
  simp only [sum_add_distrib,weight,past_sum,sum_cls,two,D.book.size] at h
  simp at h
  have := D.book.large_count
  have : X.card = k+d := D.dx
  omega

def vacant (G : Graph V) (x y : V) := univ \ (G.N x ∪ G.N y)

theorem Study.vacancy (D : Study G f x y S d a) :
    (vacant G x y).card + G.deg y = k+a := by
  unfold vacant
  rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint D.apart,
    card_univ,D.book.size,←deg,D.dx,←deg]
  have := D.low y D.xy
  omega

theorem Study.pair_sums (D : Study G f x y S d a) (pair : PairAt f x y t)
    (one : (cls f t ∩ G.N x).Nonempty) (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    ∃ c, (∑ i, edges G f t i) + 2 = 2*k+c ∧ c+(vacant G x y).card ≤ d+a+2 := by
  have h (i : Fin k) (_ : i ∈ univ) : 2 ≤ edges G f t i + (if i = t then 2 else 0) := by
    split
    · omega
    rename_i m
    exact D.book.separation pair.1 (Ne.symm m)
  have lo := sum_le_sum h
  simp only [sum_add_distrib,point] at lo
  simp at lo
  have le : 2*k ≤ (∑ i, edges G f t i) + 2 := by omega
  obtain ⟨c,u⟩ := Nat.exists_eq_add_of_le le
  refine ⟨c,u,?_⟩
  obtain ⟨r,h⟩ := one
  obtain ⟨m,n⟩ := mem_inter.mp h
  obtain ⟨v,hv,ne⟩ := D.book.another pair.1 (mem_cls.mp m)
  have sub : ({r,v} : Finset V) ⊆ cls f t :=
    insert_subset m (singleton_subset_iff.mpr (mem_cls.mpr hv))
  have eq := eq_of_subset_of_card_le sub (by rw [pair.2,card_pair ne])
  unfold edges at u
  rw [sum_comm] at u
  simp only [sum_cnt,←eq] at u
  rw [sum_insert (by simp [ne]),sum_singleton] at u
  have := D.max v
  have := best r n
  have := D.vacancy
  omega

theorem Study.holes (D : Study G f x y S d a) (big : 3*(d+a)+8 < k)
    (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y) :
    k + (d+a)*(vacant G x y).card ≤ (d+a)^2 + remainder (d+a) := by
  obtain ⟨t,pair,one⟩ := D.pair_meets big
  obtain ⟨c,cost,b⟩ := D.pair_sums pair one best
  let u := Nat.sqrt (d+a+2)
  have h := D.book.weightedBound D.greedy D.roots pair.1 pair.2.le u cost.le
    (d:=d+a) (fun z => (D.max z).trans (by omega))
  have v := Nat.mul_le_mul_left (d+a+1) (sqrt_div (d+a))
  have w := Nat.mul_le_mul_left (d+a+2) b
  unfold cutoff u at h
  unfold remainder
  set z := Nat.sqrt (d+a+2)
  zify at h v w ⊢
  have s : (0:ℤ) ≤ d := by positivity
  have t : (0:ℤ) ≤ a := by positivity
  have r : (0:ℤ) ≤ z := by positivity
  have f₀ : (0:ℤ) ≤ (vacant G x y).card := by positivity
  linarith [mul_nonneg s r,mul_nonneg t r]
end EarlyColors.Graph.Growth
