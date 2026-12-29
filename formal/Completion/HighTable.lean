module
public import Completion.HighLink

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical

def keptJobs (G : Graph V) (f : V → Fin k) (J : V → Finset (Fin k)) (w : V) :=
  (J w).filter (fun t => edges G f (f w) t = 3)

structure Sheet (G : Graph V) (f : V → Fin k) (x y : V) (S : Fin k → Finset V)
    (T : Finset V) (J : V → Finset (Fin k)) (A : Finset (Fin k))
    (W L B : Fin k → V) : Prop where
  job : ∀ j ∈ A, W j ∈ T ∧ j ∈ J (W j) ∧ edges G f (f (W j)) j = 3
  node : ∀ j ∈ A, Opening G f {y,x} S j (L j) (B j)
  clear : ∀ j ∈ A, f (W j) ∉ G.seen f (S j) (L j)
  inside : ∀ j ∈ A, ∀ v, f v = j → v ∈ G.N x ∨ v ∈ G.N y
  half : ∀ j ∈ A, ∃ v ∈ G.N x, ∃ u ∈ G.N y, f v = j ∧ f u = j

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem kept_size (m : w ∈ T) :
    d+a+1 ≤ (keptJobs G f J w).card+trim k (d+a)+2*(a+1)+
      ((paired f x y).filter (fun j => edges G f (f w) j ≠ 3)).card := by
  have sub : J w ⊆ keptJobs G f J w ∪
      (paired f x y).filter (fun j => edges G f (f w) j ≠ 3) := by
    intro j h
    by_cases eq : edges G f (f w) j = 3
    · exact mem_union_left _ (mem_filter.mpr ⟨h,eq⟩)
    have p := (F.privateFor w m j h).1
    exact mem_union_right _ (mem_filter.mpr
      ⟨paired_iff.mpr ⟨p.paid,le_antisymm p.small (D.book.paid_two p.paid)⟩,eq⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := F.many _ m
  omega

theorem sheet (best : ∀ z ∈ G.N x, G.deg z ≤ G.deg y)
    (big : 3*(d+a)+8 < k)
    (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) :
    ∃ A W L B, Sheet G f x y S T J A W L B ∧
      T.card*(d+a+1) ≤ A.card+3*(d+a)+6+
        T.card*(trim k (d+a)+2*(a+1))+pairErrors G f x y T := by
  classical
  let U := T.biUnion (keptJobs G f J)
  let A := U \ (misses G f x y ∪ (vacant G x y).image f)
  have atJob (j) (m : j ∈ A) :
      ∃ w v u, (w ∈ T ∧ j ∈ J w ∧ edges G f (f w) j = 3) ∧
        Opening G f {y,x} S j v u ∧ f w ∉ G.seen f (S j) v := by
    obtain ⟨w,n,h⟩ := mem_biUnion.mp (mem_sdiff.mp m).1
    obtain ⟨l,r⟩ := mem_filter.mp h
    have p := (F.privateFor w n j l).1
    obtain ⟨v,fv,lock,miss⟩ := p.node
    obtain ⟨u,fu,ne,full⟩ := Rigid.second D.book.good lock (by rw [fv];exact p.small)
    exact ⟨w,v,u,⟨n,l,r⟩,⟨⟨p.paid,le_antisymm p.small (D.book.paid_two p.paid)⟩,fv,
      lock,fu.trans fv,ne,full⟩,miss⟩
  let : Nonempty V := ⟨x⟩
  choose! W L B h using atJob
  have side (j) (m : j ∈ A) (v) (fv : f v = j) : v ∈ G.N x ∨ v ∈ G.N y := by
    by_contra bad
    exact (mem_sdiff.mp m).2 (mem_union_right _ (mem_image.mpr
      ⟨v,mem_sdiff.mpr ⟨mem_univ _,fun e => bad (mem_union.mp e)⟩,fv⟩))
  refine ⟨A,W,L,B,⟨fun j m => (h j m).1,fun j m => (h j m).2.1,
    fun j m => (h j m).2.2,side,?_⟩,?_⟩
  · intro j m
    have p : PairAt f x y j := (h j m).2.1.pair
    have pop : (cls f j ∩ G.N x).Nonempty := ne_empty_iff_nonempty.mp
      (fun a => (mem_sdiff.mp m).2 (mem_union_left _ (mem_filter.mpr ⟨paired_iff.mpr p,a⟩)))
    obtain ⟨v,hv⟩ := pop
    obtain ⟨u,hu,b⟩ := not_subset.mp (no j p)
    exact ⟨v,(mem_inter.mp hv).2,u,(side j m u (mem_cls.mp hu)).resolve_left b,
      mem_cls.mp (mem_inter.mp hv).1,mem_cls.mp hu⟩
  have eq : U.card = ∑ w ∈ T, (keptJobs G f J w).card := by
    apply card_biUnion
    intro w _ v _ ne
    exact disjoint_left.mpr (fun j b c => ne (F.disjoint _ _ _ (mem_filter.mp b).1 (mem_filter.mp c).1))
  have sum := sum_le_sum fun w h => F.kept_size D (w:=w) h
  simp only [sum_add_distrib, sum_const,smul_eq_mul,←eq] at sum
  have lose : U.card ≤ A.card+3*(d+a)+6 := by
    obtain ⟨t,pair,one⟩ := D.pair_meets big
    obtain ⟨_,_,r⟩ := D.pair_sums pair one best
    have := D.miss_count no
    have h := card_image_le (s:=vacant G x y) (f:=f)
    have := card_union_le (misses G f x y) ((vacant G x y).image f)
    have : U.card - (misses G f x y ∪ (vacant G x y).image f).card ≤ A.card := le_card_sdiff _ _
    omega
  unfold pairErrors
  rw [Nat.mul_add T.card (trim _ _),Nat.mul_add T.card (d+a),Nat.mul_add T.card d,Nat.mul_one]
  omega
end Family
end EarlyColors.Graph.Growth
