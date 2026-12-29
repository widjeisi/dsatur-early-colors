module
public import Completion.JoinMove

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
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

def thinJobs (J : V → Finset (Fin k)) (C : Finset (Fin k)) (T : Finset V) (b : ℕ) :=
  T.filter fun w => b < (J w \ C).card

def quota (k n a size : ℕ) :=
  trim k n+2*(a+1)+(Nat.sqrt (k-size)+1)

def cutCost (k n h : ℕ) :=
  2*maxCross k n + (h+11)*(n+1)+1

structure Joined (G : Graph V) (f : V → Fin k) (x y : V)
    (I U : Finset V) (R : V → V) (Z C : Finset (Fin k)) (Q : Fin k → V) (e : ℕ) : Prop where
  left : I ⊆ U
  right : Z ⊆ C
  through : ∀ w ∈ I, ∀ j ∈ Z, Q j ∈ G.N (R w)
  reaches : ∀ w ∈ I, (paired f x y).card ≤ ((paired f x y).filter (Touch G f (R w))).card + e

namespace Family
variable (F : Family G f x y S (d+a) a T J)
include F

theorem thin_count (C : Finset (Fin k)) :
    (thinJobs J C T (Nat.sqrt (k-C.card)+1)).card ≤ Nat.sqrt (k-C.card)+1 := by
  let e := Nat.sqrt (k-C.card)+1
  let Z := thinJobs J C T e
  have s : Z.biUnion (fun w => J w \ C) ⊆ univ \ C := by
    intro i h
    obtain ⟨w,_,n⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp n).2⟩
  have sum := card_le_card s
  rw [card_biUnion,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at sum
  swap
  · intro w _ u _ n
    exact disjoint_left.mpr (fun i m h => n (F.disjoint _ _ _ (mem_sdiff.mp m).1 (mem_sdiff.mp h).1))
  have q := sum_le_sum fun w (h : w ∈ Z) => (show e ≤ (J w \ C).card from (mem_filter.mp h).2.le)
  rw [sum_const,smul_eq_mul] at q
  have lt : k-C.card < e*e := Nat.lt_succ_sqrt _
  change Z.card ≤ e
  by_contra! h
  exact lt.not_ge ((Nat.mul_le_mul_right e h.le).trans (q.trans sum))

theorem joined (D : Study G f x y S d a) (M : Representatives G f x T J U R)
    (H : TopPairs G f x y S C P Q)
    (enough : Rich T J (d+a) a) (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (cover : Covered G f S P C T J) (small : quota k (d+a) a C.card + 10 ≤ d+a+1)
    (many : maxCross k (d+a)+(d+a)+10 < C.card) :
    ∃ I Z, Joined G f x y I U R Z C Q (radius G f x y T) ∧
      U.card ≤ I.card+(Nat.sqrt (k-C.card)+1)+radius G f x y T ∧
      C.card ≤ Z.card+cutCost k (d+a) (quota k (d+a) a C.card)+radius G f x y T := by
  let n := d+a
  let h := quota k n a C.card
  let l := Nat.sqrt (k-C.card)+1
  let V₀ := U \ thinJobs J C T l
  let E := enoughSpace G C P Q n h
  have u : V₀ ⊆ U := sdiff_subset
  have e : E ⊆ C := (filter_subset _ _).trans (filter_subset _ _)
  have get (w) (m : w ∈ V₀) : d+a+1 ≤ (J w ∩ C).card+h := by
    have b := M.sub (u m)
    have z : (J w \ C).card ≤ l := le_of_not_gt fun t =>
      (mem_sdiff.mp m).2 (mem_filter.mpr ⟨b,t⟩)
    have := card_sdiff_add_card_inter (J w) C
    have := F.many _ b
    change _ ≤ _ + (trim k (d+a)+2*(a+1)+l)
    omega
  obtain ⟨A,K,s,m,bd,ok⟩ := F.cover (R:=R) (Q:=Q) (C:=E) D enough chi (u.trans M.sub)
    (fun w b _ bad => H.can_free F D M cover (u b) (get w b) small many bad)
  let I := V₀ \ A
  let Z := E \ K
  have i : I ⊆ V₀ := sdiff_subset
  have z : Z ⊆ E := sdiff_subset
  refine ⟨I,Z,⟨i.trans u,z.trans e,?_,?_⟩,?_,?_⟩
  · intro w b j r
    by_contra off
    exact (mem_sdiff.mp r).2 (ok w b j ⟨(H.visits _ (e (z r))).pair,.inr ⟨z r,off⟩⟩)
  · intro w b
    have sub : paired f x y ⊆ (paired f x y).filter (Touch G f (R w)) ∪ K := by
      intro j r
      by_cases q : Touch G f (R w) j
      · exact mem_union_left _ (mem_filter.mpr ⟨r,q⟩)
      exact mem_union_right _ (ok w b j ⟨paired_iff.mp r,.inl q⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (m.trans bd) _))
  · have lo : U.card - (thinJobs J C T l).card ≤ V₀.card := le_card_sdiff _ _
    have t : (thinJobs J C T l).card ≤ l := F.thin_count C
    have r : V₀.card-A.card ≤ I.card := le_card_sdiff _ _
    change U.card ≤ I.card+l+_
    omega
  have lo : E.card-K.card ≤ Z.card := le_card_sdiff _ _
  have cost : C.card ≤ E.card+2*maxCross k n+(h+11)*(n+1)+1 := H.space F D cover h
  change C.card ≤ Z.card+cutCost k n h+_
  unfold cutCost
  omega
end Family
end EarlyColors.Graph.Growth
