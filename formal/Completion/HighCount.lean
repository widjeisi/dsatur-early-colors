module
public import Completion.HighSide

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

def margin (k n a : ℕ) := Nat.sqrt (k*((a+4)*(n+1)))+1
noncomputable def trimmed (G : Graph V) (f : V → Fin k) (A : Finset (Fin k))
    (W B P : Fin k → V) (n a : ℕ) :=
  A.filter (fun j => (irregular G f A W B P j).card ≤ margin k n a)
variable {P Q : Fin k → V}
namespace Sheet
variable (H : Sheet G f x y S T J A W L B)
  (U : Sides G f x y A P Q) (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)

include H U F D
theorem charge_bound (n : t ∈ A) :
    (charged G f A W P t).card ≤ (a+1)*(d+a+1) := by
  by_cases full : Full G f (P t)
  swap
  · simp [charged,full]
  let K := T.filter (fun w => Twice G f (P t) (f w))
  have sub : K.image f ⊆ targets G f (P t) := by
    intro j h
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have b := card_le_card sub
  rw [card_image_of_injOn (F.injective.mono (show (↑K : Set V) ⊆ T from
    fun _ m => (mem_filter.mp m).1))] at b
  have size : K.card ≤ a+1 := by
    have := local_degree (P t) full
    have := D.low _ (U.low t n).1
    omega
  have take : charged G f A W P t ⊆ K.biUnion J := by
    intro j h
    obtain ⟨m,_,tw⟩ := mem_filter.mp h
    have job := H.job _ m
    exact mem_biUnion.mpr ⟨W j,mem_filter.mpr ⟨job.1,tw⟩,job.2.1⟩
  have lim := sum_le_card_nsmul K (fun w => (J w).card) (d+a+1) (by
    intro w h
    have m := (mem_filter.mp h).1
    have := card_le_card (F.bills D m)
    have := local_degree w (F.touch _ m).2.1
    have := D.max w
    omega)
  rw [smul_eq_mul] at lim
  exact (card_le_card take).trans (card_biUnion_le.trans (lim.trans (Nat.mul_le_mul_right _ size)))

theorem spent :
    (∑ j ∈ A, (irregular G f A W B P j).card) ≤ k*((a+4)*(d+a+1)) := by
  have le : A.card ≤ k := by simpa using card_le_card (subset_univ A)
  have rev := flipFilter A A (fun j t => j ∈ charged G f A W P t)
  have z : (∑ j ∈ A, (against G f A W P j).card) ≤ A.card *((a+1)*(d+a+1)) := by
    unfold against
    rw [rev]
    have c := sum_le_card_nsmul A
      (fun t => (A.filter (fun j => j ∈ charged G f A W P t)).card) ((a+1)*(d+a+1)) (by
        intro t n
        exact (card_le_card (show _ ⊆ charged G f A W P t from
          fun j h => (mem_filter.mp h).2)).trans (H.charge_bound U F D n))
    exact c
  have each (j) (m : j ∈ A) :
      (irregular G f A W B P j).card ≤ 3*(d+a+1)+(against G f A W P j).card := by
    have o := H.node j m
    have c := D.book.few_dense o.pair.1 o.pair.2.le
    have b := D.book.few_of_full _ o.full
    unfold irregular
    apply (card_union_le _ _).trans
    have := card_union_le (dense G f j) (targets G f (B j))
    omega
  have u := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul] at u
  apply u.trans
  apply le_trans _ (Nat.mul_le_mul_right _ le)
  linarith

theorem trim_size :
    A.card ≤ (trimmed G f A W B P (d+a) a).card+margin k (d+a) a := by
  let L := trimmed G f A W B P (d+a) a
  let M := margin k (d+a) a
  have l : L ⊆ A := filter_subset _ _
  have p (j) (m : j ∈ A \ L) : M ≤ (irregular G f A W B P j).card :=
    le_of_not_ge (fun c => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,c⟩))
  have q := sum_le_sum p
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset l] at q
  have z := q.trans (sum_le_sum_of_subset_of_nonneg (show A \ L ⊆ A from sdiff_subset)
    (fun _ _ _ => Nat.zero_le _))
  have z := z.trans (H.spent U F D)
  have lt : k*((a+4)*(d+a+1)) < M*M := Nat.lt_succ_sqrt _
  change A.card ≤ L.card+M
  by_contra! n
  exact lt.not_ge ((Nat.mul_le_mul_right M (show M ≤ A.card-L.card by omega)).trans z)

end Sheet
end EarlyColors.Graph.Growth
