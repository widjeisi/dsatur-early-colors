module
public import Completion.Spread

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 2000000
variable {x y : V} {d a : ℕ}

theorem conc_arith {b n : ℕ} (le : a ≤ d)
    (h : k ≤ (d+a)+4+cutoff (d+a) (Nat.sqrt (d+a+2))+
      ((a+1)*(d+a+4+Nat.sqrt (d+a+2))+(d-a)*(a+b+2+Nat.sqrt (d+a+2)))) (sz : n = d+a) :
    k+2*a^2+2*a*b ≤ 2*a*n+n*b+remainder n := by
  subst n
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
  subst d
  rw [Nat.add_sub_cancel_left] at h
  unfold cutoff at h
  unfold remainder
  set z := Nat.sqrt (a+r+a+2)
  zify at h ⊢
  have p : (0:ℤ) ≤ a := by positivity
  have q : (0:ℤ) ≤ r := by positivity
  have u : (0:ℤ) ≤ z := by positivity
  ring_nf at h ⊢
  nlinarith [mul_nonneg p u,mul_nonneg q u]

theorem Study.concentration (D : Study G f x y S d a)
    (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) (le : a ≤ d) :
    let n := d+a
    let b := (bulk f {y,x} (G.N x)).card
    k+2*a^2+2*a*b ≤ 2*a*n+n*b+remainder n := by
  let n := d+a
  obtain ⟨W,w,z,full,h⟩ := D.capacity no (Nat.sqrt (n+2))
  have c := target_capacity G full D.max D.low le
  have r := sqrt_div n
  apply conc_arith le _ rfl
  exact h.trans (Nat.add_le_add_left (c.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (w.trans (Nat.add_le_add_left r _)))
    (Nat.mul_le_mul_left _ (z.trans (Nat.add_le_add_left r _))))) _)

theorem Study.other_side (D : Study G f x y S d a)
    (no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) (le : d < a) :
    2*k ≤ (d+a)^2+2*remainder (d+a) := by
  let n := d+a
  obtain ⟨W,w,_,full,h⟩ := D.capacity no (Nat.sqrt (n+2))
  have c : (W.biUnion (targets G f)).card ≤ (d+1)*(d+a+4+Nat.sqrt (n+2)) := by
    have b := w.trans (Nat.add_le_add_left (sqrt_div n) _)
    have m := sum_le_card_nsmul W (fun v => (targets G f v).card)
      (d+1) (fun v hv => by have := local_degree v (full _ hv); have := D.max v;omega)
    exact card_biUnion_le.trans (m.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d+1) b))
  have r := h.trans (Nat.add_le_add_left c _)
  unfold cutoff n at r
  unfold remainder
  nlinarith [Nat.mul_le_mul_right (d+a) le.le,Nat.zero_le a,Nat.zero_le d,
    Nat.zero_le (Nat.sqrt (d+a+2))]

theorem Study.bulkle (D : Study G f x y S d a) : (bulk f {y,x} (G.N x)).card ≤ d+a+2 := by
  exact (card_le_card (show bulk f {y,x} (G.N x) ⊆ large f from fun _ m =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp m).2.2.1⟩)).trans D.book.large_count

theorem Study.square (D : Study G f x y S d a) (lt : (d+a)^2 + 2*remainder (d+a) < 2*k) :
    let n := d+a
    let b := (bulk f {y,x} (G.N x)).card
    (∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x) ∧ a ≤ d ∧
    2*(k:ℝ)+(2*(a:ℝ)+b-n)^2 ≤ (n:ℝ)^2+(b:ℝ)^2+2*(remainder n:ℝ) := by
  have no : ∀ j, PairAt f x y j → ¬ cls f j ⊆ G.N x :=
    fun _ h sub => lt.not_ge (D.lowpair_finite h sub).2
  have le := le_of_not_gt (fun r => lt.not_ge (D.other_side no r))
  refine ⟨no,le,?_⟩
  set b := (bulk f {y,x} (G.N x)).card
  set n := d+a
  have a₀ : (k:ℝ)+2*(a:ℝ)^2+2*a*b ≤ 2*(a:ℝ)*n+(n:ℝ)*b+remainder n := by
    exact_mod_cast D.concentration no le
  linarith
end EarlyColors.Graph.Growth
