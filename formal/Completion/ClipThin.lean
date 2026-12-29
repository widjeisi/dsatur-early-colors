module
public import Completion.ClipPaint

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

open scoped Classical
def Several (R : V → V → Prop) (w : V) := ∃ p q, R w p ∧ R w q ∧ p ≠ q

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

variable {B : Finset V} (R : Rich T J (d+a) a)
include R

theorem sparse (sub : B ⊆ T) : (∑ v ∈ B, (G.N v ∩ B).card) ≤ tripleErrors G f T := by
  have h (w) (m : w ∈ B) : G.N w ∩ B ⊆ T.filter (fun v => ¬ Regular G f w v) := by
    intro v hv
    obtain ⟨e,n⟩ := mem_inter.mp hv
    refine mem_filter.mpr ⟨sub n,?_⟩
    rintro ⟨_,s,t,_⟩
    have := R.long _ (sub m)
    have := R.long _ (sub n)
    have := R.large
    exact F.independent D (sub m) (sub n) s t (by omega) e
  exact (sum_le_sum (fun w m => card_le_card (h w m))).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

theorem retain (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (sub : B ⊆ T) (pop : ∀ w ∈ B, ∃ r, ReprFor G f J w r)
    (b : ℕ) (lim : tripleErrors G f T < b^2) :
    ∃ U ⊆ B, CompleteAcross G (ReprFor G f J) U ∧ B.card ≤ U.card+2*b := by
  obtain ⟨U,Z,r,p,u,z,c,across,rp,safe⟩ := pair_labels G _ B pop
  refine ⟨U,u,across,?_⟩
  by_contra! bad
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < Z.card by omega)
  have le : b ≤ (Z.erase v).card := by rw [card_erase_of_mem m];omega
  obtain ⟨q,col,good⟩ := sparse_labels G B (Z.erase v)
    ((F.sparse D R sub).trans_lt (lim.trans_le (Nat.pow_le_pow_left le _)))
  obtain ⟨w,n,h⟩ := F.free_count D chi sub Z z p rp safe q (fun w h =>
    (mem_erase.mp (col w h)).2) good v m
  exact (mem_erase.mp (col w n)).1 h

omit D R in
theorem many_edges (m : w ∈ B) (n : u ∈ B) (sub : B ⊆ T)
    (ac : CompleteAcross G (ReprFor G f J) B)
    (a : Several (ReprFor G f J) w) (b : Several (ReprFor G f J) u) :
    ¬ Regular G f w u := by
  rintro ⟨ne,_,_,eq⟩
  obtain ⟨p,q,hp,hq,pq⟩ := a
  obtain ⟨r,z,hr,hz,rz⟩ := b
  have two (v) (h : ReprFor G f J w v) : 2 ≤ cnt G f v (f u) :=
    two_cnt ⟨r,ac _ m _ n ne _ h _ hr,z,ac _ m _ n ne _ h _ hz,rz,hr.2.1,hz.2.1⟩
  have := three_count (G:=G) (j:=f u) hp.2.1 hq.2.1 (rfl : f w = f w) pq hp.1.symm hq.1.symm
  have := two _ hp
  have := two _ hq
  have := one_cnt ((F.touch _ (sub m)).2.1 (f u) (fun h => ne (F.injective (sub m) (sub n) h.symm)))
  omega

omit D R in
theorem multi_bound (sub : B ⊆ T) (ac : CompleteAcross G (ReprFor G f J) B) :
    (B.filter (Several (ReprFor G f J))).card ^ 2 ≤ tripleErrors G f T := by
  let U := B.filter (Several (ReprFor G f J))
  have t : U ⊆ T := (filter_subset _ _).trans sub
  have c (w) (m : w ∈ U) : U ⊆ T.filter fun v => ¬ Regular G f w v := by
    intro v h
    exact mem_filter.mpr ⟨t h,F.many_edges (mem_filter.mp m).1 (mem_filter.mp h).1
      sub ac (mem_filter.mp m).2 (mem_filter.mp h).2⟩
  have u := sum_le_sum fun w m => card_le_card (c w m)
  rw [sum_const, smul_eq_mul] at u
  rw [pow_two]
  exact u.trans (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => Nat.zero_le _))

theorem lost (b : ℕ) (small : b ≤ 3*(d+a)/4)
    (lim : pairErrors G f x y T < b^2) :
    (T.filter fun w => ¬ ∃ r, ReprFor G f J w r).card ≤ b := by
  let U := T.filter fun w => ¬ ∃ r, ReprFor G f J w r
  have sub : U ⊆ T := filter_subset _ _
  have c (w) (m : w ∈ U) : J w ⊆ (paired f x y).filter (fun j => edges G f (f w) j ≠ 3) := by
    intro j h
    have p := (F.privateFor w (sub m) j h).1
    refine mem_filter.mpr ⟨paired_iff.mpr ⟨p.paid,le_antisymm p.small (D.book.paid_two p.paid)⟩,?_⟩
    intro eq
    obtain ⟨r,a,_⟩ := F.can_keep D (sub m) h eq
    exact (mem_filter.mp m).2 ⟨r,a⟩
  have l (w) (m : w ∈ U) : b ≤ (J w).card := by have := R.long w (sub m);omega
  have u := sum_le_sum fun w h => (l w h).trans (card_le_card (c w h))
  rw [sum_const,smul_eq_mul] at u
  have val : U.card*b ≤ pairErrors G f x y T :=
    u.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  change U.card ≤ b
  by_contra! bad
  rw [pow_two] at lim
  exact lim.not_ge ((Nat.mul_le_mul_right b bad.le).trans val)
end Family
end EarlyColors.Graph.Growth
