module
public import Growth.Counts

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w : V} {i j t : Fin k}

variable [Fintype V] {e : ℕ} {S : Fin k → Finset V}

namespace Book
variable (B : Book G f s S e)
include B

theorem cover : (univ : Finset (Fin k)) ⊆ s.image f ∪ large f ∪ finalPart f s S e ∪
    (pool G f s S).biUnion (targets G f) := by
  classical
  intro j _
  by_cases hj : j ∈ s.image f
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
  by_cases cj : 2 < (cls f j).card
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_univ _,cj⟩)))
  obtain ⟨_,v,eq,L⟩ := B.tr.node j hj
  obtain ⟨i,hi,miss⟩ := L.avail
  by_cases ci : 2 < (cls f i).card
  · obtain ⟨w,fw,out,full,tw⟩ := L.witness B.good hi miss
    have mem : w ∈ pool G f s S := by
      unfold pool
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by rwa [fw]⟩,
        full,j,hj,by rwa [fw],out⟩
    have target : j ∈ targets G f w := by
      unfold targets
      exact mem_filter.mpr ⟨mem_univ _,by rwa [← eq]⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem,target⟩)
  have tail := B.suffix hj eq L hi miss (by omega) (by omega)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,tail⟩))

theorem quadratic : k ≤ 2*e*e+11*e+13 := by
  have cap : ((pool G f s S).biUnion (targets G f)).card ≤ 2*(e+2)*(e+1) := by
    refine card_biUnion_le.trans ?_
    have t := sum_le_card_nsmul (pool G f s S) (fun w => (targets G f w).card)
      (e+1) (fun w hw => B.target_count w hw)
    exact t.trans (by simpa using Nat.mul_le_mul_right (e+1) B.pool_count)
  have a := (card_le_card B.cover).trans (card_union_le _ _)
  have b := card_union_le (s.image f ∪ large f) (finalPart f s S e)
  have c := card_union_le (s.image f) (large f)
  rw [card_univ,Fintype.card_fin] at a
  have t := B.two
  have l := B.large_count
  have r := B.final_count
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at cap ⊢
  omega

end Book
end EarlyColors.Graph.Growth

namespace EarlyColors.Compact
open Finset Graph Graph.Growth
set_option autoImplicit false

/-- A necessary condition for any extremal example, not only a minimum one. -/
theorem growth_lower {k e : ℕ} (hk : 3 ≤ k) (att : Attained k (2*k+e)) :
    k ≤ 2*e*e+11*e+13 := by
  obtain ⟨V,eq,fin,G,size,conn,low,⟨f,hf,_,_⟩,hard⟩ := att
  have linked : G.Connected := by
    intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := conn s hs ne
    exact ⟨v,out,u,hu,G.symm _ _ hv⟩
  have no2 : ¬ ∃ g : V → Fin 2, G.Proper g := by
    rintro ⟨g,hg⟩
    have := low 2 g hg
    omega
  have H : G.Hard f := ⟨hk,linked,no2,hf,hard⟩
  obtain ⟨d,g,s,S,hg,card,tr,initial⟩ := prepare H size
  exact Book.quadratic (show Book G g s S e from ⟨hg,card,tr,initial,size,d⟩)

/-- An explicit modulus for divergence of m(k)-2k. -/
theorem gap_tends_to_infinity (C k : ℕ) (large : 2*C*C+11*C+14 ≤ k) :
    (∃ n, LeastSize k n) ∧ ∀ n, LeastSize k n → 2*k+C < n := by
  have hk : 3 ≤ k := by omega
  refine ⟨exists_least k hk,?_⟩
  intro n hn
  have lo := strong_lower hk hn.1
  let e := n-2*k
  have eq : n = 2*k+e := by unfold e; omega
  have h := growth_lower (e := e) hk (eq ▸ hn.1)
  by_contra bad
  have le : e ≤ C := by omega
  have sq := Nat.mul_le_mul (Nat.mul_le_mul_left 2 le) le
  omega

/-- Integer formulation of the two square-root bounds, including the old +3. -/
theorem growth_bounds {k n : ℕ} (hk : 3 ≤ k) (hn : LeastSize k n) :
    let e := n - 2*k
    3 ≤ e ∧ 8*k+17 ≤ (4*e+11)*(4*e+11) ∧ e ≤ rootUp (4*(k-1)) := by
  obtain ⟨lo,up⟩ := sharp_bounds hk hn
  let e := n-2*k
  have eq : n = 2*k+e := by unfold e; omega
  have h := growth_lower (e := e) hk (eq ▸ hn.1)
  change 3 ≤ e ∧ 8*k+17 ≤ (4*e+11)*(4*e+11) ∧ e ≤ rootUp (4*(k-1))
  have a : (4*e+11)*(4*e+11) = 16*(e*e)+88*e+121 := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,show 4*4 = (16 : ℕ) by decide]
    omega
  rw [a]
  rw [Nat.mul_assoc] at h
  omega

end EarlyColors.Compact

