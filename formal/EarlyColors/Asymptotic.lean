module
public import EarlyColors.Lower
public import EarlyColors.Upper
@[expose] public section

namespace EarlyColors.Compact
open Finset
set_option autoImplicit false

theorem necessary {k n : ℕ} (hk : 3 ≤ k) (att : Attained k n) : 2*k ≤ n := by
  obtain ⟨V,eq,fin,G,size,conn,low,existsRun,hard⟩ := att
  obtain ⟨f,hf,m,r⟩ := existsRun
  obtain ⟨rank,_,_,inj⟩ := Graph.static_iff.mp r
  have linked : G.Connected := by
    intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := conn s hs ne
    exact ⟨v,out,u,hu,G.symm _ _ hv⟩
  have no2 : ¬ ∃ g : V → Fin 2, G.Proper g := by
    rintro ⟨g,hg⟩
    have := low 2 g hg
    omega
  rw [← size]
  exact Graph.order_lower hk linked no2 hf inj
    (fun g hg c h => hard g hg c (Graph.erase_ranks h))

def LeastSize (k n : ℕ) := Attained k n ∧ ∀ m, Attained k m → n ≤ m

theorem exists_least (k : ℕ) (hk : 3 ≤ k) : ∃ n, LeastSize k n := by
  classical
  let N := 2*k + rootUp (4*(k-1))
  let c := (range (N+1)).filter (Attained k)
  have mem : N ∈ c := mem_filter.mpr ⟨mem_range.mpr (by omega),upper k hk⟩
  obtain ⟨n,hn,mi⟩ := exists_min_image c (fun u => u) ⟨_,mem⟩
  refine ⟨n,(mem_filter.mp hn).2,fun m hm => ?_⟩
  by_cases le : m ≤ N
  · exact mi m (mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩)
  exact (mi _ mem).trans (by change N ≤ m; omega)

theorem bounds {k n : ℕ} (hk : 3 ≤ k) (h : LeastSize k n) :
    2*k ≤ n ∧ n ≤ 2*k + rootUp (4*(k-1)) :=
  ⟨necessary hk h.1,h.2 _ (upper k hk)⟩

theorem error_term {d k : ℕ} (hd : 0 < d) (hk : 3 ≤ k) (big : 4*d*d ≤ k) :
    d*(rootUp (4*(k-1))-1) < k := by
  let a := rootUp (4*(k-1))-1
  have ea : a*a < 4*(k-1) := (rootUp_spec (show 0 < 4*(k-1) by omega)).1
  have pos := Nat.mul_pos hd hd
  have small : (d*a)*(d*a) < k*k := by
    calc
      _ = d*d*(a*a) := by simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      _ < d*d*(4*k) := Nat.mul_lt_mul_of_pos_left (by omega) pos
      _ = 4*d*d*k := by simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      _ ≤ k*k := Nat.mul_le_mul_right _ big
  by_contra e
  have h : k ≤ d*a := Nat.le_of_not_gt e
  exact small.not_ge (Nat.mul_le_mul h h)

/-- Integer epsilon formulation of m(k)/k → 2: for any positive denominator
    d, eventually 0 ≤ (m(k) - 2k)/k < 1/d. -/
theorem asymptotic (d : ℕ) (hd : 0 < d) :
    ∃ N, ∀ k ≥ N, (∃ n, LeastSize k n) ∧
      ∀ n, LeastSize k n → 2*k ≤ n ∧ d*(n-2*k) < k := by
  refine ⟨4*(d+d)*(d+d)+2*d+3,fun k kbig => ?_⟩
  have hk : 3 ≤ k := by omega
  refine ⟨exists_least k hk,fun n h => ?_⟩
  obtain ⟨lo,hi⟩ := bounds hk h
  refine ⟨lo,?_⟩
  have b := error_term (d := d+d) (k := k) (by omega) hk (by omega)
  rw [Nat.add_mul] at b
  have top := Nat.mul_le_mul_left d
    (show n-2*k ≤ (rootUp (4*(k-1))-1)+1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at top
  omega
end EarlyColors.Compact
