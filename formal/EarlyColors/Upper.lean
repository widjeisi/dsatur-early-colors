module
public import EarlyColors.Family

@[expose] public section

namespace EarlyColors.Compact
open Finset
set_option autoImplicit false

/-- Exact integer form of the ceiling of the square root on positive inputs. -/
def rootUp (u : ℕ) := Nat.sqrt (u-1) + 1

theorem rootUp_spec {u : ℕ} (hu : 0 < u) :
    (rootUp u - 1)*(rootUp u - 1) < u ∧ u ≤ rootUp u * rootUp u := by
  have a := Nat.sqrt_le (u-1)
  have b := Nat.lt_succ_sqrt (u-1)
  simp only [Nat.succ_eq_add_one] at b
  simp only [rootUp,Nat.add_sub_cancel]
  omega

theorem parameters (m : ℕ) (hm : 2 ≤ m) :
    ∃ p : Params, p.m = m ∧ p.s + p.q = rootUp (4*m) := by
  let t := Nat.sqrt (m-1)
  have ht : 0 < t := Nat.sqrt_pos.mpr (by omega)
  have h1 : t*t ≤ m-1 := Nat.sqrt_le _
  have h2 : m-1 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h2
  by_cases e : m ≤ t*t+t
  · have cap : m ≤ (t+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
    have rt : t+t = Nat.sqrt (4*m-1) := by
      apply Nat.eq_sqrt.mpr
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    refine ⟨⟨m,t+1,t,hm,by omega,by omega,by omega,cap⟩,rfl,?_⟩
    change t+1+t = Nat.sqrt (4*m-1) + 1
    omega
  · have cap : m ≤ (t+1)*(t+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
    have rt : t+t+1 = Nat.sqrt (4*m-1) := by
      apply Nat.eq_sqrt.mpr
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    refine ⟨⟨m,t+1,t+1,hm,by omega,by omega,by omega,cap⟩,rfl,?_⟩
    change t+1+(t+1) = Nat.sqrt (4*m-1) + 1
    omega

/-- A connected graph, no smaller palette, a feasible optimal trajectory,
    and the cost of *every* optimal trajectory. -/
def Attained (k n : ℕ) : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G : Graph W),
    Fintype.card W = n ∧
    (∀ s : Finset W, s.Nonempty → s ≠ univ → ∃ u ∈ s, ∃ v ∈ G.N u, v ∉ s) ∧
    (∀ c, ∀ f : W → Fin c, G.Proper f → k ≤ c) ∧
    (∃ f : W → Fin k, G.Proper f ∧ ∃ m, G.Run f ∅ m) ∧
    (∀ f : W → Fin k, G.Proper f → ∀ m, G.Run f ∅ m → m+2=k)

theorem connected (p : Params) (s : Finset (V p)) (hs : s.Nonempty) (ss : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (V.g p).N u, v ∉ s := by
  classical
  by_contra bad
  have closed (u v : V p) (hu : u ∈ s) (e : v ∈ V.nbr u) : v ∈ s := by
    by_contra hv
    exact bad ⟨u,hu,v,e,hv⟩
  have xy : V.y p ∈ V.nbr (V.x : V p) := (V.priority p).edge
  have toB (i : Fin p.m) (hy : V.y p ∈ s) : V.b i ∈ s := by
    by_cases h : V.y p = V.b i
    · exact h ▸ hy
    exact closed _ _ hy (V.cliqueB p _ (V.yB p) _ (by simp [V.B]) h)
  have tx : V.x ∈ s := by
    obtain ⟨u,hu⟩ := hs
    have viaY (hy : V.y p ∈ s) : V.x ∈ s :=
      closed _ _ hy ((V.g p).symm _ _ xy)
    cases u with
    | x => exact hu
    | a i => exact closed _ _ hu (by simp [V.nbr])
    | l i => exact closed _ _ hu (by simp [V.nbr])
    | t i => exact closed _ _ hu (by simp [V.nbr])
    | z j => exact viaY (closed _ _ hu (by simp [V.nbr,V.y,V.B]))
    | b i =>
      by_cases h : V.b i = V.y p
      · exact viaY (h ▸ hu)
      exact viaY (closed _ _ hu (V.cliqueB p _ (by simp [V.B]) _ (V.yB p) h))
  have ty := closed _ _ tx xy
  apply ss
  ext u
  simp only [mem_univ,iff_true]
  cases u with
  | x => exact tx
  | a i => exact closed _ _ tx (by simp [V.nbr,V.A])
  | b i => exact toB i ty
  | z j => exact closed _ _ ty (by simp [V.nbr,V.y,V.Z])
  | l i => exact closed _ _ tx (by simp [V.nbr,V.L])
  | t i => exact closed _ _ tx (by simp [V.nbr,V.T])

theorem upper (k : ℕ) (hk : 3 ≤ k) :
    Attained k (2*k + rootUp (4*(k-1))) := by
  obtain ⟨p,pm,sz⟩ := parameters (k-1) (by omega)
  have eq : 2*k + rootUp (4*(k-1)) = Fintype.card (V p) := by
    rw [V.order]; omega
  rw [eq, show k = p.m+1 by omega]
  exact ⟨V p, inferInstance, inferInstance, V.g p, rfl, connected p,
    fun _ _ hf => V.chi_lower hf, ⟨V.paint, V.proper p, (V.g p).replay V.paint ∅⟩,
    fun _ hf _ hr => V.extremal p hf hr⟩

theorem nine : Attained 3 9 := by
  have eq : rootUp (4*(3-1)) = 3 := by
    unfold rootUp
    rw [← show 2 = Nat.sqrt (4*(3-1)-1) from Nat.eq_sqrt.mpr (by decide)]
  simpa [eq] using upper 3 (by decide)
theorem twelve : Attained 4 12 := by
  have eq : rootUp (4*(4-1)) = 4 := by
    unfold rootUp
    rw [← show 3 = Nat.sqrt (4*(4-1)-1) from Nat.eq_sqrt.mpr (by decide)]
  simpa [eq] using upper 4 (by decide)

end EarlyColors.Compact
