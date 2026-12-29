module
public import Completion.PairResult
public import Completion.AllPairs
public import Completion.Rainbow
public import Completion.Residual
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Order.LiminfLimsup
@[expose] public section
noncomputable section
namespace EarlyColors.Paper
open Filter Topology Real Compact Graph Graph.Growth.Rigid Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/- Once a minimum exists this is exactly that number. The value 0 off the
natural domain has no bearing on the limits at infinity. -/
open scoped Classical in
def least (P : ℕ → Prop) : ℕ := if h : ∃ n, P n then Nat.find h else 0
theorem least_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    P (least P) ∧ ∀ n, P n → least P ≤ n := by
  classical
  rw [least,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ hn => Nat.find_min' h hn⟩

def m (k : ℕ) := least (Attained k)
def M (k : ℕ) := least (DropAt k)

def Full (k n : ℕ) : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G : Graph W)
    (f : W → Fin k) (x y : W) (R : Finset W),
    Fintype.card W = n ∧ G.Hard f ∧ (∀ c, ∀ g : W → Fin c, G.Proper g → k ≤ c) ∧
    G.First x ∧ y ∈ G.N x ∧ (∀ v ∈ G.N x, G.deg v ≤ G.deg y) ∧
    Rainbow G k R ∧ x ∈ R ∧ y ∈ R ∧ R.card = k

def mR (k : ℕ) := least (Full k)

theorem least_m {k : ℕ} (h : 3 ≤ k) : LeastSize k (m k) :=
  least_spec ⟨_,upper k h⟩

theorem full_at {k : ℕ} (h : 3 ≤ k) :
    Full k (2*k + rootUp (4*(k-1))) := by
  obtain ⟨p,pm,sz⟩ := parameters (k-1) (by omega)
  have he : p.m+1 = k := by omega
  have hh : 3 ≤ p.m+1 := by omega
  have n : Fintype.card (V p) = 2*k + rootUp (4*(k-1)) := by rw [V.order];omega
  rw [←n,←he]
  have F := V.priority p
  obtain ⟨rx,ry,card,rain⟩ := full_example p
  refine ⟨V p,inferInstance,inferInstance,V.g p,V.paint,V.x,V.y p,_,rfl,⟨hh,?_,?_,V.proper p,
    fun _ hf _ run => V.extremal p hf run⟩,fun _ _ hp => V.chi_lower hp,?_,F.edge,?_,rain,rx,ry,card⟩
  · intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := connected p s hs ne
    exact ⟨v,out,u,hu,(V.g p).symm _ _ hv⟩
  · rintro ⟨g,hg⟩;have := V.chi_lower hg;omega
  · intro v
    by_cases e : v = V.x
    · subst v;exact le_rfl
    exact (F.first _ e).le
  intro v hv
  by_cases e : v = V.y p
  · subst v;exact le_rfl
  exact (F.second _ hv e).le

theorem full_least {k : ℕ} (hk : 3 ≤ k) :
    Full k (mR k) ∧ mR k ≤ 2*k + rootUp (4*(k-1)) := by
  have a := least_spec (P:=Full k) ⟨_, full_at hk⟩
  exact ⟨a.1,a.2 _ (full_at hk)⟩

theorem rigid_finite {k : ℕ} (hk : 3 ≤ k) :
    2*k ≤ mR k ∧ 4*k+4 ≤ (mR k - 2*k + 6)^2 ∧ mR k ≤ 2*k + rootUp (4*(k-1)) := by
  obtain ⟨⟨W,inst,fin,G,f,x,y,R,n,H,low,first,xy,best,rain,rx,ry,card⟩,up⟩ := full_least hk
  have att : Attained k (mR k) := by
    refine ⟨W,inst,fin,G,n,?_,low,⟨f,H.proper,G.replay _ _⟩,H.cost⟩
    intro s hs ne
    obtain ⟨v,out,u,hu,hv⟩ := H.conn s hs ne
    exact ⟨u,hu,v,G.symm _ _ hv,out⟩
  have b := necessary hk att
  have l := near_rainbow (e:=mR k-2*k) (a:=0) H first xy best rain rx ry (by omega) (by omega)
  exact ⟨b,by simpa [pow_two] using l,up⟩

theorem one_edge (k : ℕ) (hk : 6 ≤ k) :
    DropAt k (M k) ∧ m k ≤ M k ∧ M k ≤ 2*k + rootUp (4*(k-1)) := by
  have a := least_spec (P:=DropAt k) ⟨_,V.all_pairs k hk⟩
  exact ⟨a.1,(least_m (by omega : 3 ≤ k)).2 _ (drop_attained a.1),a.2 _ (V.all_pairs k hk)⟩

theorem large (k : ℕ) (hk : 432 ≤ k) :
    m k ≤ 2*k + Nat.sqrt (3*k) + 15 ∧ M k ≤ 2*k + Nat.sqrt (3*k) + 16 := by
  obtain ⟨n,ex,h⟩ := Paired.large_pair k hk
  exact ⟨SplitBound.upper hk (least_m (by omega)),(least_spec (P:=DropAt k) ⟨n,ex⟩).2 n ex |>.trans h⟩

theorem nat_sqrt_bound (n : ℕ) : (Nat.sqrt n : ℝ) ≤ √(n:ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity),pow_two]
  exact_mod_cast Nat.sqrt_le n

theorem ceil_bound {k : ℕ} (hk : 3 ≤ k) :
    (rootUp (4*(k-1)) : ℝ) ≤ 2*√(k:ℝ)+1 := by
  unfold rootUp
  push_cast
  have l := nat_sqrt_bound (4*(k-1)-1)
  have b : ((4*(k-1)-1:ℕ):ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast (by omega : 4*(k-1)-1 ≤ 4*k)
  have r : √((4*(k-1)-1:ℕ):ℝ) ≤ 2*√(k:ℝ) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  linarith

/-- An explicit replacement for the O(k^(1/4)) term. -/
theorem error {k s : ℕ} (hk : 3 ≤ k) (att : Attained k (2*k+s)) :
    √(k:ℝ) ≤ (s:ℝ)+33*√(√(k:ℝ)) := by
  let z := Nat.sqrt k
  let t := Nat.sqrt z
  have h₁ : k < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  have h₂ : z < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have h₃ : (t:ℝ) ≤ √(√(k:ℝ)) := (nat_sqrt_bound z).trans (Real.sqrt_le_sqrt (nat_sqrt_bound k))
  have h₄ : (1:ℝ) ≤ √(√(k:ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow,Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast (by omega : 1 ≤ k)
  by_cases big : z < s
  · have l : k ≤ s*s := h₁.le.trans (Nat.mul_le_mul big big)
    have m : √(k:ℝ) ≤ s := (Real.sqrt_le_left (by positivity)).mpr (by rw [pow_two];exact_mod_cast l)
    linarith
  have d : (s+2)/(t+1) < t+3 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul, Nat.mul_add] at h₂
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h₂ ⊢
    omega
  have l := refined_lower hk att t
  have sq : k ≤ (s+11*t+22)^2 := by
    have a := Nat.mul_le_mul_left (s+1) (show s+8+10*(t+1)+(s+2)/(t+1) ≤ s+11*t+22 by omega)
    nlinarith
  have real : √(k:ℝ) ≤ (s:ℝ)+11*t+22 :=
    (Real.sqrt_le_left (by positivity)).mpr (by exact_mod_cast sq)
  linarith

theorem main_bounds (k : ℕ) (hk : 432 ≤ k) :
    √(k:ℝ) - 33*√(√(k:ℝ)) ≤ (m k:ℝ)-2*k ∧
    (m k:ℝ)-2*k ≤ √3 * √(k:ℝ) + 15 ∧
    (m k:ℝ) ≤ M k ∧ (M k:ℝ)-2*k ≤ √3 * √(k:ℝ) + 16 := by
  have h := least_m (by omega : 3 ≤ k)
  have b := necessary (by omega : 3 ≤ k) h.1
  have e := error (s:=m k-2*k) (by omega : 3 ≤ k)
    (by rw [Nat.add_sub_of_le b];exact h.1)
  rw [Nat.cast_sub b] at e
  push_cast at e
  have r := nat_sqrt_bound (3*k)
  push_cast at r
  rw [Real.sqrt_mul (by norm_num)] at r
  have a : (m k:ℝ) ≤ 2*k+(Nat.sqrt (3*k):ℝ)+15 := by exact_mod_cast (large k hk).1
  have c : (M k:ℝ) ≤ 2*k+(Nat.sqrt (3*k):ℝ)+16 := by exact_mod_cast (large k hk).2
  exact ⟨by linarith, by linarith,by exact_mod_cast (one_edge k (by omega)).2.1,by linarith⟩
end EarlyColors.Paper
end
