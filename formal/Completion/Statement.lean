module
public import Completion.Consequences
public import Completion.Nine
@[expose] public section
noncomputable section
namespace EarlyColors.Paper
open Filter Topology Real Compact Graph Graph.Growth.Rigid Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {W : Type} [DecidableEq W] [Fintype W] {k : ℕ} {G H : Graph W}

/-- No restriction is imposed on the order in which the old colours are tried. -/
def feasible (G : Graph W) (k : ℕ) (d : Bool) (ρ : W → ℕ) (t : ℕ) :=
  ∃ f : W → Fin k, G.Proper f ∧ G.Trace d ρ f ∅ t

def priceMin (G : Graph W) (k : ℕ) (d : Bool) (ρ : W → ℕ) :=
  least (feasible G k d ρ)

theorem prices (pair : G.MaxDrop H k) (d : Bool) (ρ : W → ℕ) (inj : Function.Injective ρ) :
    feasible G k d ρ (k-2) ∧ priceMin G k d ρ = k-2 ∧
    feasible H k d ρ 0 ∧ priceMin H k d ρ = 0 := by
  obtain ⟨_,_,_,⟨f,h⟩,_,high,low⟩ := pair
  obtain ⟨t,run⟩ := G.via d ρ f ∅
  have b := least_spec (P:=feasible G k d ρ) ⟨t,f,h,run⟩
  obtain ⟨u,hu,rr⟩ := b.1
  have a : priceMin G k d ρ = k-2 := by
    unfold priceMin
    have := high d ρ u hu _ rr
    omega
  have good := low d ρ inj
  have c := least_spec (P:=feasible H k d ρ) ⟨0,good⟩
  exact ⟨by rw [←a];exact b.1,a,good,Nat.eq_zero_of_le_zero (c.2 _ good)⟩

/-- The order minimum for one specified degree convention. -/
def single (d : Bool) (k n : ℕ) := ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G H : Graph W),
  Fintype.card W = n ∧
  (∃ x y, x ≠ y ∧ x ∉ G.N y ∧ ∀ u v, v ∈ H.N u ↔
    v ∈ G.N u ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x)) ∧
  (∀ s : Finset W, s.Nonempty → s ≠ univ → ∃ u ∈ s, ∃ v ∈ G.N u, v ∉ s) ∧
  (∀ c, ∀ f : W → Fin c, G.Proper f → k ≤ c) ∧
  (∃ f : W → Fin k, G.Proper f) ∧
  (∀ f : W → Fin k, G.Proper f ↔ H.Proper f) ∧
  (∀ ρ (f : W → Fin k), G.Proper f → ∀ t, G.Trace d ρ f ∅ t → t+2=k) ∧
  (∀ ρ : W → ℕ, Function.Injective ρ → ∃ f : W → Fin k, H.Proper f ∧ H.Trace d ρ f ∅ 0)

def M₀ (k : ℕ) := least (single false k)
theorem sandwich_of_drop {k : ℕ} (h : 3 ≤ k) (att : DropAt k (M k)) :
    m k ≤ M₀ k ∧ M₀ k ≤ M k := by
  have s : single false k (M k) := by
    obtain ⟨V,i,j,G,H,n,o,c,l,f,e,t,u⟩ := att
    exact ⟨V,i,j,G,H,n,o,c,l,f,e,t false,u false⟩
  have ex := least_spec (P:=single false k) ⟨M k,s⟩
  refine ⟨(least_m (by omega : 3 ≤ k)).2 _ ?_,ex.2 _ s⟩
  obtain ⟨V,i,j,G,_,n,_,c,l,⟨f,hf⟩,_,t,_⟩ := ex.1
  refine ⟨V,i,j,G,n,c,l,⟨f,hf,G.replay _ _⟩,?_⟩
  intro u good m r
  obtain ⟨ρ,rt,_⟩ := static_iff.mp r
  exact t ρ u good _ rt.trace

theorem sandwich {k : ℕ} (h : 6 ≤ k) : m k ≤ M₀ k ∧ M₀ k ≤ M k :=
  sandwich_of_drop (by omega) (one_edge k h).1

theorem limits_original :
    1 ≤ liminf (normExcess M₀) atTop ∧
    liminf (normExcess M₀) atTop ≤ limsup (normExcess M₀) atTop ∧
    limsup (normExcess M₀) atTop ≤ √3 :=
  asymptotic (fun _ hk => sandwich (by omega))

theorem theta (g : ℕ → ℕ) (h : ∀ k, 432 ≤ k → m k ≤ g k ∧ g k ≤ M k) :
    ∀ᶠ (k : ℕ) in atTop, √(k:ℝ)/2 ≤ (g k:ℝ)-2*k ∧ (g k:ℝ)-2*k ≤ 3*√(k:ℝ) := by
  have t := (Real.tendsto_sqrt_atTop.comp sqrtInf).eventually (eventually_ge_atTop (66:ℝ))
  have s := sqrtInf.eventually (eventually_ge_atTop (16:ℝ))
  refine ((t.and s).and (eventually_ge_atTop 432)).mono ?_
  intro k a
  obtain ⟨⟨q,v⟩,hk⟩ := a
  change (66:ℝ) ≤ √(√(k:ℝ)) at q
  change (16:ℝ) ≤ √(k:ℝ) at v
  obtain ⟨l,_,_,r⟩ := main_bounds k hk
  have x : (m k:ℝ) ≤ g k := by exact_mod_cast (h _ hk).1
  have y : (g k:ℝ) ≤ M k := by exact_mod_cast (h _ hk).2
  have z : √(3:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  constructor
  · nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (k:ℝ))]
  nlinarith

theorem minimum_three : m 3 = 9 ∧ M 3 = 9 := by
  have a := least_m (show 3 ≤ 3 by decide)
  have b : m 3 = 9 := Nat.le_antisymm (a.2 _ exact_three.1) (exact_three.2 _ a.1)
  have t := least_spec (P:=DropAt 3) ⟨_,Example.nine⟩
  exact ⟨b,Nat.le_antisymm (t.2 _ Example.nine) (exact_three.2 _ (drop_attained t.1))⟩

theorem minimum_three_all : m 3 = 9 ∧ M₀ 3 = 9 ∧ M 3 = 9 := by
  obtain ⟨a,b⟩ := minimum_three
  obtain ⟨l,u⟩ := sandwich_of_drop (k:=3) (by decide)
    (by rw [b]; exact Example.nine)
  exact ⟨a,by omega,b⟩

theorem compact_both (p : Params) (d : Bool) (ρ : V p → ℕ)
    (f : V p → Fin (p.m+1)) (h : (V.g p).Proper f) (n : ℕ)
    (tr : (V.g p).Trace d ρ f ∅ n) : n+2=p.m+1 :=
  V.maximum (V.priority p) h (V.blocked h) tr
end EarlyColors.Paper
end
