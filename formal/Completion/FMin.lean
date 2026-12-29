module
public import Completion.FShape
@[expose] public section
noncomputable section
namespace EarlyColors.Flex
open Graph Finset Paper
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {k : ℕ}

/-- If both is false only compare initial degrees. -/
def Drops (G H : Graph V) (k : ℕ) (both : Bool) : Prop :=
  (∃ a y, a ≠ y ∧ a ∉ G.N y ∧ ∀ u v, v ∈ H.N u ↔
    v ∈ G.N u ∨ (u = a ∧ v = y) ∨ (u = y ∧ v = a)) ∧
  (∀ f : V → Fin k, G.Proper f ↔ H.Proper f) ∧
  ∀ d : Bool, d = false ∨ both = true →
    (∀ ρ (f : V → Fin k), G.Proper f → ∀ n, G.Trace d ρ f ∅ n → n+2=k) ∧
    ∀ ρ, Function.Injective ρ → ∃ f : V → Fin k, H.Proper f ∧ H.Trace d ρ f ∅ 0

def InClass (G : Graph V) (k : ℕ) : Prop :=
  (∃ q, Nonempty (Shape G k q)) ∧
  (∀ c, ∀ f : V → Fin c, G.Proper f → k ≤ c) ∧ ∃ f : V → Fin k, G.Hard f

def restricted (kind : Option Bool) (k n : ℕ) : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G : Graph W),
  Fintype.card W = n ∧ InClass G k ∧
  ∀ both, kind = some both → ∃ H, Drops G H k both

def star (kind : Option Bool) (k : ℕ) := least (restricted kind k)
abbrev ms := star none
abbrev ms₀ := star (some false)
abbrev ms₂ := star (some true)

theorem plain (h : InClass G k) : Compact.Attained k (Fintype.card V) := by
  obtain ⟨_,low,f,hf⟩ := h
  refine ⟨V,inferInstance,inferInstance,G,rfl,?_,low,⟨f,hf.proper,G.replay _ _⟩,hf.cost⟩
  intro s hs ne
  obtain ⟨v,o,u,hu,hv⟩ := hf.conn s hs ne
  exact ⟨u,hu,v,G.symm _ _ hv,o⟩

theorem base_pair (p : Par) (long : 2*p.h*(p.h+7) < p.m) :
    (Flex.V.g p false).MaxDrop (Flex.V.g p true) (p.m+1) := by
  have := p.high
  let j : p.T := ⟨0,by omega⟩
  refine ⟨⟨Flex.V.mark p,Flex.V.y,by simp [Flex.V.mark],?_,Flex.V.one⟩,Flex.V.connected p,?_,
    ⟨Flex.V.paint j,Flex.V.proper j⟩,Flex.V.same_palette,fun _ _ _ hf _ run => Flex.V.high hf run,Flex.V.low long⟩
  · change Flex.V.mark p ∉ Flex.V.nbr false Flex.V.y
    simp [Flex.V.nbr,Flex.V.mark,Flex.V.W,Flex.V.R,Flex.V.Z]
  intro c f hf
  rw [← Flex.V.base_card p]
  exact (Flex.V.g p false).clique_bound hf (Flex.V.is_base p)

theorem upperStar (p : Par) (long : 2*p.h*(p.h+7) < p.m) :
    restricted (some true) (p.m+1) (2*(p.m+1)+(4*p.h+15)) := by
  obtain ⟨edge,c,low,⟨f,hf⟩,same,high,cheap⟩ := base_pair p long
  refine ⟨Flex.V p,inferInstance,inferInstance,Flex.V.g p false,Flex.V.order p,
    ⟨⟨2,⟨Flex.V.layout p⟩⟩,low,f,⟨by have := p.room;omega,?_,?_,hf,?_⟩⟩,?_⟩
  · intro s hs ne
    obtain ⟨u,hu,v,hv,out⟩ := c s hs ne
    exact ⟨v,out,u,hu,(Flex.V.g p false).symm _ _ hv⟩
  · rintro ⟨g,h⟩
    have := low _ _ h
    have := p.room
    omega
  · intro g good n r
    obtain ⟨ρ,rt,_⟩ := static_iff.mp r
    exact high false ρ g good _ rt.trace
  exact fun _ _ => ⟨Flex.V.g p true,edge,same,fun d _ => ⟨high d,cheap d⟩⟩

theorem weaken {n : ℕ} (h : restricted (some true) k n) : restricted (some false) k n := by
  obtain ⟨W,i,j,G,sz,g,E⟩ := h
  obtain ⟨H,ed,same,p⟩ := E true rfl
  refine ⟨W,i,j,G,sz,g,fun b hb => ⟨H,ed,same,?_⟩⟩
  intro d _
  exact p d (.inr rfl)

theorem forget {n : ℕ} (h : restricted (some false) k n) : restricted none k n := by
  obtain ⟨W,i,j,G,sz,g,_⟩ := h
  exact ⟨W,i,j,G,sz,g,fun _ h => by contradiction⟩

theorem unrestricted {n : ℕ} (h : restricted (some true) k n) : DropAt k n := by
  obtain ⟨W,i,j,G,sz,⟨_,low,f,hf⟩,E⟩ := h
  obtain ⟨H,ed,same,p⟩ := E true rfl
  refine ⟨W,i,j,G,H,sz,ed,?_,low,⟨f,hf.proper⟩,same,
    fun d => (p d (.inr rfl)).1,fun d => (p d (.inr rfl)).2⟩
  intro s hs ne
  obtain ⟨v,o,u,hu,hv⟩ := hf.conn s hs ne
  exact ⟨u,hu,v,G.symm _ _ hv,o⟩

theorem sandwichStar (k : ℕ) (hk : 338 ≤ k) :
    restricted none k (ms k) ∧ ms k ≤ ms₀ k ∧ ms₀ k ≤ ms₂ k ∧
    M k ≤ ms₂ k ∧ ms₂ k ≤ 2*k+Nat.sqrt (8*k/3)+21 := by
  obtain ⟨p,eq,lo,_,_,up⟩ := parameters k hk
  have a := upperStar p lo
  rw [eq] at a
  have h := least_spec (P:=restricted (some true) k) ⟨_,a⟩
  have b := least_spec (P:=restricted (some false) k) ⟨_,weaken h.1⟩
  have c := least_spec (P:=restricted none k) ⟨_,forget b.1⟩
  have t := least_spec (P:=DropAt k) ⟨_,unrestricted h.1⟩
  refine ⟨c.1,c.2 _ (forget b.1),b.2 _ (weaken h.1),t.2 _ (unrestricted h.1),?_⟩
  exact (h.2 _ a).trans (by omega)

theorem starLower (k : ℕ) (hk : 338 ≤ k) :
    m k ≤ ms k ∧ 2*k ≤ ms k ∧ 8*(k-1) ≤ 3*(ms k-2*k+2)^2 := by
  obtain ⟨W,i,j,G,sz,h,_⟩ := (sandwichStar k hk).1
  have att := plain h
  rw [sz] at att
  have lo := Compact.necessary (by omega : 3 ≤ k) att
  obtain ⟨⟨q,⟨P⟩⟩,_,f,hf⟩ := h
  exact ⟨(least_m (by omega)).2 _ att,lo,(barrier hf (s:=ms k-2*k) (by omega) P).1⟩
end EarlyColors.Flex
end
