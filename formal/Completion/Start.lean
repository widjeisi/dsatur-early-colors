module
public import Completion.Statement
public import EarlyColors.Extension
public import EarlyColors.First
@[expose] public section
namespace EarlyColors.Paper
open Graph Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {k : ℕ} {G : Graph V} {f : V → Fin k}

/-- Extend any prescribed proper colouring of the clique, using only
transpositions of the palette of a given total colouring. -/
theorem prescribe (good : G.Proper f) (c : V → Fin k) (U : Finset V)
    (cl : G.Clique U) (pc : G.Partial U c) :
    ∃ g : V → Fin k, G.Proper g ∧ ∀ u ∈ U, g u = c u := by
  induction U using Finset.induction_on with
  | empty => exact ⟨f,good,by simp⟩
  | @insert v S off ih =>
    have inside : S ⊆ insert v S := subset_insert v S
    obtain ⟨g,gg,same⟩ := ih
      (fun a ha b hb => cl a (inside ha) b (inside hb))
      (fun a ha b hb => pc a (inside ha) b (inside hb))
    let σ := Equiv.swap (g v) (c v)
    refine ⟨fun u => σ (g u),fun a b e eq => gg a b e (σ.injective eq),?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl|hs
    · exact Equiv.swap_apply_left _ _
    have adj := cl v (mem_insert_self _ _) u (inside hs) (by rintro rfl; exact off hs)
    have h : g u ≠ c v := by
      rw [same u hs]
      exact pc v (mem_insert_self _ _) u (inside hs) adj
    exact (Equiv.swap_apply_of_ne_of_ne (gg v u adj) h).trans (same u hs)

variable [Fintype V]

/-- Passing between fixed priority orders and all legal ways of resolving ties. -/
theorem extremal_iff (conn : G.Connected) (two : 2 ≤ Fintype.card V) (good : G.Proper f) :
    (∀ ρ : V → ℕ, Function.Injective ρ → priceMin G k false ρ = k-2) ↔
    (∀ g : V → Fin k, G.Proper g → ∀ t, G.Run g ∅ t → t+2=k) := by
  constructor
  · intro price g gg t run
    obtain ⟨ρ,rr,_,inj⟩ := static_iff.mp run
    have le := two_free conn two gg run
    have ex : feasible G k false ρ t := ⟨g,gg,rr.trace⟩
    have b : priceMin G k false ρ ≤ t := (least_spec ⟨_,ex⟩).2 t ex
    rw [price ρ inj] at b
    omega
  intro cost ρ inj
  obtain ⟨t,tg⟩ := G.via false ρ f ∅
  have att : feasible G k false ρ (priceMin G k false ρ) :=
    (least_spec (P:=feasible G k false ρ) ⟨t,f,good,tg⟩).1
  obtain ⟨g,gg,rr⟩ := att
  have eq := cost g gg _ (erase_ranks (rr.original inj))
  omega

theorem precolour {s : ℕ} (H : G.Hard f) (size : Fintype.card V = 2*k+s)
    (big : 10*s+18 ≤ k) :
    ∃ U, G.Clique U ∧ k ≤ U.card + 3*s+6 ∧
    ∀ c : V → Fin k, G.Partial U c →
      ∃ g : V → Fin k, G.Proper g ∧ (∀ v ∈ U, g v = c v) ∧
        ∀ d ρ, ∃ t, G.Trace d ρ g U t ∧ t ≤ 3*s+6 := by
  obtain ⟨U,cl,b,cost⟩ := with_clique H size big
  refine ⟨U,cl,b,?_⟩
  intro c pc
  obtain ⟨g,gg,same⟩ := prescribe H.proper c U cl pc
  refine ⟨g,gg,same,?_⟩
  intro d ρ
  obtain ⟨t,run⟩ := G.via d ρ g U
  exact ⟨t,run,cost d ρ g gg t run⟩

end EarlyColors.Paper
