module
public import EarlyColors.Triangle

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}

variable [Fintype V] {ρ : V → ℕ}

def ExactBudget (G : Graph V) (ρ : V → ℕ) (k b : ℕ) :=
  (∀ m, ∀ g : V → Fin m, G.Proper g → k ≤ m) ∧
  (∃ g : V → Fin k, G.Proper g ∧ G.Ranked g ρ ∅ b) ∧
  (∀ g : V → Fin k, G.Proper g → ∀ d, G.Ranked g ρ ∅ d → b ≤ d)

namespace Square
variable (Q : G.Square n p)
include Q

theorem multiple (inj : Function.Injective ρ) (rem : n%3=0) : G.ExactBudget ρ 3 0 := by
  obtain ⟨g,ok⟩ := Q.word (k:=3) le_rfl (fun ne => False.elim (ne rem))
  obtain ⟨m,play⟩ := G.ranked_replay g ∅ inj
  obtain ⟨_,_,_,_,_,_,_,lim,_⟩ := Q.triangle_start ok play
  have z : m=0 := by omega
  exact ⟨fun _ _ h => (Q.lower h).1,⟨g,ok,z ▸ play⟩,fun _ _ _ _ => Nat.zero_le _⟩

theorem one (inj : Function.Injective ρ) (rem : n%3=1) : G.ExactBudget ρ 4 0 := by
  obtain ⟨g,ok⟩ := Q.word (k:=4) (by decide) (fun _ => le_rfl)
  obtain ⟨m,play⟩ := G.ranked_replay g ∅ inj
  obtain ⟨x,y,z,xy,xz,yz,_,_,back⟩ := Q.triangle_start ok play
  obtain ⟨l,r,gap,band,_⟩ := Q.triangle_gap (by have := Q.length; omega) xy xz yz ok
  obtain ⟨q,hq,fix,run⟩ := gap.zero band (fun u _ v _ => ok u v) inj rem
  exact ⟨fun _ _ h => (Q.lower h).2 (by omega),⟨q,hq,back q fix run⟩,fun _ _ _ _ => Nat.zero_le _⟩

theorem two (inj : Function.Injective ρ) (rem : n%3=2) : G.ExactBudget ρ 4 1 := by
  have lower (g : V → Fin 4) (hg : G.Proper g) (m) (run : G.Ranked g ρ ∅ m) : 1 ≤ m := by
    by_contra bad
    have zero : m=0 := by omega
    subst m
    obtain ⟨x,y,z,xy,xz,yz,t,_,_⟩ := Q.triangle_start hg run
    obtain ⟨l,r,gap,band,long⟩ := Q.triangle_gap (by have := Q.length; omega) xy xz yz hg
    exact gap.blocked band hg rem long (erase_ranks t)
  obtain ⟨g,ok⟩ := Q.word (k:=4) (by decide) (fun _ => le_rfl)
  obtain ⟨m,play⟩ := G.ranked_replay g ∅ inj
  obtain ⟨_,_,_,_,_,_,_,lim,_⟩ := Q.triangle_start ok play
  have exact' : m=1 := by have := lower g ok m play; omega
  exact ⟨fun _ _ h => (Q.lower h).2 (by omega),⟨g,ok,exact' ▸ play⟩,lower⟩

theorem classification (inj : Function.Injective ρ) :
    G.ExactBudget ρ (if n%3=0 then 3 else 4) (if n%3=2 then 1 else 0) := by
  split_ifs <;> first | exact Q.multiple inj (by omega) | exact Q.one inj (by omega) |
    exact Q.two inj (by omega) | omega

end Square
end EarlyColors.Graph
