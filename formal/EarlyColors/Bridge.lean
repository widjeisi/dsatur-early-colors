module
public import EarlyColors.Squares
public import EarlyColors.Frame

@[expose] public section
namespace EarlyColors.Bridge
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

abbrev V := Fin 14

def nb (v : V) : Finset V :=
  ([{1,2,3},{0,4,5},{0,3,6},{0,2,10},{1,5,6},{1,4,6},{2,4,5},
    {8,9,10},{7,11,12},{7,10,13},{3,7,9},{8,12,13},{8,11,13},{9,11,12}] :
      List (Finset V))[v.val]'(by change v.val < 14; omega)

def G : Graph V := ⟨nb,by decide +kernel,by decide +kernel⟩

def paint (v : V) : Fin 3 :=
  ([0,1,2,1,0,2,1, 1,0,2,0,1,2,0] : List (Fin 3))[v.val]'(by change v.val < 14; omega)

def ρ (v : V) := 13 - v.val

theorem injective : Function.Injective ρ := by unfold Function.Injective; decide +kernel
theorem cubic : ∀ u, G.deg u = 3 := by decide +kernel
theorem colored : G.Proper paint := by unfold Proper; decide +kernel

theorem chromatic {k : ℕ} {f : V → Fin k} (ok : G.Proper f) : 3 ≤ k := by
  have tri : G.Clique {0,2,3} := by unfold Clique; decide +kernel
  have sz : ({0,2,3} : Finset V).card = 3 := by decide +kernel
  exact sz ▸ G.clique_bound ok tri

theorem first (f : V → Fin 3) : G.Top f ∅ ρ 0 := by
  refine ⟨⟨notMem_empty _,fun u _ => ⟨by simp [sat,seen],fun _ => by rw [cubic,cubic]⟩⟩,?_⟩
  intro u _ ne _ _
  exact (by decide +kernel : ∀ z : V, z ≠ 0 → ρ z < ρ 0) u ne

theorem second (f : V → Fin 3) : G.Top f {0} ρ 1 := by
  have e : (0:V) ∈ G.N 1 := by decide +kernel
  refine ⟨⟨by decide,fun u _ => ⟨?_,fun _ => by rw [cubic,cubic]⟩⟩,?_⟩
  · rw [sat_single,sat_single,ite_eq_left e]; split <;> omega
  intro u out ne _ _
  rw [mem_singleton] at out
  exact (by decide +kernel : ∀ z : V, z ≠ 0 → z ≠ 1 → ρ z < ρ 1) u out ne

theorem third (f : V → Fin 3) : G.Top f {1,0} ρ 2 := by
  have low : ∀ u, (G.N u ∩ ({1,0} : Finset V)).card ≤ 1 := by decide +kernel
  have pos : 1 ≤ G.sat f {1,0} 2 :=
    card_pos.mpr ⟨f 0,mem_image.mpr ⟨0,by decide +kernel,rfl⟩⟩
  refine ⟨⟨by decide,fun u _ => ⟨card_image_le.trans ((low u).trans pos),
    fun _ => by rw [cubic,cubic]⟩⟩,?_⟩
  intro u out ne _ _
  simp only [mem_insert,mem_singleton] at out
  exact (by decide +kernel : ∀ z : V, ¬ (z=1 ∨ z=0) → z ≠ 2 → ρ z < ρ 2) u out ne

theorem early {f : V → Fin 3} (ok : G.Proper f) : G.price f {1,0} 2 = 1 := by
  have same : f 1 = f 6 := G.twins ok (A:={4,5}) (by unfold Clique; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d1 : f 2 ≠ f 1 := by rw [same]; exact ok 6 2 (by decide +kernel)
  have d0 : f 2 ≠ f 0 := ok 0 2 (by decide +kernel)
  have d : f 1 ≠ f 0 := ok 0 1 (by decide +kernel)
  have set : G.N 2 ∩ ({1,0} : Finset V) = {0} := by decide +kernel
  have room : (image f {1,0} \ G.seen f {1,0} 2).Nonempty :=
    ⟨f 1,by simp [seen,set,d]⟩
  exact ite_eq_left (show f 2 ∉ image f {1,0} ∧ (image f {1,0} \ G.seen f {1,0} 2).Nonempty from ⟨by simp [d0,d1],room⟩)

theorem cost {f : V → Fin 3} {m : ℕ} (ok : G.Proper f) (r : G.Ranked f ρ ∅ m) : m = 1 := by
  obtain ⟨x,_,hx,t1,e1⟩ := ranked_head r (by decide +kernel)
  have ex := top_unique hx (first f)
  subst x
  obtain ⟨y,_,hy,t2,e2⟩ := ranked_head t1 (by decide +kernel)
  have ey := top_unique hy (second f)
  subst y
  obtain ⟨z,_,hz,t3,e3⟩ := ranked_head t2 (by decide +kernel)
  have ez := top_unique hz (third f)
  subst z
  have lim := G.cost_bound (erase_ranks t2)
  have d : f 1 ≠ f 0 := ok 0 1 (by decide +kernel)
  have size : (image f {1,0}).card = 2 := by simp [d]
  have p1 : G.price f ∅ 0 = 0 := by simp [price]
  have p2 : G.price f {0} 1 = 0 := by simp [price,seen,show (0:V) ∈ G.N 1 by decide +kernel]
  simp only [insert_empty_eq] at lim e1 e2 e3
  have p3 := early ok
  omega

theorem contrast : G.ExactBudget ρ 3 1 ∧
    ∃ r : V → ℕ, Function.Injective r ∧ G.ExactBudget r 3 0 := by
  have no : ¬ ∃ g : V → Fin 2, G.Proper g := by
    rintro ⟨g,hg⟩; have := chromatic hg; omega
  obtain ⟨m,hr⟩ := G.ranked_replay paint ∅ injective
  obtain ⟨q,b,r,hq,play,inj,_,lim⟩ := regular (G:=G) (k:=3) le_rfl
    (fun u v => (cubic u).trans (cubic v).symm) ⟨paint,colored⟩ no
  have eq : b=0 := by omega
  exact ⟨⟨fun _ _ h => chromatic h,⟨paint,colored,(cost colored hr) ▸ hr⟩,
    fun _ h _ g => (cost h g).ge⟩,r,inj,fun _ _ h => chromatic h,
    ⟨q,hq,eq ▸ play⟩,fun _ _ _ _ => Nat.zero_le _⟩
end EarlyColors.Bridge
