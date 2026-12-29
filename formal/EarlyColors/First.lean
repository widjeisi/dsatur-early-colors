module
public import EarlyColors.Three

@[expose] public section

namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}
  {G : Graph V} {f : V → Fin k} {x y : V}

/-- All histories on a connected graph with an edge have two free introductions. -/
theorem two_free (conn : G.Connected) (two : 2 ≤ Fintype.card V)
    (hf : G.Proper f) {m : ℕ} (r : G.Run f ∅ m) : m+2 ≤ k := by
  have hn : (univ : Finset V).Nonempty :=
    card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨a,_⟩ := hn
  obtain ⟨x,_,_,r1,e1⟩ := G.uncons r (notMem_empty a)
  have one : ({x} : Finset V) ≠ univ := by
    intro e
    have h := congrArg Finset.card e
    rw [card_singleton,card_univ] at h
    omega
  obtain ⟨u,ou,w,hw,edge⟩ := conn {x} (singleton_nonempty _) one
  have wx := mem_singleton.mp hw
  subst w
  simp only [insert_empty_eq] at r1
  obtain ⟨y,_,hy,r2,e2⟩ := G.uncons r1 ou
  have le := (hy.2 u ou).1
  have xy : x ∈ G.N y := by
    by_contra bad
    simp [sat_single,edge,bad] at le
  have free1 : G.price f ∅ x = 0 := by simp [price]
  have free2 : G.price f {x} y = 0 := by simp [price,seen,xy]
  have ne := hf y x xy
  have ct : ((insert y {x} : Finset V).image f).card = 2 := by simp [ne.symm]
  have b := G.cost_bound r2
  omega

theorem disjoint_starts (hf : G.Proper f)
    (xmax : G.First x) (xy : y ∈ G.N x)
    (ymax : ∀ v ∈ G.N x, G.deg v ≤ G.deg y)
    (hard : ∀ m, G.Run f ∅ m → m+2=k) :
    Disjoint (G.N x) (G.N y) ∧ G.deg x + G.deg y ≤ Fintype.card V := by
  have edge := G.symm x y xy
  have hx : G.Choice f ∅ x :=
    ⟨notMem_empty _,fun v _ => ⟨by simp [sat,seen],fun _ => xmax v⟩⟩
  have hy : G.Choice f {x} y := by
    have ne : y ≠ x := fun h => G.loopless x (h ▸ xy)
    refine ⟨by simp [ne],fun u _ => ?_⟩
    by_cases e : x ∈ G.N u
    · exact ⟨by simp [sat_single,edge,e],fun _ => ymax _ (G.symm _ _ e)⟩
    · simp [sat_single,edge,e]
  have dj : Disjoint (G.N x) (G.N y) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨m,r⟩ := G.replay f (insert y {x})
    have lt := G.tight_initial edge ⟨z,hz,hz'⟩ hf r
    have full := hard _ (.step hx (.step hy r))
    have free1 : G.price f ∅ x = 0 := by simp [price]
    have free2 : G.price f {x} y = 0 := by simp [price,seen,edge]
    simp only [insert_empty_eq] at full
    omega
  exact ⟨dj,by unfold deg; rw [← card_union_of_disjoint dj]; exact card_le_univ _⟩

end EarlyColors.Graph
