module
public import Completion.March
public import EarlyColors.Strong
@[expose] public section
namespace EarlyColors.Example
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- Order: x, y, t, u, w, a, b, c, d. -/
def N (edge : Bool) : Fin 9 → Finset (Fin 9)
  | 0 => if edge then {1,2,3,4,5,6} else {1,3,4,5,6}
  | 1 => {0,2,7,8}
  | 2 => if edge then {0,1,3,7,8} else {1,3,7,8}
  | 3 => {0,2}
  | 4 => {0}
  | 5 => {0,6,7}
  | 6 => {0,5,8}
  | 7 => {1,2,5}
  | 8 => {1,2,6}

def g (b : Bool) : Graph (Fin 9) :=
  ⟨N b,by cases b <;> decide,by cases b <;> decide⟩
def col : Fin 9 → Fin 3
  | 0 | 7 | 8 => 0
  | 2 | 6 => 1
  | _ => 2
theorem ok (b : Bool) : (g b).Proper col := by
  unfold Graph.Proper
  cases b <;> decide

theorem reach (s : Finset (Fin 9)) (h : s.Nonempty) (ne : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (g false).N u, v ∉ s := by
  by_contra no
  have move (u v) (m : u ∈ s) (e : v ∈ (g false).N u) : v ∈ s :=
    by by_contra out;exact no ⟨_,m,_,e,out⟩
  have near : ∀ i, i = 0 ∨ i ∈ (g false).N 0 ∨ i ∈ (g false).N 1 := by decide
  obtain ⟨i,m⟩ := h
  have z : 0 ∈ s := by
    rcases near i with rfl|e|e
    · exact m
    · exact move i _ m ((g false).symm _ _ e)
    exact move 1 _ (move i _ m ((g false).symm _ _ e)) (by decide)
  apply ne
  apply eq_univ_of_forall
  intro i
  rcases near i with rfl|e|e
  · exact z
  · exact move _ _ z e
  exact move _ _ (move 0 1 z (by decide)) e

theorem implicit_edge {f : Fin 9 → Fin 3} (h : (g false).Proper f) : f 0 ≠ f 2 := by
  intro eq
  have a := h 0 1 (by decide)
  have b := h 0 5 (by decide)
  have c := h 0 6 (by decide)
  have d := h 5 6 (by decide)
  have e := h 7 1 (by decide)
  have r := h 7 2 (by decide)
  have s := h 7 5 (by decide)
  have t := h 8 1 (by decide)
  have u := h 8 2 (by decide)
  have v := h 8 6 (by decide)
  omega

theorem extra : ∀ u v, v ∈ (g true).N u ↔ v ∈ (g false).N u ∨
    (u=0 ∧ v=2) ∨ (u=2 ∧ v=0) := by decide
theorem equal (f : Fin 9 → Fin 3) : (g false).Proper f ↔ (g true).Proper f := by
  constructor
  · intro h u v e
    rcases (extra u v).mp e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h u v e
    · exact (implicit_edge h).symm
    exact implicit_edge h
  exact fun h u v e => h _ _ ((extra _ _).mpr (.inl e))

theorem hard {d : Bool} {ρ : Fin 9 → ℕ} {f : Fin 9 → Fin 3}
    (h : (g false).Proper f) {m : ℕ} (r : (g false).Trace d ρ f ∅ m) : m+2 = 3 := by
  have tr := r.two (x:=0) (y:=1) (by decide) (by decide) (by decide)
  have hi := tr.bound
  have n := h 0 1 (by decide)
  rw [show (({1,0} : Finset (Fin 9)).image f).card=2 by simp [n]] at hi
  have o : (2 : Fin 9) ∉ ({1,0} : Finset (Fin 9)) := by decide
  obtain ⟨v,t,w,_,hm⟩ := tr.pop o
  have seen2 : (g false).seen f {1,0} 2 = {f 1} := by
    rw [seen,show (g false).N 2 ∩ {1,0} = {1} from by decide];simp
  have b : (g false).sat f {1,0} 2 = 1 := by rw [Graph.sat,seen2,card_singleton]
  have lt : (g false).sat f {1,0} v ≤ 1 :=
    (show (g false).sat f {1,0} v ≤ _ from card_image_le).trans
      ((by decide : ∀ u, ((g false).N u ∩ {1,0}).card ≤ 1) v)
  have eq : v = 2 := by
    by_contra ne
    have := w.sat _ o
    have deg := w.tight o (by omega) (by rw [b];decide)
    exact ((by decide : ∀ v, v ∉ ({1,0} : Finset (Fin 9)) → v ≠ 2 →
      (g false).deg v < (g false).deg 2) v w.out ne).not_ge deg
  subst v
  have fresh : f 2 ∉ ({1,0} : Finset (Fin 9)).image f := by
    simp [(implicit_edge h).symm,h 1 2 (by decide)]
  have pc : (g false).price f {1,0} 2 = 1 := by
    apply ite_eq_left
    exact ⟨fresh,f 0,mem_sdiff.mpr ⟨by simp,by simp [seen2,n.symm]⟩⟩
  omega

theorem easy (d : Bool) (ρ : Fin 9 → ℕ) : (g true).Trace d ρ col ∅ 0 := by
  obtain ⟨m,r⟩ := (g true).via d ρ col ∅
  have tr := r.two (x:=0) (y:=2) (by decide) (by decide) (by decide)
  obtain ⟨v,t,w,n,eq⟩ := tr.pop (u:=1) (by decide)
  have two := w.sat 1 (by decide)
  have h : (g true).sat col {2,0} 1 = 2 := by decide
  have size : (({2,0} : Finset (Fin 9)).image col).card = 2 := by decide
  have full : (g true).seen col {2,0} v = ({2,0} : Finset (Fin 9)).image col :=
    eq_of_subset_of_card_le (image_subset_image inter_subset_right) (by rw [size,←h];exact two)
  have c := price_all full.symm.subset
  have fresh := (g true).forbid (ok true) {2,0} v
  rw [full] at fresh
  have b := n.bound
  rw [image_insert,card_insert_of_notMem fresh] at b
  have mm : m=0 := by omega
  exact mm ▸ r

theorem nine : DropAt 3 9 := by
  refine ⟨Fin 9,inferInstance,inferInstance,g false,g true,card_fin _,
    ⟨0,2,by decide,by decide,extra⟩,reach,?_,⟨col,ok false⟩,equal,fun _ _ _ hf _ => hard hf,
    fun d ρ _ => ⟨col,ok true,easy d ρ⟩⟩
  intro k f hf
  have b := (g false).clique_bound (A:={0,5,6}) hf (by unfold Clique;decide)
  rwa [show ({0,5,6} : Finset (Fin 9)).card = 3 by decide] at b
end EarlyColors.Example
