module
public import EarlyColors.Close

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}

namespace Square
variable (Q : G.Square n p)
include Q

theorem triangle_gap {g : V → Fin 4} (long : 7 ≤ n)
    (xy : y ∈ G.N x) (xz : z ∈ G.N x) (yz : z ∈ G.N y) (ok : G.Proper g) :
    ∃ l r, G.Gap n p {z,y,x} l r ∧ Band p n l r {z,y,x} g ∧ l+2 ≤ r := by
  obtain ⟨i,_,_,rfl⟩ := Q.cover 0 x
  have nearby (u) (e : u ∈ G.N (p i)) : ∃ j, i-2 ≤ j ∧ j ≤ i+2 ∧ j ≠ i ∧ p j = u := by
    rcases (Q.edges _ _).mp e with eq|eq|eq|eq
    · exact ⟨_,by omega,by omega,by omega,eq.symm⟩
    · exact ⟨_,by omega,by omega,by omega,eq.symm⟩
    · exact ⟨_,by omega,by omega,by omega,eq.symm⟩
    exact ⟨_,by omega,by omega,by omega,eq.symm⟩
  obtain ⟨j,jl,jr,ji,rfl⟩ := nearby y xy
  obtain ⟨k,kl,kr,ki,rfl⟩ := nearby z xz
  have close := (Q.adj (i:=j) (j:=k) (by omega) (by omega)).mp yz
  let t := min i (min j k)
  have pi : t ≤ i ∧ i ≤ t+2 := by unfold t; omega
  have pj : t ≤ j ∧ j ≤ t+2 := by unfold t; omega
  have pk : t ≤ k ∧ k ≤ t+2 := by unfold t; omega
  have all (a) (lo : t ≤ a) (hi : a ≤ t+2) : a=i ∨ a=j ∨ a=k := by omega
  have eq : ({p k,p j,p i} : Finset V) = {p t,p (t+1),p (t+2)} := by
    ext u
    simp only [mem_insert,mem_singleton]
    have first := all t (by omega) (by omega)
    have next := all (t+1) (by omega) (by omega)
    have last := all (t+2) (by omega) (by omega)
    have si : i=t ∨ i=t+1 ∨ i=t+2 := by omega
    have sj : j=t ∨ j=t+1 ∨ j=t+2 := by omega
    have sk : k=t ∨ k=t+1 ∨ k=t+2 := by omega
    grind
  rw [eq]
  refine ⟨t+3,t+n-1,⟨Q,?_,by omega,by omega⟩,?_,by omega⟩
  · intro v
    simp only [mem_insert,mem_singleton]
    constructor
    · intro no
      obtain ⟨w,lo,hi,rfl⟩ := Q.cover t v
      have large : t+3 ≤ w := by
        by_contra bad
        rcases (show w=t ∨ w=t+1 ∨ w=t+2 by omega) with h|h|h <;> subst w <;> simp at no
      exact ⟨w,large,by omega,rfl⟩
    rintro ⟨w,lo,hi,rfl⟩
    rintro (e|e|e)
    · have := Q.unique w t (by omega) (by omega) e; omega
    · have := Q.unique w (t+1) (by omega) (by omega) e; omega
    have := Q.unique w (t+2) (by omega) (by omega) e; omega
  have d1 := ok _ _ (Q.consecutive t).1
  have d2 := ok _ _ (Q.consecutive t).2
  have d3 : g (p (t+2)) ≠ g (p (t+1)) :=
    ok _ _ ((Q.edges _ _).mpr (by right; right; left; congr 1; omega))
  refine ⟨_,_,_,d3.symm,d2,d1,?_,?_,?_,.inl ⟨by omega,?_,?_⟩⟩
  · simp only [image_insert,image_singleton]; ext; simp only [mem_insert,mem_singleton]; tauto
  · rw [show t+3-2=t+1 by omega]
  · rw [show t+3-1=t+2 by omega]
  · rw [show t+n-1+1=t+n by omega,Q.next]
  rw [show t+n-1+2=(t+1)+n by omega,Q.next]

variable [Fintype V] {ρ : V → ℕ}

/-- The initial triangle costs zero. An alternative continuation agreeing
    on that triangle can be spliced into the same ranked history. -/
theorem triangle_start {m : ℕ} (hf : G.Proper f) (play : G.Ranked f ρ ∅ m) :
    ∃ x y z, y ∈ G.N x ∧ z ∈ G.N x ∧ z ∈ G.N y ∧
      G.Ranked f ρ {z,y,x} m ∧ m+3 ≤ k ∧
      (∀ q : V → Fin k, (∀ u ∈ ({z,y,x} : Finset V), q u = f u) →
        G.Ranked q ρ {z,y,x} 0 → G.Ranked q ρ ∅ 0) := by
  obtain ⟨x,c,hx,t1,e1⟩ := ranked_head play
    (fun e => notMem_empty (p 0) (e.symm ▸ mem_univ _))
  simp only [insert_empty_eq] at t1
  obtain ⟨i,_,_,xi⟩ := Q.cover 0 x
  have adj : p (i+1) ∈ G.N x := xi ▸ (Q.consecutive i).1
  have outside : p (i+1) ∉ ({x} : Finset V) :=
    fun h => G.loopless _ ((mem_singleton.mp h) ▸ adj)
  obtain ⟨y,d,hy,t2,e2⟩ := ranked_head t1 (fun e => outside (by rw [e]; simp))
  have yx : x ∈ G.N y := by
    by_contra bad
    have lim := (hy.1.2 _ outside).1
    simp [sat_single,bad,G.symm _ _ adj] at lim
  have xy := G.symm _ _ yx
  obtain ⟨v,vx,vy⟩ := Q.shared xy
  have vo : v ∉ ({y,x} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|e)
    · exact G.loopless _ (e ▸ vy)
    exact G.loopless _ (e ▸ vx)
  obtain ⟨z,r,hz,t3,e3⟩ := ranked_head t2 (fun e => vo (by rw [e]; simp))
  have pair : ({y,x} : Finset V) ⊆ G.N v := insert_subset (G.symm _ _ vy)
    (singleton_subset_iff.mpr (G.symm _ _ vx))
  have dxy := hf x y xy
  have high := (hz.1.2 v vo).1
  rw [sat,seen,inter_eq_right.mpr pair] at high
  have two : (image f {y,x}).card = 2 := by simp [dxy]
  rw [two] at high
  have both : ({y,x} : Finset V) ⊆ G.N z := by
    have le : (G.N z ∩ ({y,x} : Finset V)).card ≥ 2 := high.trans card_image_le
    have small : ({y,x} : Finset V).card ≤ 2 := by
      have h := card_insert_le y {x}; rw [card_singleton] at h; omega
    have eq := eq_of_subset_of_card_le (s := G.N z ∩ ({y,x} : Finset V)) inter_subset_right (small.trans le)
    exact eq.symm ▸ (show G.N z ∩ ({y,x} : Finset V) ⊆ G.N z from inter_subset_left)
  have xz := G.symm z x (both (by simp))
  have yz := G.symm z y (both (by simp))
  have free (q : V → Fin k) : G.price q ∅ x = 0 ∧ G.price q {x} y = 0 ∧ G.price q {y,x} z = 0 := by
    simp [price,seen,yx,inter_eq_right.mpr both]
  have lim := G.tight_initial yx ⟨v,vx,vy⟩ hf (erase_ranks t2)
  obtain ⟨f1,f2,f3⟩ := free f
  have er : r=m := by omega
  subst r
  refine ⟨x,y,z,xy,xz,yz,t3,by omega,?_⟩
  intro q eq tail
  have a := top_same (g:=q) hx (by simp)
  have b := top_same (g:=q) hy (fun u hu => eq u (mem_insert_of_mem (mem_insert_of_mem hu)))
  have c := top_same (g:=q) hz (fun u hu => eq u (mem_insert_of_mem hu))
  obtain ⟨x0,y0,z0⟩ := free q
  have step := Ranked.step a.1 a.2 (.step b.1 b.2 (.step c.1 c.2 tail))
  simp only [insert_empty_eq,x0,y0,z0,Nat.zero_add] at step
  exact step

end Square
end EarlyColors.Graph
