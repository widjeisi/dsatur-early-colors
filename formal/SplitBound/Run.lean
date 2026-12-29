module
public import SplitBound.Suffix

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

variable {f : V p → Fin (p.m+1)} (hf : (g p).Proper f)

theorem gain {f : V p → Fin (p.m+1)} {s : Finset (V p)} {v : V p}
    (free : ∃ i ∈ s.image f, i ∉ (g p).seen f s v) :
    ((insert v s).image f).card = (s.image f).card + (g p).price f s v := by
  obtain ⟨i,ii,mi⟩ := free
  have h : (s.image f \ (g p).seen f s v).Nonempty := ⟨i,mem_sdiff.mpr ⟨ii,mi⟩⟩
  rw [image_insert]
  by_cases b : f v ∈ s.image f
  · simp [Graph.price,b]
  simp [Graph.price,h,b]

include hf

/-- After the first clique, y may or may not have had its colour
repeated. Count distinct colours, not the number of moves. -/
theorem finish (s : Finset (V p)) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    {n : ℕ} (run : (g p).Run f (insert y s) n) :
    p.m+1 ≤ n + ((insert y s).image f).card := by
  by_cases done : T p ⊆ s
  · have eq : allB p ⊆ s := by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact sub (mem_insert_self _ _)
      rcases mem_union.mp a with b|b
      · exact sub (mem_insert_of_mem b)
      exact done b
    have le := card_le_card (image_subset_image (f := f) (eq.trans (subset_insert y s)))
    rw [card_image_of_injOn (onB hf),all_card] at le
    omega
  obtain ⟨u,hu,off⟩ := not_subset.mp done
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v,m,pick,more,total⟩ := (g p).uncons run (u := t i) (by simp [off])
  have ht := pickT hf sub inside i off pick
  have rem : v ∉ s := fun h => pick.1 (mem_insert_of_mem h)
  have incl : insert v s ⊆ allB p := insert_subset
    (mem_insert_of_mem (mem_union_right _ ht)) inside
  have h₀ : (r 0 : V p) ∈ ready p := by simp [ready,R]
  have blocked : f (r 0) ∉ (g p).seen f (insert y s) v := by
    intro bad
    obtain ⟨w,hw,eq⟩ := mem_image.mp bad
    obtain ⟨ed,a⟩ := mem_inter.mp hw
    rcases mem_insert.mp a with rfl|b
    · exact (hf y (r 0) (by change r 0 ∈ nbr (y : V p); simp [nbr,R])) eq.symm
    have z := onB hf (inside b) (inside (sub h₀)) eq
    subst w
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    change r 0 ∈ nbr (t j) at ed
    simp [nbr,W,R,D,T,C] at ed
  have a := gain (f := f) (s := insert y s) (v := v)
    ⟨f (r 0),mem_image_of_mem _ (mem_insert_of_mem (sub h₀)),blocked⟩
  rw [insert_comm] at more a
  have ih := finish (insert v s) (sub.trans (subset_insert _ _)) incl more
  omega
termination_by (allB p).card - s.card
decreasing_by have := card_insert_of_notMem rem; have := card_le_card incl; omega

theorem start (s : Finset (V p)) (sub : s ⊆ front p) (hy : y ∈ s)
    {n : ℕ} (run : (g p).Run f (insert x s) n) :
    p.m+1 ≤ n + ((insert x s).image f).card := by
  have F := first_frame p
  by_cases done : front p ⊆ s
  · have eq := Subset.antisymm sub done
    subst s
    unfold front at run ⊢
    rw [insert_comm] at run ⊢
    exact finish hf (ready p) Subset.rfl (by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_union_left _ a)) run
  obtain ⟨u,hu,no⟩ := not_subset.mp done
  have ux : u ∉ insert x s := by
    simp only [mem_insert,not_or]
    exact ⟨fun e => F.notB (e ▸ hu),no⟩
  obtain ⟨v,m,pick,more,total⟩ := (g p).uncons run ux
  have hv := F.pick hf sub hy hu no pick
  have rem : v ∉ s := fun h => pick.1 (mem_insert_of_mem h)
  have nv : v ≠ y := fun e => rem (e.symm ▸ hy)
  have blocked : f x ∉ (g p).seen f (insert x s) v := by
    intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_inter.mp hw
    rcases mem_insert.mp b with z|z
    · exact F.apart v hv nv (z ▸ a)
    exact x_blocked hf (mem_image.mpr ⟨w,sub z,e⟩)
  have a := gain (f := f) (s := insert x s) (v := v)
    ⟨f x,mem_image_of_mem _ (mem_insert_self _ _),blocked⟩
  rw [insert_comm] at more a
  have inc : insert v s ⊆ front p := insert_subset hv sub
  have ih := start (insert v s) inc (mem_insert_of_mem hy) more
  omega
termination_by (front p).card - s.card
decreasing_by have := card_insert_of_notMem rem; have := card_le_card inc; omega

theorem cost (n : ℕ) (run : (g p).Run f ∅ n) : n+2 = p.m+1 := by
  have F := first_frame p
  obtain ⟨v,a,hv,r1,e1⟩ := (g p).uncons run (notMem_empty x)
  have ev := F.head hv
  subst v
  change (g p).Run f {x} a at r1
  obtain ⟨u,b,hu,r2,e2⟩ := (g p).uncons r1 (u := y) (by simp)
  have eu := F.second_choice hu
  subst u
  have p0 : (g p).price f ∅ x = 0 := by simp [Graph.price]
  have p1 : (g p).price f {x} y = 0 := by
    have e := (g p).symm _ _ F.edge
    simp [Graph.price,Graph.seen,e]
  have hi := (g p).cost_bound r2
  have two : (({y,x} : Finset (V p)).image f).card = 2 := by simp [hf x y F.edge]
  rw [Finset.pair_comm] at r2 hi two
  have lo := start hf {y} (singleton_subset_iff.mpr F.inB) (mem_singleton_self _) r2
  omega

end V
end EarlyColors.SplitBound
