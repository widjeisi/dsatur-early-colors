module
public import Completion.March
public import SplitBound
@[expose] public section
namespace EarlyColors.SplitBound.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {p : Par} {f : V p → Fin (p.m+1)} {s : Finset (V p)} {u : V p} {b : Bool} {ρ : V p → ℕ}
theorem pickBoth (hf : (g p).Proper f) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    (i : p.T) (out : t i ∉ s) (pick : (g p).Win b ρ f (insert y s) u) : u ∈ T p := by
  have sy : y ∉ s := fun h => (by simpa [allB,W,R,T] using inside h : False)
  have mem : (r 0 : V p) ∈ s := sub (by simp [ready,R])
  have inc : (s.erase (r 0)).image f ⊆ (g p).seen f (insert y s) (t i) := by
    apply image_subset_image
    intro v hv
    obtain ⟨ne,m⟩ := mem_erase.mp hv
    refine mem_inter.mpr ⟨?_,mem_insert_of_mem m⟩
    have vi : v ≠ t i := fun e => out (e ▸ m)
    have h := inside m
    change v ∈ nbr (t i)
    simp only [allB,mem_insert,mem_union] at h
    simp only [nbr,mem_insert,mem_union,mem_erase]
    grind only
  have b := card_le_card inc
  rw [card_image_of_injOn (show Set.InjOn f (s.erase (r 0)) from
    fun _ ha _ hb => onB hf (inside (mem_erase.mp ha).2) (inside (mem_erase.mp hb).2))] at b
  have z : s.card ≤ (g p).sat f (insert y s) (t i) + 1 :=
    (card_erase_add_one mem).symm.le.trans (Nat.add_le_add_right b 1)
  have off : t i ∉ insert y s := by simp [out]
  have le := pick.sat _ off
  by_contra nt
  by_cases nz : u ∈ Z p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp nz
    have := limitZ f sub j
    omega
  obtain ⟨bound,d⟩ := low f sy sub pick.out nt nz
  have few : ((g p).N (t i) ∩ insert y s).card ≤ (g p).sat f (insert y s) (t i) := by
    have m : (g p).N (t i) ∩ insert y s ⊆ s.erase (r 0) := by
      intro v mv
      obtain ⟨a,c⟩ := mem_inter.mp mv
      change v ∈ nbr (t i) at a
      refine mem_erase.mpr ⟨?_,?_⟩
      · rintro rfl;simp [nbr,W,R,D,T,C] at a
      rcases mem_insert.mp c with rfl|e
      · simp [nbr,W,R,D,T,C] at a
      exact e
    exact (card_le_card m).trans b
  have := pick.tight off (by omega) few
  rw [degT] at this
  omega

theorem finishBoth (hf : (g p).Proper f) (s : Finset (V p)) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    {n : ℕ} (run : (g p).Trace b ρ f (insert y s) n) :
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
  obtain ⟨v,m,choice,more,total⟩ := run.pop (u := t i) (by simp [off])
  have ht := pickBoth hf sub inside i off choice
  have rem : v ∉ s := fun h => choice.out (mem_insert_of_mem h)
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
  have ih := finishBoth hf (insert v s) (sub.trans (subset_insert _ _)) incl more
  omega
termination_by (allB p).card - s.card
decreasing_by have := card_insert_of_notMem rem; have := card_le_card incl; omega


theorem costBoth (hf : (g p).Proper f) {m : ℕ} (r : (g p).Trace b ρ f ∅ m) : m+2=p.m+1 := by
  obtain ⟨n,tr,eq⟩ := (first_frame p).block hf (x_blocked hf) r
  have hi := tr.bound
  have low := finishBoth hf (ready p) Subset.rfl (by
    intro v hv
    rcases mem_insert.mp hv with rfl|a
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_union_left _ a)) (n:=n) (by
      unfold ready;rw [insert_comm];exact tr)
  have size : insert y (ready p) = insert x (front p) := insert_comm _ _ _
  rw [size] at low
  have a : ((insert x (front p)).image f).card = (front p).card+1 := by
    rw [image_insert,card_insert_of_notMem (x_blocked hf),card_image_of_injOn ((g p).clique_inj hf (is_front p))]
  omega
end EarlyColors.SplitBound.V
