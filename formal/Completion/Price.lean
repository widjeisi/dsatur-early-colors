module
public import Completion.PairStart
public import Completion.Late
@[expose] public section
namespace EarlyColors.Paired.V
open Finset SplitBound Graph
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+1)} {b : Bool} {ρ : V p → ℕ} {m : ℕ}

theorem distinctColors (hf : (g p e).Proper f) {s : Finset (V p)} (full : allB p ⊆ s) :
    p.m+1 ≤ (s.image f).card := by
  have n := card_le_card (image_subset_image (f:=f) full)
  rwa [card_image_of_injOn (onB hf),all_card] at n

theorem maximal {m : ℕ} (hf : (g p false).Proper f) (s : Finset (V p)) (sub : ready p ⊆ s)
    (inside : s ⊆ allB p) (tr : (g p false).Trace b ρ f (stage false s) m) :
    p.m+1 ≤ m + ((stage false s).image f).card := by
  by_cases full : T p ⊆ s
  · have h : allB p ⊆ s := by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact sub (mem_insert_self _ _)
      rcases mem_union.mp a with c|c
      · exact sub (mem_insert_of_mem c)
      exact full c
    exact (distinctColors hf (h.trans left_in)).trans (Nat.le_add_left _ _)
  obtain ⟨u,hu,off⟩ := not_subset.mp full
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v,n,w,next,eq⟩ := tr.pop (t_off i off)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (pick hf (by simp) sub inside i off w)
  have no : t j ∉ s := fun h => w.out (left_in h)
  have free : f (r 0) ∉ (g p false).seen f (stage false s) (t j) := by
    rw [seenT hf (by simp) sub inside j no]
    intro bad
    obtain ⟨u,hu,e⟩ := mem_image.mp bad
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    exact ne (onB hf (inside h) (inside (rsub sub)) e)
  have a := (show ((stage false s).image f \ (g p false).seen f (stage false s) (t j)).Nonempty from
    ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ (left_in (rsub sub)),free⟩⟩)
  have same : stage false (insert (t j) s) = insert (t j) (stage false s) := by
    ext; simp only [mem_stage,mem_insert];grind only
  have inc : insert (t j) s ⊆ allB p :=
    insert_subset (by simp [allB,T]) inside
  rw [←same] at next
  have ih := maximal hf (insert (t j) s) (sub.trans (subset_insert _ _)) inc next
  rw [same,image_insert] at ih
  by_cases h : f (t j) ∈ (stage false s).image f
  · rw [insert_eq_of_mem h] at ih
    simp [price,h] at eq
    omega
  rw [card_insert_of_notMem h] at ih
  simp [price,h,a] at eq
  omega
termination_by (allB p).card - s.card
decreasing_by have := card_insert_of_notMem no; have := card_le_card inc; omega

theorem high (hf : (g p false).Proper f) (run : (g p false).Trace b ρ f ∅ m) :
    m+2 = p.m+1 := by
  have F := frame p
  obtain ⟨t,r,eq⟩ := F.block hf (x_blocked hf) run
  have a := maximal hf _ Subset.rfl (sbase p) (special_first hf r)
  have h : (stage false (ready p)).image f = (insert x (front p)).image f := by
    have e : f (special p) = f x := (sameZ hf _).trans (sameX hf).symm
    ext i
    simp [stage,ready,front,e];grind only
  have z : ((insert x (front p)).image f).card = (front p).card+1 := by
    rw [image_insert,card_insert_of_notMem (x_blocked hf),card_image_of_injOn ((g p false).clique_inj hf F.cl)]
  rw [h,z] at a
  have c := r.bound
  rw [z] at c
  omega

theorem cheap {m : ℕ} (hf : (g p true).Proper f) (color : f (mark p) = f (r 0)) (j : p.T)
    (ey : f y = f (t j)) (best : ∀ i : p.T, ρ (t i) ≤ ρ (t j)) (inj : Function.Injective ρ)
    (s : Finset (V p)) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    (tr : (g p true).Trace b ρ f (stage true s) m) : m = 0 := by
  by_cases full : T p ⊆ s
  · have h : allB p ⊆ s := by
      intro v hv
      rcases mem_insert.mp hv with rfl|a
      · exact sub (mem_insert_self _ _)
      rcases mem_union.mp a with c|c
      · exact sub (mem_insert_of_mem c)
      exact full c
    have a := distinctColors (s:=stage true s) hf (h.trans left_in)
    have := tr.bound;omega
  obtain ⟨u,hu,off⟩ := not_subset.mp full
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨v,n,w,next,eq⟩ := tr.pop (t_off i off)
  obtain ⟨l,_,rfl⟩ := mem_image.mp (pick hf (fun _ => color) sub inside i off w)
  have no : t l ∉ s := fun h => w.out (left_in h)
  have pc : (g p true).price f (stage true s) (t l) = 0 := by
    by_cases h : t j ∈ s
    · apply price_all
      rw [seenT hf (fun _ => color) sub inside l no]
      have fx : f (special p) = f x := (sameZ hf _).trans (sameX hf).symm
      have xm : x ∈ s := sub (mem_insert_self _ _)
      simp [basis,stage,color,ey,fx,mem_image_of_mem f (rsub sub),mem_image_of_mem f h,mem_image_of_mem f xm]
    have h₁ : (g p true).sat f (stage true s) (t j) = (g p true).sat f (stage true s) (t l) := by
      rw [Graph.sat,Graph.sat,seenT hf (fun _ => color) sub inside j h,seenT hf (fun _ => color) sub inside l no]
    have h₂ : (g p true).key b (stage true s) (t j) = (g p true).key b (stage true s) (t l) := by
      rw [Graph.key,Graph.key,degT,degT,countT sub inside j h,countT sub inside l no]
    have ej := inj (Nat.le_antisymm (best l) (w.rank _ (t_off _ h) h₁ h₂))
    apply price_used
    rw [ej,←ey];exact mem_image_of_mem _ (mem_insert_self _ _)
  have same : stage true (insert (t l) s) = insert (t l) (stage true s) := by
    ext; simp only [mem_stage,mem_insert];grind only
  have inc : insert (t l) s ⊆ allB p := insert_subset (by simp [allB,T]) inside
  rw [←same] at next
  have ih := cheap hf color j ey best inj (insert (t l) s) (sub.trans (subset_insert _ _)) inc next
  omega
termination_by (allB p).card - s.card
decreasing_by have := card_insert_of_notMem no;have := card_le_card inc; omega

theorem low (long : 3*p.h*(2*p.h+3) < p.m) (b : Bool) (ρ : V p → ℕ) (inj : Function.Injective ρ) :
    ∃ f : V p → Fin (p.m+1), (g p true).Proper f ∧ (g p true).Trace b ρ f ∅ 0 := by
  have := p.high
  obtain ⟨j,_,best⟩ := exists_max_image (univ : Finset p.T) (fun i => ρ (t i))
    (show (univ : Finset p.T).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  have hf := proper (e:=true) j
  obtain ⟨m,run⟩ := (g p true).via b ρ (paint j) ∅
  have rt := (sw long).zeroBlock hf (by rfl) (by simp [S,R] : r 0 ∈ S p) (mark_color j) (by
    intro v h b
    rw [smax _ h,degR] at b
    by_cases e : v = r 0
    · subst v; exact ⟨le_rfl,le_rfl⟩
    simp [e] at b) inj run
  have eq : atSet x y (mark p) (special p) (S p) = stage true (ready p) := by
    ext;simp [atSet,begin4,mem_stage,ready,S];grind only
  rw [eq] at rt
  have z := cheap hf (mark_color _) j rfl (fun i => best i (mem_univ _)) inj _ Subset.rfl (sbase p) rt
  exact ⟨_,hf,z ▸ run⟩
end EarlyColors.Paired.V
