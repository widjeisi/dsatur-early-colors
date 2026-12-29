module
public import Completion.Guard
@[expose] public section
namespace EarlyColors.Paired.V
open Finset SplitBound Graph
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {p : Par} {e : Bool}

variable {s : Finset (V p)} {f : V p → Fin (p.m+1)} {u : V p}
  {b : Bool} {ρ : V p → ℕ}

theorem sbase (p : Par) : ready p ⊆ allB p := by
  intro u h
  rcases mem_insert.mp h with rfl|a
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ a)

theorem rsub (sub : ready p ⊆ s) : (r 0 : V p) ∈ s := sub (by simp [ready,R])

theorem nearT (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    (g p e).N (t j) ∩ stage e s =
    insert (special p) (if e then insert (mark p) (s.erase (r 0)) else s.erase (r 0)) := by
  have main := main0 p
  have ed : special p ∈ nbr e (t j) := by simp [nbr,main]
  have no : y ∉ nbr e (t j) := by simp [nbr,W,R,D,T,C]
  have yes : mark p ∈ nbr e (t j) := by simp [mark,nbr]
  have minus : r 0 ∉ nbr e (t j) := by simp [nbr,W,R,D,T,C]
  have ok (v : V p) (h : v ∈ s) (ne : v ≠ r 0) : v ∈ nbr e (t j) := by
    have vi : v ≠ t j := fun z => off (z ▸ h)
    have m := inside h
    simp only [allB,mem_insert,mem_union] at m
    simp only [nbr,mem_insert,mem_union,mem_erase]
    grind only
  ext v
  change v ∈ nbr e (t j) ∩ _ ↔ _
  rw [mem_inter,mem_stage]
  cases e <;> simp only [mem_insert,mem_erase,Bool.false_eq_true,ite_true,ite_false] <;> grind

def basis (e : Bool) (s : Finset (V p)) := if e then s else s.erase (r 0)

theorem seenT (good : (g p e).Proper f) (color : e = true → f (mark p) = f (r 0))
    (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    (g p e).seen f (stage e s) (t j) = (basis e s).image f := by
  have eq : f (special p) = f x := (sameZ good _).trans (sameX good).symm
  have xh : x ∈ s.erase (r 0) := mem_erase.mpr ⟨by simp,sub (mem_insert_self _ _)⟩
  have m := mem_image_of_mem f xh
  rw [Graph.seen,nearT inside j off]
  cases e
  · simp [basis,eq,m]
  have h := color rfl
  change (insert (special p) (insert (mark p) (s.erase (r 0)))).image f = s.image f
  rw [image_insert,image_insert,eq,h,← image_insert,insert_erase (rsub sub),insert_eq_of_mem
    (mem_image_of_mem _ (mem_erase.mp xh).2)]

theorem countT (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s) :
    ((g p e).N (t j) ∩ stage e s).card = (basis e s).card+1 := by
  have ns : special p ∉ s := fun h => by simpa [special,allB,W,R,T] using inside h
  have na : mark p ∉ s := fun h => by simpa [mark,allB,W,R,T] using inside h
  rw [nearT inside j off]
  cases e
  · simp [basis,card_insert_of_notMem,ns]
  change (insert (special p) (insert (mark p) (s.erase (r 0)))).card = s.card+1
  rw [card_insert_of_notMem (by simp [mark,special] at *;exact ns),
    card_insert_of_notMem (by simp [na]),card_erase_add_one (rsub sub)]

theorem pick (good : (g p e).Proper f) (color : e = true → f (mark p) = f (r 0))
    (sub : ready p ⊆ s) (inside : s ⊆ allB p) (j : p.T) (off : t j ∉ s)
    (w : (g p e).Win b ρ f (stage e s) u) : u ∈ T p := by
  have bs : basis e s ⊆ s := by cases e <;> simp [basis,erase_subset]
  have size : (g p e).sat f (stage e s) (t j) = (basis e s).card := by
    rw [Graph.sat,seenT good color sub inside j off,card_image_of_injOn]
    exact fun _ a _ b => onB good (inside (bs a)) (inside (bs b))
  have le : s.card ≤ (basis e s).card+1 := by
    cases e
    · exact (card_erase_add_one (rsub sub)).ge
    exact Nat.le_succ _
  have bound := w.sat _ (t_off j off)
  by_contra nt
  rcases guard good sub inside w.out nt with l|⟨l,d⟩
  · omega
  have m := w.margin (t_off j off) (by omega) (c:=1) ((countT sub inside j off).trans_le (by rw [size]))
  rw [degT] at m;omega

theorem special_first {m : ℕ} (good : (g p false).Proper f)
    (run : (g p false).Trace b ρ f (insert x (front p)) m) :
    (g p false).Trace b ρ f (stage false (ready p)) m := by
  have off : special p ∉ insert x (front p) := by simp [special,front,W,R]
  obtain ⟨v,n,w,next,eq⟩ := run.pop off
  have high : (front p).card ≤ (g p false).sat f (insert x (front p)) (special p) := by
    apply low_at _ ((g p false).clique_inj good (is_front p))
    intro v hv
    refine mem_inter.mpr ⟨?_,mem_insert_of_mem hv⟩
    change v ∈ nbr false (special p)
    rcases mem_insert.mp hv with rfl|h
    · simp [nbr]
    rcases mem_union.mp h with h|h
    · simp [nbr,h]
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [nbr,skip_eq]
  have sel : v = special p := by
    by_contra ne
    have lt := high.trans (w.sat _ off)
    have size : (front p).card = (ready p).card := by
      unfold front ready
      rw [card_insert_of_notMem (by simp [W,R]),card_insert_of_notMem (by simp [W,R])]
    have out : v ∉ stage false (ready p) := by
      have := w.out
      simp only [mem_stage,ready,front,mem_insert] at this ⊢
      grind only
    have inc : insert x (front p) ⊆ stage false (ready p) := by
      intro a ha; simp only [mem_stage,ready,front,mem_insert] at ha ⊢;grind only
    have low : (ready p).card ≤ (g p false).sat f (stage false (ready p)) v :=
      size.ge.trans (lt.trans (card_le_card (image_subset_image
        (inter_subset_inter (Subset.refl _) inc))))
    by_cases nt : v ∈ T p
    · obtain ⟨j,_,rfl⟩ := mem_image.mp nt
      have nf : t j ∉ ready p := fun h => out (left_in h)
      have := card_erase_add_one (rsub (s:=ready p) Subset.rfl)
      unfold Graph.sat at low
      rw [seenT good (by simp) Subset.rfl (sbase p) j nf] at low
      have h := low.trans card_image_le
      simp [basis] at h;omega
    have := guard good Subset.rfl (sbase p) out nt
    omega
  subst v
  have pc : (g p false).price f (insert x (front p)) (special p) = 0 :=
    price_used (by rw [show f (special p) = f x from (sameZ good _).trans (sameX good).symm];simp)
  rw [pc,zero_add] at eq
  have s : stage false (ready p) = insert (special p) (insert x (front p)) := by
    ext; simp [mem_stage,ready,front];grind only
  rw [s,eq];exact next
end EarlyColors.Paired.V
