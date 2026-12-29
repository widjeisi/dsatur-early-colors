module
public import SplitBound.Priority
public import SplitBound.Forcing

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

variable {f : V p → Fin (p.m+1)} {s : Finset (V p)} {u : V p}

def ready (p : Par) := insert x (W p ∪ R p)

theorem cap (f : V p → Fin (p.m+1)) (u : V p) (D : Finset (V p)) (sub : D ⊆ s)
    (miss : ∀ w ∈ D, w ∉ nbr u) : (g p).sat f s u + D.card ≤ s.card := by
  have b : ((g p).N u ∩ s) ⊆ s \ D := by
    intro w h
    obtain ⟨e,m⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨m,fun hw => miss w hw e⟩
  have le : (g p).sat f s u ≤ (s \ D).card := card_image_le.trans (card_le_card b)
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

theorem limitZ (f : V p → Fin (p.m+1)) (sub : ready p ⊆ s) (j : p.Z) :
    (g p).sat f (insert y s) (z j) + 2 ≤ s.card := by
  let E := insert x ((p.skip j).image (r : Fin 6 → V p))
  have sz : E.card = 3 := by
    unfold E
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ h => r.inj h)]
    simp
  have inc : E ⊆ insert y s := by
    intro w hw
    apply mem_insert_of_mem
    apply sub
    rcases mem_insert.mp hw with rfl|a
    · exact mem_insert_self _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    simp [ready,R]
  have no (v) (hv : v ∈ E) : v ∉ nbr (z j) := by
    rcases mem_insert.mp hv with rfl|a
    · simp [nbr,W]; split_ifs <;> simp [T,C]
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    simp [nbr,W,h]; split_ifs <;> simp [T,C]
  have := cap f (z j) E inc no
  have := card_insert_le y s
  omega

theorem low (f : V p → Fin (p.m+1)) (sy : y ∉ s) (sub : ready p ⊆ s)
    (out : u ∉ insert y s) (nt : u ∉ T p) (nz : u ∉ Z p) :
    (g p).sat f (insert y s) u + 1 ≤ s.card ∧ (g p).deg u < p.m+2*p.h+3 := by
  have no : u ∉ ready p := fun h => out (mem_insert_of_mem (sub h))
  have uy := (mem_insert.mpr.mt out)
  have := p.room
  have := p.high
  have data : y ∉ nbr u ∧ (∃ v ∈ ready p, v ∉ nbr u) ∧ (g p).deg u < p.m+2*p.h+3 := by
    cases u <;> simp [ready,W,R,T,Z] at no nt nz
    · exact False.elim (uy (.inl rfl))
    · exact ⟨by simp [nbr,W,R,D,T,C],⟨x,by simp [ready],by simp [nbr,W,R,D,T,C]⟩,
        by rw [degO]; omega⟩
    · exact ⟨by simp [nbr,A],⟨r 0,by simp [ready,R],by simp [nbr,A]⟩,
        by rw [degA]; omega⟩
    · rename_i i
      exact ⟨by simp [nbr,W,R,D,T,C],⟨r i,by simp [ready,R],by simp [nbr,W,R,D,T,C]⟩,
        by rw [degD]; omega⟩
    · exact ⟨by simp [nbr,W,R,D,T],⟨r 1,by simp [ready,R],by simp [nbr,W,R,D,T]⟩,
        by rw [degC]; omega⟩
    · exact ⟨by simp [nbr],⟨w ⟨0,by omega⟩,by simp [ready,W],by simp [nbr]⟩,
        lt_of_le_of_lt (degL _) (by omega)⟩
  obtain ⟨ny,⟨v,hv,m⟩,d⟩ := data
  have inc : ({y,v} : Finset (V p)) ⊆ insert y s :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (sub hv)))
  have neq : y ≠ v := fun h => sy (h.symm ▸ sub hv)
  have b := cap f u {y,v} inc (by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact ny
    rw [mem_singleton.mp h]; exact m)
  rw [card_pair neq,card_insert_of_notMem sy] at b
  exact ⟨by omega,d⟩

theorem pickT (hf : (g p).Proper f) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    (i : p.T) (out : t i ∉ s) (pick : (g p).Choice f (insert y s) u) : u ∈ T p := by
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
    tauto
  have b := card_le_card inc
  rw [card_image_of_injOn (show Set.InjOn f (s.erase (r 0)) from
    fun _ ha _ hb => onB hf (inside (mem_erase.mp ha).2) (inside (mem_erase.mp hb).2))] at b
  have z : s.card ≤ (g p).sat f (insert y s) (t i) + 1 :=
    (card_erase_add_one mem).symm.le.trans (Nat.add_le_add_right b 1)
  obtain ⟨le,tie⟩ := pick.2 (t i) (by simp [out])
  by_contra nt
  by_cases nz : u ∈ Z p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp nz
    have := limitZ f sub j
    omega
  obtain ⟨bound,d⟩ := low f sy sub pick.1 nt nz
  have := tie (by omega)
  rw [degT] at this
  omega

end V
end EarlyColors.SplitBound
