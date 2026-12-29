module
public import Completion.DelayColors
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace V
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+2)} {P I : Finset (V p)} {v : V p} {d : Bool} {ρ : V p → ℕ} {m : ℕ}

theorem satY (sub : P ⊆ Y p) (i : Fin p.r) :
    (g p e).sat f (insert x P) (y i) = 1 ∧ ((g p e).N (y i) ∩ insert x P).card = 1 := by
  have eq : (g p e).N (y i) ∩ insert x P = {x} := by
    ext b
    change b ∈ nbr e (y i) ∩ insert x P ↔ _
    by_cases h : b = x
    · simp [h,nbr]
    have a : b ∈ P → b ∉ nbr e (y i) := by
      intro m
      obtain ⟨u,_,rfl⟩ := mem_image.mp (sub m)
      simp [nbr,U,W]
    simp [h];tauto
  simp [sat,seen,eq]

theorem satFront (hf : (g p e).Proper f) (sub : P ⊆ Y p) (b : V p) :
    (g p e).sat f (insert x P) b ≤ 1 := by
  have nx : x ∈ nbr e b → ∀ u ∈ P, u ∉ nbr e b := by
    intro hx v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hv)
    cases b <;> cases e <;> simp [nbr,A,Y,L,U,W,O,J] at hx ⊢
  by_cases h : x ∈ nbr e b
  · have m : (g p e).N b ∩ insert x P ⊆ {x} := by
      intro u a
      obtain ⟨hu,p'⟩ := mem_inter.mp a
      rcases mem_insert.mp p' with rfl|r
      · exact mem_singleton_self _
      exact False.elim (nx h u r hu)
    exact (cap_at m).trans_eq (card_singleton _)
  have u : (g p e).seen f (insert x P) b ⊆ {f t} := by
    intro c m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    obtain ⟨adj,r⟩ := mem_inter.mp hv
    rcases mem_insert.mp r with rfl|r
    · exact False.elim (h adj)
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub r)
    exact mem_singleton.mpr (colorY hf i)
  exact (card_le_card u).trans_eq (card_singleton _)

theorem pickY (hf : (g p e).Proper f) (sub : P ⊆ Y p) (miss : P ≠ Y p)
    (act : e = true → p.small = false)
    (win : (g p e).Win d ρ f (insert x P) v) : v ∈ Y p := by
  obtain ⟨b,m,out⟩ := not_subset.mp (show ¬Y p ⊆ P from fun a => miss (Subset.antisymm sub a))
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have off : y i ∉ insert x P := by simp [out]
  have a := satY (f:=f) (e:=e) sub i
  have eq := le_antisymm (win.sat _ off) ((satFront hf sub v).trans_eq a.1.symm)
  have deg := win.tight off eq (a.2.le.trans_eq a.1.symm)
  have vx : v ≠ x := fun e => win.out (mem_insert.mpr (.inl e))
  rw [degY] at deg
  have low := p.low
  have pos := p.pos
  by_cases early : p.small = true
  · have no : e = false := by cases e <;> simp_all
    have empty : P = ∅ := card_eq_zero.mp (by
      have := card_lt_card (show P ⊂ Y p from ⟨sub,fun z => miss (Subset.antisymm sub z)⟩)
      rw [sizeY,p.early early] at this
      omega)
    subst e
    subst P
    rw [a.1] at eq
    change 1 = (g p false).sat f {x} v at eq
    rw [sat_single] at eq
    split at eq
    · rename_i h
      have adj : v ∈ nbr false x := (g p false).symm _ _ h
      cases v <;> simp [nbr,A,Y,L] at adj ⊢ <;>
        simp [degQ,degA,degL,Par.h,early] at deg
    omega
  cases v <;> simp [Y] <;> try contradiction
  all_goals simp [degT,degQ,degZ,degA,degU,degO,degW,degLeaf,degL,Par.h,early] at deg
  all_goals first | omega | split_ifs at deg <;> omega

theorem start (run : (g p e).Trace d ρ f ∅ m) :
    (g p e).Trace d ρ f {x} m ∧ Sync.Before (g p e) d ρ f {x} := by
  obtain ⟨b,n,w,r,h⟩ := run.pop (notMem_empty x)
  have eq := w.head (first p e)
  subst b
  have z : (g p e).price f ∅ x = 0 := by simp [price]
  rw [z,zero_add] at h
  exact ⟨h.symm ▸ r,.step .start w z⟩

theorem front {P : Finset (V p)} (hf : (g p e).Proper f) (sub : P ⊆ Y p)
    (act : e = true → p.small = false)
    (run : (g p e).Trace d ρ f (insert x P) m) (walk : Sync.Before (g p e) d ρ f (insert x P)) :
    (g p e).Trace d ρ f (insert x (Y p)) m ∧ Sync.Before (g p e) d ρ f (insert x (Y p)) := by
  by_cases done : P = Y p
  · subst P; exact ⟨run,walk⟩
  obtain ⟨v,n,w,r,h⟩ := run.pop (u:=z) (by
    simp only [mem_insert,not_or]
    exact ⟨by simp,fun m => by have := sub m; simp [Y] at this⟩)
  have mem := pickY hf sub done act w
  have out := w.out
  have o : v ∉ P := fun h => out (mem_insert_of_mem h)
  have price0 : (g p e).price f (insert x P) v = 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    by_cases openY : P.Nonempty
    · obtain ⟨b,hb⟩ := openY
      obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hb)
      exact price_used (mem_image.mpr ⟨y j,mem_insert_of_mem hb,(colorY hf j).trans (colorY hf i).symm⟩)
    rw [not_nonempty_iff_eq_empty.mp openY]
    apply price_all
    exact image_subset_image (by simp;change x ∈ nbr e (y i);simp [nbr])
  rw [price0,zero_add] at h
  subst n
  have path := Sync.Before.step walk w price0
  rw [insert_comm] at r path
  exact front hf (insert_subset mem sub) act r path
termination_by (Y p).card - P.card
decreasing_by
  have := card_insert_of_notMem o
  have := card_le_card (insert_subset mem sub)
  omega

end V
end EarlyColors.Delay
