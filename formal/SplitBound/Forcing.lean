module
public import SplitBound.Palette

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

variable {f : V p → Fin (p.m+1)} (hf : (g p).Proper f)
include hf

/-- It suffices to see the colours of all other vertices of the fixed
k-clique. These colours can be supplied by copies. -/
theorem forced {u b : V p} (cover : ∀ a ∈ base p, a ≠ b →
    ∃ v ∈ nbr u, f v = f a) : f u = f b := by
  have eq : (base p).image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p).clique_inj hf (is_base p)),base_card,card_fin])
  obtain ⟨a,ma,ea⟩ := mem_image.mp (eq.symm ▸ mem_univ (f u) : f u ∈ (base p).image f)
  by_cases e : a = b
  · exact ea.symm.trans (congrArg f e)
  obtain ⟨v,hv,ev⟩ := cover _ ma e
  exact False.elim (hf _ _ hv (ev.trans ea))

theorem sameC (i : p.T) : f (c i) = f (t i) := by
  apply forced hf
  intro b mem ne
  refine ⟨b,?_,rfl⟩
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,T]

theorem sameR (i : Fin 6) : f (r i) = f (d i) := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact ⟨o,by simp [nbr],rfl⟩
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · exact ⟨d j,by simp at ne; simp [nbr,D,ne],rfl⟩
  by_cases h : i = 0
  · subst i; exact ⟨c j,by simp [nbr,C],sameC hf j⟩
  exact ⟨t j,by simp [nbr,T,h],rfl⟩

theorem sameZ (i : p.Z) : f (z i) = f o := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact False.elim (ne rfl)
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · by_cases h : j ∈ p.skip i
    · exact ⟨d j,by simp [nbr,h],rfl⟩
    exact ⟨r j,by simp [nbr,h],sameR hf j⟩
  by_cases h : i ∈ p.useMain
  · exact ⟨t j,by simp [nbr,T,h],rfl⟩
  exact ⟨c j,by simp [nbr,C,h],sameC hf j⟩

theorem sameX : f x = f o := by
  have cl : (g p).Clique (A p) := by
    intro b hb e he ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    change e ∈ nbr (a i)
    simp [nbr,he,ne.symm]
  have sub : A p ⊆ (g p).N x := by change A p ⊆ nbr x; intro v hv; simp [nbr,hv]
  symm
  apply Graph.missing hf cl (by simp) sub
  intro bad
  obtain ⟨v,m,e⟩ := mem_image.mp bad
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have ed : z (p.box i) ∈ nbr (a i) := by simp [nbr]
  exact hf _ _ ed ((sameZ hf _).trans e.symm)

def mirror : V p → V p
  | x => o
  | r i => d i
  | v => v

theorem onB : Set.InjOn f (allB p) := by
  have rep (u : V p) (hu : u ∈ allB p) : mirror u ∈ base p ∧ f u = f (mirror u) := by
    cases u <;> simp [allB,W,R,T] at hu <;> simp [base,W,D,T,mirror,sameX hf,sameR hf]
  intro u hu v hv e
  have a := rep _ hu
  have b := rep _ hv
  have z := (g p).clique_inj hf (is_base p) a.1 b.1 (a.2.symm.trans (e.trans b.2))
  change u ∈ allB p at hu
  change v ∈ allB p at hv
  cases u <;> cases v <;> simp [allB,W,R,T] at hu hv <;> simp [mirror] at z ⊢ <;> assumption

theorem x_blocked : f x ∉ (front p).image f := by
  intro h
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  rcases mem_insert.mp hv with rfl|a
  · exact hf x y (by change y ∈ nbr (x : V p); simp [nbr]) eq
  have mb : v ∈ allB p := mem_insert_of_mem (mem_union_left _ a)
  have e := onB hf mb (mem_insert_self _ _) eq
  subst v
  simp [W,R] at a

end V
end EarlyColors.SplitBound
