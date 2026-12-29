module
public import Completion.FPairGraph
@[expose] public section
namespace EarlyColors.Flex
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace V
variable {p : Par} {e : Bool}

def base (p : Par) := insert o (W p ∪ D p ∪ T p)
def front (p : Par) := insert y (W p ∪ R p)
def allB (p : Par) := insert x (W p ∪ R p ∪ T p)

theorem base_card (p : Par) : (base p).card = p.m+1 := by
  unfold base
  rw [card_insert_of_notMem (by simp [W,D,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,D,T])]
  have := p.room
  have := p.high
  simp
  omega

theorem all_card (p : Par) : (allB p).card = p.m+1 := by
  unfold allB
  rw [card_insert_of_notMem (by simp [W,R,T])]
  repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,R,T])]
  have := p.room
  have := p.high
  simp
  omega

theorem is_base (p : Par) : (g p e).Clique (base p) := by
  intro u hu v hv ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at hu hv
  change v ∈ nbr e u
  rcases hu with rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,T,C,eq_comm]

theorem is_front (p : Par) : (g p e).Clique (front p) := by
  intro u hu v hv ne
  simp only [front,mem_insert,mem_union,W,R,mem_image] at hu hv
  change v ∈ nbr e u
  rcases hu with rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|(⟨j,_,rfl⟩|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,eq_comm]

theorem connected (p : Par) (s : Finset (V p)) (hs : s.Nonempty) (ss : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (g p e).N u, v ∉ s := by
  by_contra no
  have closed (u v : V p) (hu : u ∈ s) (e : v ∈ nbr e u) : v ∈ s :=
    by by_contra hv; exact no ⟨u,hu,v,e,hv⟩
  have ry : r 0 ∈ nbr e (y : V p) := by simp [nbr,W,R,Z]
  have ro : r 0 ∈ nbr e (o : V p) := by simp [nbr,W,R,D,T,C]
  have root (u : V p) : u = x ∨ u = o ∨ u ∈ D p ∨ u ∈ nbr e x ∨ u ∈ nbr e y := by
    cases u <;> simp [nbr,A,D,T,C,L,W,R,Z]
  obtain ⟨u,hu⟩ := hs
  have hx : (x : V p) ∈ s := by
    rcases root u with rfl|rfl|a|a|a
    · exact hu
    · exact closed y x (closed (r 0) y (closed o _ hu ro) (undirected _ _ ry))
        (by simp [nbr])
    · have od : u ∈ nbr e o := by simp [nbr,a]
      exact closed y x (closed (r 0) y (closed o _ (closed _ o hu (undirected _ _ od)) ro)
        (undirected _ _ ry)) (by simp [nbr])
    · exact closed _ _ hu (undirected _ _ a)
    exact closed y x (closed _ _ hu (undirected _ _ a)) (by simp [nbr])
  have hy := closed x y hx (by simp [nbr])
  apply ss
  exact eq_univ_of_forall (fun v => by
    rcases root v with rfl|rfl|a|a|a
    · exact hx
    · exact closed (r 0) o (closed y _ hy ry) (undirected _ _ ro)
    · have od : v ∈ nbr e o := by simp [nbr,a]
      exact closed _ _ (closed (r 0) o (closed y _ hy ry) (undirected _ _ ro)) od
    · exact closed x _ hx a
    exact closed y _ hy a)



variable {f : V p → Fin (p.m+1)} (hf : (g p e).Proper f)
include hf

/-- It suffices to see the colours of all other vertices of the fixed
k-clique. These colours can be supplied by copies. -/
theorem forced {u b : V p} (cover : ∀ a ∈ base p, a ≠ b →
    ∃ v ∈ nbr e u, f v = f a) : f u = f b := by
  have eq : (base p).image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p e).clique_inj hf (is_base (e := e) p)),base_card,card_fin])
  obtain ⟨a,ma,ea⟩ := mem_image.mp (eq.symm ▸ mem_univ (f u) : f u ∈ (base p).image f)
  by_cases e : a = b
  · exact ea.symm.trans (congrArg f e)
  obtain ⟨v,hv,ev⟩ := cover _ ma e
  exact False.elim (hf _ _ hv (ev.trans ea))

/-- The two cliques use the same complementary set of colours. -/
theorem palette (i : p.T) : ∃ j : p.T, f (c j) = f (t i) := by
  let B := insert o (W p ∪ D p ∪ C p)
  have cl : (g p e).Clique B := by
    intro u hu v hv ne
    simp only [B,mem_insert,mem_union,W,D,C,mem_image] at hu hv
    change v ∈ nbr e u
    rcases hu with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
      rcases hv with rfl|((⟨k,_,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;>
      simp_all [nbr,W,R,D,C,eq_comm]
  have size : B.card = p.m+1 := by
    unfold B
    rw [card_insert_of_notMem (by simp [W,D,C])]
    repeat rw [card_union_of_disjoint (by simp [disjoint_left,W,D,C])]
    have := p.room
    have := p.high
    simp
    omega
  have all : B.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p e).clique_inj hf cl),size,card_fin])
  obtain ⟨v,hv,eq⟩ := mem_image.mp (show f (t i) ∈ B.image f by rw [all];simp)
  by_cases hc : v ∈ C p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact ⟨j,eq⟩
  have ed : v ∈ nbr e (t i) := by
    simp only [B,mem_insert,mem_union] at hv
    simp only [nbr,mem_insert,mem_union]
    tauto
  exact False.elim (hf _ _ ed eq)

theorem sameR (i : Fin 6) : f (r i) = f (d i) := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact ⟨o,by simp [nbr],rfl⟩
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · exact ⟨d j,by simp at ne; simp [nbr,D,ne],rfl⟩
  by_cases h : i = 0
  · subst i; obtain ⟨l,hl⟩ := palette hf j; exact ⟨c l,by simp [nbr,C],hl⟩
  exact ⟨t j,by simp [nbr,T,h],rfl⟩

theorem sameZ (i : p.Z) : f (z i) = f o := by
  apply forced hf
  intro b mem ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at mem
  rcases mem with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)
  · exact False.elim (ne rfl)
  · exact ⟨w j,by simp [nbr,W],rfl⟩
  · by_cases h : j ∈ skip p i
    · exact ⟨d j,by simp [nbr,h],rfl⟩
    exact ⟨r j,by simp [nbr,h],sameR hf j⟩
  by_cases h : i ∈ p.useMain
  · exact ⟨t j,by simp [nbr,T,h],rfl⟩
  obtain ⟨l,hl⟩ := palette hf j
  exact ⟨c l,by simp [nbr,C,h],hl⟩

theorem sameX : f x = f o := by
  have cl : (g p e).Clique (A p) := by
    intro b hb w he ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    change w ∈ nbr e (a i)
    simp [nbr,he,ne.symm]
  have sub : A p ⊆ (g p e).N x := by change A p ⊆ nbr e x; intro v hv; simp [nbr,hv]
  symm
  apply Graph.missing hf cl (by simp) sub
  intro bad
  obtain ⟨v,m,eq⟩ := mem_image.mp bad
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have ed : z (p.box i) ∈ nbr e (a i) := by simp [nbr]
  exact hf _ _ ed ((sameZ hf _).trans eq.symm)

def mirror : V p → V p
  | x => o
  | r i => d i
  | v => v

theorem onB : Set.InjOn f (allB p) := by
  have rep (u : V p) (hu : u ∈ allB p) : mirror u ∈ base p ∧ f u = f (mirror u) := by
    cases u <;> simp [allB,W,R,T] at hu <;> simp [base,W,D,T,mirror,sameX hf,sameR hf]
  intro u hu v hv eq
  have a := rep _ hu
  have b := rep _ hv
  have z := (g p e).clique_inj hf (is_base (e := e) p) a.1 b.1 (a.2.symm.trans (eq.trans b.2))
  change u ∈ allB p at hu
  change v ∈ allB p at hv
  cases u <;> cases v <;> simp [allB,W,R,T] at hu hv <;> simp [mirror] at z ⊢ <;> assumption

theorem x_blocked : f x ∉ (front p).image f := by
  intro h
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  rcases mem_insert.mp hv with rfl|a
  · exact hf x y (by change y ∈ nbr e (x : V p); simp [nbr]) eq
  have mb : v ∈ allB p := mem_insert_of_mem (mem_union_left _ a)
  have e := onB hf mb (mem_insert_self _ _) eq
  subst v
  simp [W,R] at a

end V
end EarlyColors.Flex
