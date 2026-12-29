module
public import SplitBound.Graph

@[expose] public section
namespace EarlyColors.SplitBound
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V
variable {p : Par}

def paint : V p → Fin (p.m+1)
  | x | z _ | o => 0
  | a i => i.succ
  | w i => ⟨i.val + 1,by have := i.isLt; change _ < p.m-p.h at this; omega⟩
  | r i | d i => ⟨p.m-p.h+i.val+1,by have := p.room; have := p.high; omega⟩
  | t i | c i => ⟨p.m-p.h+6+i.val+1,by have := p.room; have := i.isLt; change _ < p.h-6 at this; omega⟩
  | y | l _ => ⟨p.m-p.h+7,by have := p.room; have := p.high; omega⟩

theorem proper (p : Par) : (g p).Proper paint := by
  intro u v ed eq
  have := p.room
  have := p.high
  have color := congrArg Fin.val eq
  clear eq
  change v ∈ nbr u at ed
  cases u <;> cases v <;>
    simp [nbr,A,W,R,D,T,C,Z,L] at ed <;>
    (try split_ifs at ed) <;> (try simp at ed) <;>
    simp [paint] at color <;> (try omega)
  all_goals exact ed (Fin.ext color)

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

theorem is_base (p : Par) : (g p).Clique (base p) := by
  intro u hu v hv ne
  simp only [base,mem_insert,mem_union,W,D,T,mem_image] at hu hv
  change v ∈ nbr u
  rcases hu with rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|((⟨j,_,rfl⟩|⟨j,_,rfl⟩)|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,T,C,eq_comm]

theorem is_front (p : Par) : (g p).Clique (front p) := by
  intro u hu v hv ne
  simp only [front,mem_insert,mem_union,W,R,mem_image] at hu hv
  change v ∈ nbr u
  rcases hu with rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩) <;>
    rcases hv with rfl|(⟨j,_,rfl⟩|⟨j,_,rfl⟩) <;>
    simp_all [nbr,W,R,D,eq_comm]

theorem connected (p : Par) (s : Finset (V p)) (hs : s.Nonempty) (ss : s ≠ univ) :
    ∃ u ∈ s, ∃ v ∈ (g p).N u, v ∉ s := by
  by_contra no
  have closed (u v : V p) (hu : u ∈ s) (e : v ∈ nbr u) : v ∈ s :=
    by by_contra hv; exact no ⟨u,hu,v,e,hv⟩
  have ry : r 0 ∈ nbr (y : V p) := by simp [nbr,W,R,Z]
  have ro : r 0 ∈ nbr (o : V p) := by simp [nbr,W,R,D,T,C]
  have root (u : V p) : u = x ∨ u = o ∨ u ∈ nbr x ∨ u ∈ nbr y := by
    cases u <;> simp [nbr,A,D,T,C,L,W,R,Z]
  obtain ⟨u,hu⟩ := hs
  have hx : (x : V p) ∈ s := by
    rcases root u with rfl|rfl|a|a
    · exact hu
    · exact closed y x (closed (r 0) y (closed o _ hu ro) (undirected _ _ ry))
        (by simp [nbr])
    · exact closed _ _ hu (undirected _ _ a)
    exact closed y x (closed _ _ hu (undirected _ _ a)) (by simp [nbr])
  have hy := closed x y hx (by simp [nbr])
  apply ss
  exact eq_univ_of_forall (fun v => by
    rcases root v with rfl|rfl|a|a
    · exact hx
    · exact closed (r 0) o (closed y _ hy ry) (undirected _ _ ro)
    · exact closed x _ hx a
    exact closed y _ hy a)

end V
end EarlyColors.SplitBound
