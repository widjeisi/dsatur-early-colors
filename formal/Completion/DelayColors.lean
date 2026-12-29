module
public import Completion.DelayDegrees
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace V
variable {p : Par} {e : Bool}

def paint : V p → Fin (p.m+2)
  | x | z | leaf _ | w _ => 0
  | u i | a i => i.succ.succ
  | _ => (0 : Fin (p.m+1)).succ

theorem proper (p : Par) (e : Bool) : (g p e).Proper paint := by
  intro v b h
  change b ∈ nbr e v at h
  cases v <;> cases b <;> simp [nbr,A,U,W,L,Y,O,J,paint,Fin.ext_iff] at h ⊢
  all_goals first | omega | cases e <;> simp at h

def C (p : Par) : Finset (V p) := insert x (insert q (A p))
def B (p : Par) : Finset (V p) := insert z (insert t (U p))

theorem sizeC (p : Par) : (C p).card = p.m+2 := by
  unfold C
  repeat rw [card_insert_of_notMem (by simp [A])]
  simp
theorem sizeB (p : Par) : (B p).card = p.m+2 := by
  unfold B
  repeat rw [card_insert_of_notMem (by simp [U])]
  simp
theorem clC (p : Par) : (g p e).Clique (C p) := by
  intro v hv b hb ne
  change b ∈ nbr e v
  simp only [C,A,mem_insert,mem_image] at hv hb
  rcases hv with rfl|rfl|⟨i,_,rfl⟩ <;> rcases hb with rfl|rfl|⟨j,_,rfl⟩ <;>
    simp_all [nbr,A,eq_comm]
theorem clB (p : Par) : (g p e).Clique (B p) := by
  intro v hv b hb ne
  change b ∈ nbr e v
  simp only [B,U,mem_insert,mem_image] at hv hb
  rcases hv with rfl|rfl|⟨i,_,rfl⟩ <;> rcases hb with rfl|rfl|⟨j,_,rfl⟩ <;>
    simp_all [nbr,U,eq_comm]
theorem lower {c : ℕ} (f : V p → Fin c) (h : (g p e).Proper f) : p.m+2 ≤ c := by
  rw [←sizeC p]
  exact (g p e).clique_bound h (clC p)

variable {f : V p → Fin (p.m+2)}
theorem force (hf : (g p e).Proper f) (K : Finset (V p)) (cl : (g p e).Clique K)
    (sz : K.card = p.m+2) {v b : V p}
    (cover : ∀ r ∈ K, r ≠ b → ∃ w ∈ nbr e v, f w = f r) : f v = f b := by
  have eq : K.image f = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn ((g p e).clique_inj hf cl),sz,card_fin])
  obtain ⟨a,ma,ea⟩ := mem_image.mp (eq.symm ▸ mem_univ (f v) : f v ∈ K.image f)
  by_cases h : a = b
  · exact ea.symm.trans (congrArg f h)
  obtain ⟨w,hw,ew⟩ := cover _ ma h
  exact False.elim (hf _ _ hw (ew.trans ea))

theorem colorZ (hf : (g p e).Proper f) : f z = f x := by
  apply force hf (C p) (clC p) (sizeC p)
  intro r h ne
  exact ⟨r,by simp only [C,mem_insert,ne,false_or] at h; simp [nbr]; tauto,rfl⟩

theorem colorY (hf : (g p e).Proper f) (i : Fin p.r) : f (y i) = f t := by
  apply force hf (B p) (clB p) (sizeB p)
  intro r h ne
  simp only [B,mem_insert,ne,false_or] at h
  rcases h with rfl|m
  · exact ⟨x,by simp [nbr],(colorZ hf).symm⟩
  exact ⟨r,by simp [nbr,m],rfl⟩

theorem xt (hf : (g p e).Proper f) : f x ≠ f t :=
  by rw [←colorZ hf];exact hf t z (by change z ∈ nbr e t; simp [nbr])

theorem agree (f : V p → Fin (p.m+2)) : (g p false).Proper f ↔ (g p true).Proper f := by
  constructor
  · intro hf r s edge
    rcases ((add p).edge r s).mp edge with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hf _ _ h
    · exact (xt hf).symm
    exact xt hf
  exact fun hf r s h => hf _ _ (((add p).edge r s).mpr (.inl h))

end V
end EarlyColors.Delay
