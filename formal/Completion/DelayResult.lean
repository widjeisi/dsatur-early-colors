module
public import Completion.DelayFree
public import Completion.March
@[expose] public section
namespace EarlyColors.Delay
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 4200000

def AtTurn {V : Type} [DecidableEq V] [Fintype V] (G H : Graph V) (k j : ℕ) : Prop :=
  G.MaxDrop H k ∧ ∃ x t, Sync.Added G H x t ∧
    ∀ d ρ (f : V → Fin k), H.Proper f → ∀ m, H.Trace d ρ f ∅ m →
      m = 0 ∧ ∃ s : Finset V, s.card+1=j ∧ x ∈ s ∧ Sync.Before H d ρ f s ∧
        H.Win d ρ f s t ∧ H.Trace d ρ f (insert t s) 0

namespace V
variable {p : Par} {e : Bool}

variable {f : V p → Fin (p.m+2)} {P I : Finset (V p)} {v : V p} {d : Bool} {ρ : V p → ℕ} {m : ℕ}

def turn (p : Par) := if p.small then 2 else p.r+2

theorem position (hf : (g p true).Proper f) (run : (g p true).Trace d ρ f ∅ m) :
    m = 0 ∧ ∃ s : Finset (V p), s.card+1=turn p ∧ x ∈ s ∧ Sync.Before (g p true) d ρ f s ∧
      (g p true).Win d ρ f s t ∧ (g p true).Trace d ρ f (insert t s) 0 := by
  obtain ⟨r,b⟩ := start run
  obtain ⟨P,sub,sz,tr,walk,top⟩ :
      ∃ P : Finset (V p), P ⊆ Y p ∧ (insert x P).card+1 = turn p ∧
        (g p true).Trace d ρ f (insert x P) m ∧ Sync.Before (g p true) d ρ f (insert x P) ∧
        ∀ v, (g p true).Win d ρ f (insert x P) v → v = t := by
    by_cases early : p.small = true
    · exact ⟨∅,empty_subset _,by simp [turn,early],r,b,fun _ w =>
        Win.next (u:=x) w (by change t ∈ nbr true x; simp [nbr]) (startEarly early)⟩
    obtain ⟨rp,bp⟩ := front hf (empty_subset _) (by simp [early]) r b
    exact ⟨Y p,Subset.rfl,by rw [card_insert_of_notMem (by simp [Y]),sizeY]; simp [turn,early],
      rp,bp,fun _ => pickT hf⟩
  have off : t ∉ insert x P := by
    have n : t ∉ P := fun h => by have := sub h; simp [Y] at this
    simp [n]
  obtain ⟨v,n,w,next,eq⟩ := tr.pop off
  have wt := top v w
  subst v
  have z₀ : (g p true).price f (insert x P) t = 0 := by
    by_cases a : P.Nonempty
    · obtain ⟨v,hv⟩ := a
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hv)
      exact price_used (mem_image.mpr ⟨y i,mem_insert_of_mem hv,colorY hf i⟩)
    rw [not_nonempty_iff_eq_empty.mp a]
    apply price_all
    exact image_subset_image (by simp;change x ∈ nbr true t;simp [nbr])
  have endgame : (g p true).Trace d ρ f (Hstage P ∅) n := by simpa [Hstage] using next
  have en := free hf sub (empty_subset _) endgame
  exact ⟨by omega,insert x P,sz,mem_insert_self _ _,walk,w,en ▸ next⟩

theorem delay (p : Par) : AtTurn (g p false) (g p true) (p.m+2) (turn p) := by
  have E := add p
  refine ⟨⟨⟨x,t,E.ne,E.off,E.edge⟩,connected p,fun _ => lower,
    ⟨paint,proper p false⟩,agree,fun _ _ _ h _ r => maximal h r,?_⟩,x,t,E,fun _ _ _ h _ r => position h r⟩
  intro d ρ _
  have h := proper p true
  obtain ⟨m,r⟩ := (g p true).via d ρ paint ∅
  exact ⟨paint,h,(position h r).1 ▸ r⟩

end V

theorem arbitrary (k j : ℕ) (hk : 6 ≤ k) (hj : 2 ≤ j) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (G H : Graph W), AtTurn G H k j := by
  let p : Par := ⟨k-2,max 1 (j-2),decide (j=2),by omega,by omega,by simp;omega⟩
  have a : k = p.m+2 := by dsimp [p];omega
  have b : j = V.turn p := by simp [V.turn,p];split <;> omega
  rw [a,b]
  exact ⟨V p,inferInstance,inferInstance,_,_,V.delay p⟩
end EarlyColors.Delay
