module
public import EarlyColors.Sharp
@[expose] public section
namespace EarlyColors.Sharp.U
open Finset
set_option autoImplicit false

variable {p : P}
def bags (p : P) (i : Fin 4) : Finset (U p) :=
  if i = 0 then insert x (L p)
  else if i = 1 then insert x (insert z (A p))
  else if i = 2 then insert x (insert z (B p))
  else B p ∪ H p

def lo : U p → Fin 4
  | x | leaf _ => 0
  | z | a _ => 1
  | b _ => 2
  | help _ => 3
def hi : U p → Fin 4
  | leaf _ => 0
  | a _ => 1
  | x | z => 2
  | b _ | help _ => 3

theorem size (p : P) (i : Fin 4) : (bags p i).card ≤ (p.m+1)+1 := by
  unfold bags
  split_ifs
  · rw [card_insert_of_notMem (by simp [L]),cardL]; omega
  · rw [card_insert_of_notMem (by simp [A]),card_insert_of_notMem (by simp [A]),cardA]
  · rw [card_insert_of_notMem (by simp [B]),card_insert_of_notMem (by simp [B]),cardB]
  · rw [card_union_of_disjoint (by simp [disjoint_left,B,H]),cardB,cardH]

theorem occurs (u : U p) (i : Fin 4) :
    u ∈ bags p i ↔ lo u ≤ i ∧ i ≤ hi u := by
  cases u <;> unfold bags <;> split_ifs <;> simp [lo,hi,A,B,L,H] <;> omega

theorem covered (u v : U p) (e : v ∈ (g p).N u) :
    ∃ j, u ∈ bags p j ∧ v ∈ bags p j := by
  change v ∈ nbr u at e
  have overlap : lo u ≤ hi v ∧ lo v ≤ hi u := by
    cases u <;> cases v <;> simp [nbr,A,B,R,L,H,y] at e <;>
      (try split_ifs at e) <;> simp_all [lo,hi]
  have own (w : U p) : lo w ≤ hi w := by cases w <;> simp [lo,hi]
  refine ⟨max (lo u) (lo v),?_⟩
  rw [occurs,occurs]
  exact ⟨⟨le_max_left _ _,max_le (own _) overlap.2⟩,
         ⟨le_max_right _ _,max_le overlap.1 (own _)⟩⟩

theorem decomposition (p : P) : (g p).Bags ((p.m+1)+1) := by
  refine ⟨4,bags p,size p,covered,?_⟩
  exact Graph.path_root _ lo hi (fun v => by cases v <;> simp [lo,hi]) occurs

theorem connected (p : P) : (g p).Connected := by
  intro s h ne
  by_contra none
  have close (u v : U p) (hu : u ∈ s) (e : v ∈ nbr u) : v ∈ s := by
    by_contra hv
    exact none ⟨v,hv,u,hu,sym u v e⟩
  have toX (hy : y p ∈ s) : x ∈ s :=
    close _ _ hy (by simp [y,nbr])
  have tx : x ∈ s := by
    obtain ⟨u,hu⟩ := h
    cases u with
    | x => exact hu
    | z =>
      have a0 : a p.i ∈ s := close _ _ hu (by simp [nbr,A])
      exact close _ _ a0 (by simp [nbr])
    | a i => exact close _ _ hu (by simp [nbr])
    | b i =>
      by_cases e : b i = y p
      · exact toX (e ▸ hu)
      exact toX (close _ _ hu (cb p _ (by simp [B]) _ (yB p) e))
    | leaf i => exact close _ _ hu (by simp [nbr])
    | help i => exact toX (close _ _ hu (by simp [nbr,y,B]))
  have ty : y p ∈ s := close _ _ tx (by simp [nbr])
  apply ne
  ext u
  simp only [mem_univ,iff_true]
  cases u with
  | x => exact tx
  | z =>
    have a0 : a p.i ∈ s := close _ _ tx (by simp [nbr,A])
    exact close _ _ a0 (by simp [nbr])
  | a i => exact close _ _ tx (by simp [nbr,A])
  | b i =>
    by_cases e : y p = b i
    · exact e ▸ ty
    exact close _ _ ty (cb p _ (yB p) _ (by simp [B]) e)
  | leaf i => exact close _ _ tx (by simp [nbr,L])
  | help i => exact close _ _ ty (by simp [nbr,y,H])

theorem cost {f : U p → Fin (p.m + 1)} (hf : (g p).Proper f) {m : ℕ}
    (run : (g p).Run f ∅ m) : m+2 = p.m+1 :=
  (frame p).exact_budget hf (blocked hf) (by simp) run

theorem no_smaller (p : P) : ¬ (g p).Bags (p.m+1) := by
  intro smaller
  have two := p.two
  have no2 : ¬ ∃ f : U p → Fin 2, (g p).Proper f := by
    rintro ⟨f,h⟩
    have := lower h
    omega
  obtain ⟨_,r⟩ := (g p).replay paint ∅
  obtain ⟨ρ,_,_,inj⟩ := Graph.static_iff.mp r
  obtain ⟨f,m,hf,play,lim⟩ :=
    Graph.width_bound (by omega) smaller (connected p) no2 inj
  have eq := cost hf (Graph.erase_ranks play)
  omega

theorem sharp (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (G : Graph V),
      G.Connected ∧ G.Bags (k+1) ∧ ¬ G.Bags k ∧
      (∀ c, ∀ f : V → Fin c, G.Proper f → k ≤ c) ∧
      (∃ f : V → Fin k, G.Proper f ∧ ∃ m, G.Run f ∅ m) ∧
      (∀ f : V → Fin k, G.Proper f → ∀ m, G.Run f ∅ m → m+2=k) := by
  let p : P := ⟨k-1,by omega⟩
  have e : k=p.m+1 := by change k=k-1+1; omega
  rw [e]
  exact ⟨U p,inferInstance,inferInstance,g p,connected p,decomposition p,no_smaller p,
    fun _ _ h => lower h,⟨paint,proper p,(g p).replay paint ∅⟩,fun _ h _ r => cost h r⟩
end EarlyColors.Sharp.U
