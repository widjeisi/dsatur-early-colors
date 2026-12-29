module
public import Completion.SyncSuffix
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace EarlyColors.Graph.Sync
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G H : Graph V} {k : ℕ}
  {f : V → Fin k} {s : Finset V} {v u a y : V} {ρ : V → ℕ} {d : Bool}

inductive Joint (G H : Graph V) (d : Bool) (ρ σ : V → ℕ) (f : V → Fin k) : Finset V → Prop where
  | start : Joint G H d ρ σ f ∅
  | next {s : Finset V} {v : V} :
    Joint G H d ρ σ f s → H.Win d ρ f s v → G.Win d σ f s v →
    H.seen f s v = G.seen f s v → H.price f s v = 0 → Joint G H d ρ σ f (insert v s)

theorem Common.extend (c : Common G H d ρ f s) (σ : V → ℕ) (b : ℕ)
    (cap : ∀ u, u ∉ s → σ u < b)
    (inj : ∀ u, u ∉ s → ∀ v, v ∉ s → σ u = σ v → u = v) :
    ∃ τ, Function.Injective τ ∧ (∀ u, u ∉ s → τ u = σ u) ∧ Joint G H d ρ τ f s := by
  induction c generalizing σ b with
  | nil => exact ⟨σ,fun u v => inj u (notMem_empty _) v (notMem_empty _),fun _ _ => rfl,.start⟩
  | @next t v _ h g eq z ih =>
    let τ (u : V) := if u = v then b else σ u
    have on : τ v = b := by simp [τ]
    have other (u) (off : u ∉ t) (ne : u ≠ v) : τ u < b := by
      simp [τ,ne,cap u (by simp [ne,off])]
    have smax (u) (off : u ∉ t) : τ u ≤ b := by
      by_cases e : u = v
      · rw [e,on]
      exact (other u off e).le
    have j (u) (off : u ∉ t) (w) (out : w ∉ t) (a : τ u = τ w) : u = w := by
      by_cases x : u = v
      · by_contra n
        have r := other w out (by grind)
        rw [x,on] at a
        omega
      by_cases y : w = v
      · have r := other u off x
        rw [y,on] at a
        omega
      exact inj u (by simp [x,off]) w (by simp [y,out]) (by simpa [τ,x,y] using a)
    obtain ⟨r,i,keep,l⟩ := ih τ (b+1) (fun u m => Nat.lt_succ_of_le (smax u m)) j
    refine ⟨r,i,?_,.next l h ⟨g.out,g.sat,g.key,?_⟩ eq z⟩
    · intro u m
      obtain ⟨ne,out⟩ := not_or.mp (mt mem_insert.mpr m)
      rw [keep u out];simp [τ,ne]
    intro u out _ _
    rw [keep u out,keep v g.out,on]
    exact smax u out

variable [Fintype V]

theorem Common.order (c : Common G H d ρ f s) :
    ∃ σ, Function.Injective σ ∧ Joint G H d ρ σ f s := by
  let σ (v : V) := (Fintype.equivFin V v).val
  obtain ⟨r,i,_,j⟩ := c.extend σ (Fintype.card V) (fun u _ => (Fintype.equivFin V u).isLt)
    (fun _ _ _ _ e => (Fintype.equivFin V).injective (Fin.ext e))
  exact ⟨r,i,j⟩

theorem Hit.unique_pair {x z : V} (p : Hit G H d ρ f s a y) (M : Maximal G d f)
    (third : ∀ t, Common G H d ρ f t → 3 ≤ t.card → 3 ≤ (t.image f).card)
    (unique : ∀ t, Common G H d ρ f t → t.card ≤ 2 → t ⊆ {x,z}) :
    a = x ∨ a = z := by
  have h := p.second_or_third M third
  have m := unique s p.past (by omega) p.first
  simpa using m

theorem ranked_cut (E : Added G H a y) (last : Last ρ a y) (M : Maximal G d f)
    (hk : 3 ≤ k) (r : H.Trace d ρ f ∅ 0) :
    ∃ s σ, Function.Injective σ ∧ Joint G H d ρ σ f s ∧ (s.image f).card ≤ 2 ∧
      (Hit G H d ρ f s a y ∨ Hit G H d ρ f s y a) := by
  obtain ⟨s,h⟩ := first_hit E last M hk r
  have c := h.elim (fun a => a.past) (fun a => a.past)
  obtain ⟨σ,i,l⟩ := c.order
  exact ⟨s,σ,i,l,c.atMost M,h⟩
end EarlyColors.Graph.Sync
