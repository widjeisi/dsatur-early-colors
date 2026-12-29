module
public import Completion.MinimumCliques
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : Graph V} {s t : Finset V} {v : V} {d : Bool}
  {k m : ℕ} {f g : V → Fin k} {ρ σ : V → ℕ} {l : List V}

/-- Prefix with the actual order of the vertices and both endpoints recorded.
Constant priority permits every tie to be resolved independently. -/
inductive Schedule (G : Graph V) (d : Bool) (ρ : V → ℕ) (f : V → Fin k) :
    Finset V → List V → Finset V → Prop where
 | stop {s : Finset V} : Schedule G d ρ f s [] s
 | next {s t : Finset V} {l : List V} {v : V} : G.Win d ρ f s v → Schedule G d ρ f (insert v s) l t →
    Schedule G d ρ f s (v::l) t

theorem Schedule.sub (h : Schedule G d ρ f s l t) : s ⊆ t := by
  induction h with
  | stop => exact Subset.rfl
  | next _ _ ih => exact (subset_insert _ _).trans ih

theorem Schedule.past (h : Schedule G d ρ f s l t) (eq : ∀ z, z ∉ s → σ z = ρ z) :
    Schedule G d σ f s l t := by
  induction h with
  | stop => exact .stop
  | @next s t l v w _ ih =>
    refine .next ⟨w.out,w.sat,w.key,?_⟩
      (ih (fun z m => eq z (fun a => m (mem_insert_of_mem a))))
    intro i m a b
    rw [eq i m,eq _ w.out]
    exact w.rank _ m a b

theorem Schedule.extension (h : Schedule G d ρ f s l t) (eq : ∀ z ∈ t, g z = f z) :
    Schedule G d ρ g s l t := by
  induction h with
  | stop => exact .stop
  | @next s t l v w e ih =>
    have a (z) (m : z ∈ s) := eq z (e.sub (mem_insert_of_mem m))
    refine .next ?_ (ih eq)
    · constructor
      · exact w.out
      · simpa only [sat,G.seen_same a] using w.sat
      · simpa only [sat,G.seen_same a] using w.key
      · simpa only [sat,G.seen_same a] using w.rank

variable [Fintype V]
theorem Schedule.order (h : Schedule G d σ f s l t) :
    ∃ ρ : V → ℕ, Function.Injective ρ ∧ Schedule G d ρ f s l t := by
  induction h with
  | stop =>
    exact ⟨fun v => (Fintype.equivFin V v).val,
      fun _ _ e => (Fintype.equivFin V).injective (Fin.ext e),.stop⟩
  | @next s t l v w _ ih =>
    obtain ⟨r,inj,suf⟩ := ih
    obtain ⟨x,_,big⟩ := exists_max_image univ r ⟨v,mem_univ _⟩
    let p (z : V) := if z = v then r x+1 else r z
    have hi (z : V) := big z (mem_univ z)
    have inv : Function.Injective p := by
      intro a b e
      by_cases av : a = v <;> by_cases bv : b = v <;>
        simp only [p,av,bv,ite_true,ite_false] at e
      · exact av.trans bv.symm
      · have := hi b;omega
      · have := hi a;omega
      exact inj e
    refine ⟨p,inv,.next ⟨w.out,w.sat,w.key,?_⟩ (suf.past ?_)⟩
    · intro z _ _ _
      have := hi z
      simp only [p,ite_true]
      split <;> omega
    intro z u
    simp [p,(not_or.mp (fun a => u (mem_insert.mpr a))).1]

/-- One order for all extensions of the prescribed colour assignment. -/
theorem fixed_prefix (h : Schedule G d (fun _ => 0) f ∅ l t) :
    ∃ ρ : V → ℕ, Function.Injective ρ ∧ ∀ g : V → Fin k,
      (∀ z ∈ t, g z = f z) → Schedule G d ρ g ∅ l t := by
  obtain ⟨r,i,q⟩ := h.order
  exact ⟨r,i,fun _ e => q.extension e⟩
end EarlyColors.Graph
