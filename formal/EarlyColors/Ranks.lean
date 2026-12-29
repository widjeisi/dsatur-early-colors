module
public import EarlyColors.Model

@[expose] public section

namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ} (G : Graph V)

inductive Ranked (f : V → Fin k) (ρ : V → ℕ) : Finset V → ℕ → Prop where
  | done : Ranked f ρ univ 0
  | step {s : Finset V} {v : V} {m : ℕ} :
      G.Choice f s v →
      (∀ u, u ∉ s → u ≠ v → G.sat f s u = G.sat f s v →
        G.deg u = G.deg v → ρ u < ρ v) →
      Ranked f ρ (insert v s) m → Ranked f ρ s (G.price f s v + m)

variable {G} {f : V → Fin k} {s : Finset V} {m : ℕ} {ρ σ : V → ℕ}

theorem erase_ranks (h : G.Ranked f ρ s m) : G.Run f s m := by
  induction h with
  | done => exact .done
  | step h _ _ ih => exact .step h ih

theorem change_past (h : G.Ranked f ρ s m) (eq : ∀ u, u ∉ s → σ u = ρ u) :
    G.Ranked f σ s m := by
  induction h with
  | done => exact .done
  | @step s v c hv high _ ih =>
    refine .step hv ?_ (ih (fun u hu => eq u (fun e => hu (mem_insert_of_mem e))))
    intro u hu ne e d
    rw [eq u hu,eq v hv.1]
    exact high u hu ne e d

theorem realize (h : G.Run f s m) :
    ∃ r, G.Ranked f r s m ∧
      (∀ u, u ∉ s → r u < Fintype.card V - s.card) ∧
      (∀ u, u ∉ s → ∀ v, v ∉ s → r u = r v → u = v) := by
  induction h with
  | done =>
    exact ⟨fun _ => 0,.done,by simp,by simp⟩
  | @step s v c hv _ ih =>
    obtain ⟨r,tail,bd,inj⟩ := ih
    let top := Fintype.card V - (insert v s).card
    let r' : V → ℕ := fun u => if u = v then top else r u
    have er (u) (hu : u ∉ insert v s) : r' u = r u :=
      by simp [r', show u ≠ v from fun e => hu (mem_insert.mpr (.inl e))]
    have maxv : r' v = top := by simp [r']
    have prev (u) (hu : u ∉ s) (ne : u ≠ v) : r' u < top := by
      have o : u ∉ insert v s := by simp [hu,ne]
      rw [er u o]
      exact bd u o
    have limit : top < Fintype.card V - s.card := by
      have inc := card_insert_of_notMem hv.1
      have bound := card_le_univ (insert v s)
      unfold top
      omega
    refine ⟨r',.step hv ?_ (change_past tail er),?_,?_⟩
    · intro u hu ne _ _
      rw [maxv]
      exact prev u hu ne
    · intro u hu
      by_cases e : u = v
      · rw [e,maxv]; exact limit
      exact (prev u hu e).trans limit
    · intro a ha b hb eq
      by_cases av : a = v
      · by_cases bv : b = v
        · exact av.trans bv.symm
        rw [av,maxv] at eq
        exact False.elim ((prev b hb bv).ne eq.symm)
      by_cases bv : b = v
      · rw [bv,maxv] at eq
        exact False.elim ((prev a ha av).ne eq)
      have oa : a ∉ insert v s := by simp [av,ha]
      have ob : b ∉ insert v s := by simp [bv,hb]
      rw [er a oa, er b ob] at eq
      exact inj a oa b ob eq

theorem static_iff : G.Run f ∅ m ↔
    ∃ r, G.Ranked f r ∅ m ∧ (∀ u, r u < Fintype.card V) ∧ Function.Injective r := by
  constructor
  · intro h
    obtain ⟨r,hr,bd,inj⟩ := realize h
    exact ⟨r,hr,by simpa using bd,fun u v => inj u (notMem_empty _) v (notMem_empty _)⟩
  · rintro ⟨_,h,_⟩
    exact erase_ranks h
end EarlyColors.Graph
