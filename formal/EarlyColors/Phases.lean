module
public import EarlyColors.Model

@[expose] public section


namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Adjacency to a nonempty prefix. No color information is used here. -/
def Border (S : Finset V) (u : V) : Prop :=
  u ∉ S ∧ ∃ v ∈ S, v ∈ G.N u

def Pick (S : Finset V) (u : V) : Prop :=
  G.Border S u ∧ ∀ v, G.Border S v → G.deg v ≤ G.deg u

inductive Walk : Finset V → Finset V → Prop where
  | nil {S} : Walk S S
  | cons {S T : Finset V} {v : V} :
      G.Pick S v → Walk (insert v S) T → Walk S T

/-- Cut characterization of a block connected to the starting set. -/
def Grows (S M : Finset V) : Prop :=
  ∀ P : Finset V, S ⊆ P → P ⊆ M → P ≠ M → ∃ v ∈ M, G.Border P v

/-- The block between S and M ends just before the final minimum move u.
    No variable recording a permutation occurs in this certificate. -/
inductive Phases : Finset V → Finset V → Prop where
  | nil {S} : Phases S S
  | block {S M T : Finset V} {u : V} :
    S ⊆ M → G.Grows S M →
    (∀ v ∈ M, v ∉ S → G.deg u ≤ G.deg v) →
    G.Pick M u →
    (∀ v ∈ T, v ∉ insert u M → G.deg u < G.deg v) →
    Phases (insert u M) T → Phases S T

variable {G} {S M T : Finset V}

theorem prepend {v : V} (h : G.Pick S v) (rest : G.Phases (insert v S) T) :
    G.Phases S T := by
  cases rest with
  | nil =>
    exact .block (M := S) (u := v) (fun _ h => h)
      (fun _ a b ne => False.elim (ne (Subset.antisymm b a)))
      (fun _ hv hn => False.elim (hn hv)) h
      (fun _ hv hn => False.elim (hn hv)) .nil
  | @block _ M _ u sub grows lo step hi tail =>
    by_cases e : G.deg v < G.deg u
    · refine .block (M := S) (u := v) (fun _ a => a)
        (fun _ a b ne => False.elim (ne (Subset.antisymm b a)))
        (fun _ hv hn => False.elim (hn hv)) h ?_
        (.block sub grows lo step hi tail)
      intro w hw hn
      by_cases wm : w ∈ insert u M
      · rcases mem_insert.mp wm with rfl|wm
        · exact e
        · exact e.trans_le (lo _ wm hn)
      · exact e.trans (hi w hw wm)
    · have sub' : S ⊆ M := fun _ a => sub (mem_insert_of_mem a)
      refine .block sub' ?_ ?_ step hi tail
      · intro P sp pm ne
        by_cases vp : v ∈ P
        · exact grows P (insert_subset vp sp) pm ne
        · obtain ⟨a,ha,adj⟩ := h.1.2
          exact ⟨v,sub (mem_insert_self _ _),vp,a,sp ha,adj⟩
      · intro w wm ws
        by_cases eq : w = v
        · subst w
          exact Nat.le_of_not_gt e
        · exact lo w wm (by simp [eq,ws])

theorem walk_to_phases (h : G.Walk S T) : G.Phases S T := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact prepend hv ih

theorem fill {S : Finset V} {u : V} (sub : S ⊆ M) (grows : G.Grows S M)
    (lo : ∀ v ∈ M, v ∉ S → G.deg u ≤ G.deg v)
    (last : G.Pick M u) (cont : G.Walk M T) : G.Walk S T := by
  classical
  by_cases done : S = M
  · exact done.symm ▸ cont
  let live := M.filter (G.Border S)
  obtain ⟨a,am,ab⟩ := grows S (fun _ h => h) sub done
  have live0 : live.Nonempty := ⟨a,mem_filter.mpr ⟨am,ab⟩⟩
  obtain ⟨v,hv,top⟩ := exists_max_image live G.deg live0
  obtain ⟨vm,vb⟩ := mem_filter.mp hv
  have take : G.Pick S v := by
    refine ⟨vb,fun w wb => ?_⟩
    by_cases wm : w ∈ M
    · exact top w (mem_filter.mpr ⟨wm,wb⟩)
    · obtain ⟨b,bs,e⟩ := wb.2
      exact (last.2 w ⟨wm,b,sub bs,e⟩).trans (lo v vm vb.1)
  have next := insert_subset vm sub
  have gr : G.Grows (insert v S) M :=
    fun P sp => grows P (fun _ x => sp (mem_insert_of_mem x))
  have lower : ∀ w ∈ M, w ∉ insert v S → G.deg u ≤ G.deg w :=
    fun w wm wn => lo w wm (fun ws => wn (mem_insert_of_mem ws))
  have small := card_le_card next
  have add := card_insert_of_notMem vb.1
  exact .cons take (fill next gr lower last cont)
termination_by M.card - S.card
decreasing_by omega

theorem phases_to_walk (h : G.Phases S T) : G.Walk S T := by
  induction h with
  | nil => exact .nil
  | block sub grows lo pick _ _ ih => exact fill sub grows lo pick (.cons pick ih)

theorem phase_criterion : G.Walk S T ↔ G.Phases S T :=
  ⟨walk_to_phases,phases_to_walk⟩

end EarlyColors.Graph
