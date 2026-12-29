module
public import Completion.PrefixBudget
public import Completion.Blocks
public import EarlyColors.Guided

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v : V}

inductive Route (G : Graph V) (f : V → Fin k) : Finset V → Prop where
 | empty : Route G f ∅
 | step {s : Finset V} {v : V} : Route G f s → G.Choice f s v → Route G f (insert v s)

theorem Route.agree (h : Route G f s) (eq : ∀ x ∈ s, g x = f x) : Route G g s := by
  induction h with
  | empty => exact .empty
  | @step s v _ w ih =>
    have a : ∀ x ∈ s, g x = f x := fun x hx => eq x (mem_insert_of_mem hx)
    exact .step (ih a) (by simpa only [Choice,sat,G.seen_same a] using w)

variable [Fintype V]

theorem linked_step (c : G.Connected) (h : G.Choice f s v) (a : s.Nonempty) :
    0 < G.sat f s v := by
  obtain ⟨u,off,w,hw,m⟩ := c s a (by rintro rfl; exact h.1 (mem_univ _))
  exact lt_of_lt_of_le (card_pos.mpr ⟨f w,mem_image_of_mem _ (mem_inter.mpr ⟨m,hw⟩)⟩)
    (h.2 u off).1

theorem Route.link (r : Route G f s) (c : G.Connected) (two : (s.image f).card = 2) :
    ∃ x ∈ s, ∃ y ∈ s, y ∈ G.N x := by
  cases r with
  | empty => simp at two
  | @step t u _ h =>
    have ne : t.Nonempty := by
      by_contra e
      simp [not_nonempty_iff_eq_empty.mp e] at two
    obtain ⟨_,m⟩ := card_pos.mp (linked_step c h ne)
    obtain ⟨w,hw,_⟩ := mem_image.mp m
    exact ⟨u,mem_insert_self _ _,w,mem_insert_of_mem (mem_inter.mp hw).2,(mem_inter.mp hw).1⟩

theorem Route.freeRun (r : Route G f s) (c : G.Connected) (two : (s.image f).card ≤ 2)
    {m : ℕ} (run : G.Run f s m) : G.Run f ∅ m := by
  induction r with
  | empty => exact run
  | @step t u _ h ih =>
    have z : G.price f t u = 0 := by
      by_cases a : f u ∈ t.image f
      · exact price_used a
      rw [image_insert,card_insert_of_notMem a] at two
      apply price_all
      by_cases b : t.Nonempty
      · have pos := linked_step c h b
        unfold sat at pos
        exact (eq_of_subset_of_card_le
          (show G.seen f t u ⊆ t.image f from image_subset_image inter_subset_right)
          (by omega)).symm.subset
      simp [not_nonempty_iff_eq_empty.mp b]
    have p := Run.step h run
    rw [z,zero_add] at p
    exact ih ((card_le_card (image_subset_image (subset_insert u t))).trans two) p

theorem Route.tight (r : Route G f s) (H : G.Hard f) (two : (s.image f).card = 2) :
    Tight G f s := by
  intro g hg fix m run
  have a : (s.image g).card = 2 := by rw [image_congr fix,two]
  have := H.cost g hg m ((r.agree fix).freeRun H.conn a.le run)
  omega

theorem prefix_estimate {e b : ℕ} (H : G.Hard f) (size : Fintype.card V = 2*k+e)
    (r : Route G f s) (two : (s.image f).card = 2) (hb : 1 ≤ b) :
    k + (e+1)*s.card ≤ (e+1)*(e+8+10*b+(e+2)/b)+5 := by
  obtain ⟨g,S,hg,fix,tr,roots⟩ := preciseTrace H.proper (r.tight H two)
  have pair : (s.image g).card = 2 := by rw [image_congr fix,two]
  have B : Book G g s S e := by
    refine ⟨hg,pair,tr,?_,size,(prepare H size).1⟩
    obtain ⟨x,hx,y,hy,adj⟩ := r.link H.conn two
    have diff := hg x y adj
    have pal : s.image g = {g y,g x} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by simp [pair,diff])
      exact insert_subset (mem_image_of_mem _ hy) (singleton_subset_iff.mpr (mem_image_of_mem _ hx))
    intro i hi j hj ne
    simp only [pal,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact False.elim (ne rfl)
    · exact ⟨y,hy,x,hx,rfl,rfl,G.symm x y adj⟩
    · exact ⟨x,hx,y,hy,rfl,rfl,adj⟩
    exact False.elim (ne rfl)
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact B.prefix_bound roots L
end EarlyColors.Graph.Growth
