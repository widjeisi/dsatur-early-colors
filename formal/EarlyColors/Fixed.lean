module
public import EarlyColors.Tables
public import EarlyColors.Guided

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V}
  {f g : V → Fin 3} {ρ : V → ℕ} {s : Finset V}

/-- f is only consulted on the vertices already processed. -/
inductive Initial (G : Graph V) (ρ : V → ℕ) (f : V → Fin 3) : Finset V → Prop where
  | empty : Initial G ρ f ∅
  | next {s : Finset V} {v : V} :
      Initial G ρ f s → G.Top f s ρ v → G.Quiet f s → G.price f s v = 0 →
      Initial G ρ f (insert v s)

variable [Fintype V]

theorem restore (init : G.Initial ρ f s) (agree : Tree.Agrees s g f)
    (tail : G.Ranked g ρ s 0) : G.Ranked g ρ ∅ 0 := by
  induction init with
  | empty => exact tail
  | @next s v prev top _ free ih =>
    have eq (w) (hw : w ∈ s) := agree w (mem_insert_of_mem hw)
    have new := top_same top eq
    have cost : G.price g s v = 0 := by
      unfold price
      rw [seen_same G eq,image_congr eq,agree v (mem_insert_self _ _)]
      exact free
    have one := Ranked.step new.1 new.2 tail
    rw [cost] at one
    exact ih eq one

theorem ranked_head {k : ℕ} {f : V → Fin k} {m : ℕ} (h : G.Ranked f ρ s m) (ne : s ≠ univ) :
    ∃ v c, G.Top f s ρ v ∧ G.Ranked f ρ (insert v s) c ∧ m = G.price f s v + c := by
  cases h with
  | done => exact False.elim (ne rfl)
  | step ch hi tail => exact ⟨_,_,⟨ch,hi⟩,tail,rfl⟩

theorem until_two {s : Finset V} (all : ((univ : Finset V).image f).card = 3)
    (play : G.Ranked f ρ s 0) (init : G.Initial ρ f s) (few : (s.image f).card ≤ 2) :
    ∃ t, G.Initial ρ f t ∧ (t.image f).card ≤ 2 ∧ ∃ w, 2 ≤ G.sat f t w := by
  by_cases q : G.Quiet f s
  · have ne : s ≠ univ := fun e => by rw [e,all] at few; omega
    obtain ⟨v,c,top,tail,add⟩ := ranked_head play ne
    have free : G.price f s v = 0 := by omega
    have zero : c = 0 := by omega
    subst c
    have next : ((insert v s).image f).card ≤ 2 := by
      rw [image_insert]
      by_cases old : f v ∈ s.image f
      · simpa [old] using few
      rw [card_insert_of_notMem old]
      by_contra bad
      have lim : (G.seen f s v).card ≤ 1 := q v
      have small : (G.seen f s v).card < (s.image f).card := by omega
      have room := sdiff_nonempty_of_card_lt_card small
      simp [price,old,room] at free
    have inc := card_insert_of_notMem top.1.1
    have cap := card_le_univ (insert v s)
    exact until_two all tail (.next init top q free) next
  unfold Quiet at q
  obtain ⟨w,hw⟩ := not_forall.mp q
  exact ⟨s,init,few,w,by omega⟩
termination_by Fintype.card V - s.card
decreasing_by omega

/-- For an exact three-color instance, the first two-color prefix and the
    boolean extension table together decide if zero introductions suffice. -/
theorem fixed_iff (all : ∀ h : V → Fin 3, G.Proper h → ((univ : Finset V).image h).card = 3)
    (inj : Function.Injective ρ) {t : Tree V} (valid : Tree.valid G t) (full : t.verts = univ) :
    (∃ h : V → Fin 3, G.Proper h ∧ G.Ranked h ρ ∅ 0) ↔
    ∃ (s : Finset V) (f : V → Fin 3), G.Initial ρ f s ∧ (s.image f).card ≤ 2 ∧
      (∃ w, 2 ≤ G.sat f s w) ∧ ∃ row, Tree.accepts G s f t row := by
  constructor
  · rintro ⟨h,proper,run⟩
    obtain ⟨s,init,few,hi⟩ := until_two (all h proper) run .empty (by simp)
    exact ⟨s,h,init,few,hi,(Tree.table_iff valid full).mpr ⟨h,proper,fun _ _ => rfl⟩⟩
  · rintro ⟨s,f,init,few,⟨w,hi⟩,row⟩
    obtain ⟨h,proper,agree⟩ := (Tree.table_iff valid full).mp row
    have some : (s.image h).card ≤ 2 := by rw [image_congr agree]; exact few
    have high : 2 ≤ G.sat h s w := by rwa [sat,seen_same G agree]
    obtain ⟨m,run,bound⟩ := ranked_stop proper some inj
      ⟨w,(saturated_first proper some high).2.1,high⟩
    have zero : m = 0 := by omega
    subst m
    exact ⟨h,proper,restore init agree run⟩

end EarlyColors.Graph
