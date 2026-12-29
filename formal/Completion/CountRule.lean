module
public import Completion.OrderRule
@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : Graph V} {s t : Finset V} {v : V} {d : Bool}
  {k m : ℕ} {f g : V → Fin k} {ρ σ : V → ℕ} {l : List V}

def charges (G : Graph V) (f : V → Fin k) : Finset V → List V → ℕ
  | _, [] => 0
  | s, v :: vs => G.price f s v + G.charges f (insert v s) vs

def AllEarly (G : Graph V) (f : V → Fin k) : Finset V → List V → Prop
  | _, [] => True
  | s, v :: vs => (2 ≤ (s.image f).card → f v ∉ s.image f → G.price f s v = 1) ∧
      G.AllEarly f (insert v s) vs

theorem Schedule.balance [Fintype V] (h : Schedule G d ρ f s l t) (conn : G.Connected) :
    G.charges f s l + max 2 (s.image f).card ≤ max 2 (t.image f).card ∧
    (G.charges f s l + max 2 (s.image f).card = max 2 (t.image f).card ↔ G.AllEarly f s l) := by
  induction h with
  | stop => simp [charges,AllEarly]
  | @next s t l v w _ ih =>
    have eq : G.price f s v + max 2 (s.image f).card ≤ max 2 ((insert v s).image f).card ∧
        (G.price f s v + max 2 (s.image f).card = max 2 ((insert v s).image f).card ↔
          (2 ≤ (s.image f).card → f v ∉ s.image f → G.price f s v = 1)) := by
      rw [image_insert]
      by_cases seen : f v ∈ s.image f
      · simp [seen,price]
      rw [card_insert_of_notMem seen]
      by_cases high : 2 ≤ (s.image f).card
      · have : G.price f s v ≤ 1 := by unfold price;split <;> omega
        simp only [high,seen,not_false_eq_true,true_implies]
        omega
      have cover : s.image f ⊆ G.seen f s v := by
        by_cases empty : s = ∅
        · simp [empty]
        obtain ⟨u,off,z,hz,ed⟩ := conn s (ne_empty_iff_nonempty.mp empty)
          (by rintro rfl;exact w.out (mem_univ _))
        have lo : 0 < G.sat f s u :=
          card_pos.mpr ⟨f z,mem_image_of_mem _ (mem_inter.mpr ⟨ed,hz⟩)⟩
        have n : 0 < (G.seen f s v).card := lt_of_lt_of_le lo (w.sat _ off)
        exact (eq_of_subset_of_card_le (show G.seen f s v ⊆ s.image f from
          image_subset_image inter_subset_right) (by omega)).symm.subset
      rw [price_all cover]
      omega
    simp only [charges,AllEarly,←ih.2,←eq.2]
    omega

variable [Fintype V]

theorem Trace.schedule (h : G.Trace d ρ f s m) :
    ∃ l : List V, Schedule G d ρ f s l univ ∧ G.charges f s l = m := by
  induction h with
  | done => exact ⟨[],.stop,rfl⟩
  | @step s v m w _ ih =>
    obtain ⟨l,h,e⟩ := ih
    exact ⟨v::l,.next w h,by rw [charges,e]⟩

theorem introduction_count (run : G.Trace d ρ f ∅ m) (conn : G.Connected)
    (two : 2 ≤ k) (ok : G.Proper f) (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c) :
    m ≤ k-2 ∧ ∃ l : List V, Schedule G d ρ f ∅ l univ ∧ G.charges f ∅ l = m ∧
      (m = k-2 ↔ G.AllEarly f ∅ l) := by
  obtain ⟨l,h,e⟩ := run.schedule
  have img : univ.image f = univ := by
    ext i
    simp only [mem_univ,iff_true]
    obtain ⟨z,m⟩ := Growth.all_used chi ok i
    exact mem_image.mpr ⟨z,mem_univ _,m⟩
  obtain ⟨u,v⟩ := h.balance conn
  rw [e,img,card_univ,Fintype.card_fin,image_empty,card_empty] at u v
  exact ⟨by omega,l,h,e,by rw [←v];omega⟩
end EarlyColors.Graph
