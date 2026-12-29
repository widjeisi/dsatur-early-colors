module
public import Completion.Greedy

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

theorem history_step {P : Fin k → Finset (Fin k)} {T : Fin k → Finset V}
    (out : v ∉ s) (fix : ∀ u ∈ s, g u = f u)
    (pick : ∀ q : V → Fin k, G.Proper q → (∀ u ∈ s, q u = f u) →
      (g v ∉ s.image f → q v ∉ s.image f) ∧ (g v ∈ s.image f → q v ∉ P (g v)))
    (tail : Trace G g (insert v s) S)
    (a : History G g (insert v s) S (fun i => if i ∈ s.image f then P i else s.image f))
    (own : g v ∉ s.image g → T (g v) = s)
    (rest : ∀ j, j ∉ s.image g → j ≠ g v → T j = S j) :
    History G g s T P := by
  intro w wo i cheap U hu uw q hq keep
  have old : s.image g = s.image f := image_congr fix
  have past : U = univ ∨ ∃ j, j ∉ (insert v s).image g ∧ U = S j := by
    rcases hu with h|⟨j,hj,rfl⟩
    · exact .inl h
    by_cases e : j = g v
    · subst j; rw [own hj] at uw; contradiction
    exact .inr ⟨j,by simp [hj,e],rest j hj e⟩
  by_cases eq : w = v
  · subst w
    have sub : s ⊆ U := by
      rcases past with rfl|⟨j,hj,rfl⟩
      · exact subset_univ _
      exact (subset_insert _ _).trans (tail.node j hj).1
    have z := pick q hq (fun u h => (keep u (sub h) (by rintro rfl; contradiction)).trans (fix u h))
    intro m
    subst i
    by_cases h : g v ∈ s.image g
    · exact z.2 (old ▸ h) (by simpa only [ite_eq_left h] using cheap)
    rw [ite_eq_right h,own h,old] at cheap
    exact z.1 (by rwa [← old]) cheap
  apply a w (by simp [eq,wo]) i _ U past uw q hq keep
  rw [←old,image_insert]
  by_cases h : g w ∈ s.image g
  · simpa [h] using cheap
  by_cases e : g w = g v
  · simpa [h,show g w ∈ insert (g v) (s.image g) from mem_insert.mpr (.inl e),
      show T (g w) = s from e.symm ▸ own (e ▸ h)] using cheap
  simpa [h,e,rest _ h e] using cheap

theorem greedyTrace {f : V → Fin k} {s : Finset V} (hf : G.Proper f) (tight : Tight G f s)
    (P : Fin k → Finset (Fin k)) (ranked : RankedPast P (s.image f)) :
    ∃ (g : V → Fin k) (S : Fin k → Finset V),
      G.Proper g ∧ (∀ u ∈ s, g u = f u) ∧ Trace G g s S ∧ Roots G g s S ∧ History G g s S P := by
  by_cases done : s = univ
  · subst s
    have sur : (univ.image f) = univ := eq_of_subset_of_card_le (subset_univ _)
      (by simpa using tight f hf (fun _ _ => rfl) 0 .done)
    exact ⟨f,fun _ => ∅,hf,fun _ _ => rfl,by constructor <;> simp [sur], by simp [Roots,sur],by simp [History]⟩
  obtain ⟨v,pick⟩ := G.choose f s done
  obtain ⟨p,hp,fix,pickMin⟩ := pickCheap hf v ranked
  have lock (n : p v ∉ s.image f) (q : V → Fin k) (hq : G.Proper q)
      (a : ∀ u ∈ s, q u = f u) := (pickMin q hq a).1 n
  have prior : RankedPast (fun i => if i ∈ s.image f then P i else s.image f) ((insert v s).image p) := by
    rw [image_insert,image_congr fix]
    exact ranked.extend (p v)
  have act (q : V → Fin k) (e : ∀ u ∈ s, q u = f u) : G.Choice q s v := by
    simpa only [Choice,sat,seen_same G e] using pick
  have tight' : Tight G p (insert v s) := by
    intro q hq e m r
    have keep (u) (hu : u ∈ s) := (e u (mem_insert_of_mem hu)).trans (fix u hu)
    have b := tight q hq keep _ (.step (act q keep) r)
    have := G.price_bound q s v
    omega
  have inc := card_insert_of_notMem pick.1
  have bd := card_le_univ (insert v s)
  obtain ⟨g,S,hg,extn,tr,roots,history⟩ := greedyTrace hp tight' _ prior
  have keep (u) (hu : u ∈ s) := (extn u (mem_insert_of_mem hu)).trans (fix u hu)
  have past : s.image g = s.image f := image_congr keep
  have eq := extn v (mem_insert_self v s)
  have pass (T : Fin k → Finset V) := history_step (T:=T) (P:=P) pick.1 keep (by rw [eq]; exact pickMin) tr history
  by_cases newc : g v ∈ s.image g
  · have ee : (insert v s).image g = s.image g := by rw [image_insert,insert_eq_of_mem newc]
    refine ⟨g,S,hg,keep,⟨?_,?_⟩,by simpa only [Roots,ee] using roots,
      pass S (fun n => False.elim (n newc)) (fun _ _ _ => rfl)⟩
    · intro i hi
      obtain ⟨a,b⟩ := tr.node i (by rwa [ee])
      exact ⟨(subset_insert _ _).trans a,b⟩
    exact fun i hi j hj ne => tr.ordered i (by rwa [ee]) j (by rwa [ee]) ne
  have pay : G.price g s v = 1 := by
    obtain ⟨m,r⟩ := G.replay g (insert v s)
    have b := tight g hg keep _ (.step (act g keep) r)
    have a := G.cost_bound r
    rw [image_insert,card_insert_of_notMem newc] at a
    by_cases h : ((s.image g) \ G.seen g s v).Nonempty
    · simp [price,newc,h]
    simp only [price,h,and_false,ite_false] at b
    omega
  have locked : Locked G g s v := by
    refine ⟨pick.1,newc,?_,?_⟩
    · unfold price at pay
      split at pay
      · rename_i h
        obtain ⟨i,hi⟩ := h.2
        exact ⟨i,mem_sdiff.mp hi⟩
      omega
    intro q hq e
    rw [past]
    exact lock (by rwa [← eq,← past]) q hq (fun u hu => (e u hu).trans (keep u hu))
  let T (i : Fin k) := if i = g v then s else S i
  have tail (i) (hi : i ∉ s.image g) (ne : i ≠ g v) : i ∉ (insert v s).image g := by
    simp [ne,hi]
  have sub (i) (hi : i ∉ s.image g) (ne : i ≠ g v) : s ⊆ S i ∧ g v ∈ (S i).image g := by
    have a := (tr.node i (tail i hi ne)).1
    exact ⟨(subset_insert _ _).trans a,mem_image_of_mem g (a (mem_insert_self v s))⟩
  refine ⟨g,T,hg,keep,⟨?_,?_⟩,?_,pass T (fun _ => by simp [T]) (fun _ _ n => by simp [T,n])⟩
  · intro i hi
    by_cases e : i = g v
    · subst i
      simpa [T] using (show s ⊆ s ∧ ∃ u, g u = g v ∧ Locked G g s u from
        ⟨Subset.rfl, v, rfl, locked⟩)
    obtain ⟨a,b⟩ := tr.node i (tail i hi e)
    rw [show T i = S i by simp [T,e]]
    exact ⟨(subset_insert _ _).trans a,b⟩
  · intro i hi j hj ne
    by_cases e : i = g v
    · subst i
      left
      simpa only [T,ite_eq_left rfl,ite_eq_right ne.symm] using sub j hj ne.symm
    by_cases h : j = g v
    · subst j
      right
      simpa only [T,ite_eq_left rfl,ite_eq_right e] using sub i hi e
    simpa only [T,ite_eq_right e,ite_eq_right h] using tr.ordered i (tail i hi e) j (tail j hj h) ne
  intro i hi
  by_cases e : i = g v
  · subst i
    refine ⟨v,rfl,by simpa [T] using locked,?_⟩
    intro j hj h
    have ne : j ≠ g v := by rintro rfl; exact newc (by simpa [T] using h)
    simpa only [T,ite_eq_right ne] using (tr.node j (tail j hj ne)).1 (mem_insert_self v s)
  obtain ⟨r,er,lr,vis⟩ := roots i (tail i hi e)
  refine ⟨r,er,by simpa [T,e] using lr,?_⟩
  intro j hj h
  have ne : j ≠ g v := by rintro rfl; simp [T,hi] at h
  simp only [T,ite_eq_right ne] at h ⊢
  exact vis j (tail j hj ne) h
termination_by Fintype.card V - s.card
decreasing_by omega

theorem chooseTrace (hf : G.Proper f) (tight : Tight G f s) :
    ∃ (g : V → Fin k) (S : Fin k → Finset V),
      G.Proper g ∧ (∀ u ∈ s, g u = f u) ∧ Trace G g s S ∧ Roots G g s S ∧ Greedy G g s S := by
  obtain ⟨g,T,hg,h,tr,r,history⟩ := greedyTrace hf tight (fun _ => ∅) (by simp [RankedPast])
  refine ⟨g,T,hg,h,tr,r,?_⟩
  intro t ht i hi q eq
  exact history q (fun m => ht (mem_image.mpr ⟨q,m,eq⟩)) i (by simp [eq,ht,hi])
end EarlyColors.Graph.Growth
