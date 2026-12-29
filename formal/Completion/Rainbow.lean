module
public import SplitBound
@[expose] public section
namespace EarlyColors.SplitBound.V
open Finset Graph.Growth.Rigid
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : Par}

/-- Only y and the low-degree auxiliary vertices change colour. -/
def flex (j : p.T) (v : V p) : Fin (p.m+1) :=
  if v = y ∨ v ∈ L p then paint (t j) else paint v

theorem flex_ok (j : p.T) : (g p).Proper (flex j) := by
  have special (v u : V p) (e : v = y ∨ v ∈ L p) (ed : u ∈ nbr v) :
      ¬(u = y ∨ u ∈ L p) ∧ paint u ≠ paint (t j) := by
    have := p.room
    have := p.high
    rcases e with rfl|e
    · cases u <;> simp [nbr,W,R,Z] at ed <;> simp [L,paint,Fin.ext_iff] <;> omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    cases u <;> simp [nbr] at ed <;> simp [L,paint,Fin.ext_iff]; omega
  intro u v ed
  by_cases a : u = y ∨ u ∈ L p
  · have h := special _ _ a ed
    simpa only [flex,ite_eq_left a,ite_eq_right h.1] using h.2
  by_cases b : v = y ∨ v ∈ L p
  · have h := special _ _ b ((g p).symm _ _ ed)
    simpa only [flex,ite_eq_left b,ite_eq_right a] using h.2.symm
  simpa only [flex,ite_eq_right b,ite_eq_right a] using proper p u v ed

def repSet (p : Par) := insert x (front p)

theorem repSize (p : Par) : (repSet p).card = p.m+1-p.h+7 := by
  unfold repSet front
  repeat rw [card_insert_of_notMem (by simp [W,R])]
  rw [card_union_of_disjoint (by simp [disjoint_left,W,R]),sizeW,sizeR]
  have := p.room
  omega

theorem repGood (p : Par) : Rainbow (g p) (p.m+1) (repSet p) := by
  intro u hu v hv ne f good eq
  have miss := x_blocked good
  rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
  · exact ne rfl
  · exact miss (mem_image.mpr ⟨_,b,eq.symm⟩)
  · exact miss (mem_image.mpr ⟨_,a,eq⟩)
  exact ne ((g p).clique_inj good (is_front p) a b eq)

theorem exactR (p : Par) :
    (∃ Q : Finset (V p), x ∈ Q ∧ y ∈ Q ∧ Rainbow (g p) (p.m+1) Q ∧
      Q.card = p.m+1-p.h+7) ∧
    ∀ (u v : V p) (Q : Finset (V p)), (g p).First u → v ∈ (g p).N u →
      (∀ w ∈ (g p).N u, (g p).deg w ≤ (g p).deg v) →
      u ∈ Q → v ∈ Q → Rainbow (g p) (p.m+1) Q → Q.card ≤ p.m+1-p.h+7 := by
  refine ⟨⟨repSet p,by simp [repSet],by simp [repSet,front],repGood p,repSize p⟩,?_⟩
  intro u v Q hu hv best qu qv rain
  have F := first_frame p
  have ux : u = x := by by_contra n;exact (F.first _ n).not_ge (hu _)
  subst u
  have vy : v = y := by by_contra n;exact (F.second _ hv n).not_ge (best y F.edge)
  subst v
  have inj : Set.InjOn (paint (p:=p)) Q := by
    intro i hi j hj eq
    by_contra h
    exact rain i hi j hj h _ (proper p) eq
  have all : (allB p).image paint = univ :=
    eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injOn (onB (proper p)),all_card,card_fin])
  have sub : Q.image paint ⊆ (repSet p).image paint := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨w,hw,eq⟩ := mem_image.mp (show paint b ∈ (allB p).image paint by rw [all];simp)
    rcases mem_insert.mp hw with rfl|a
    · exact mem_image.mpr ⟨_,mem_insert_self _ _,eq⟩
    rcases mem_union.mp a with a|a
    · exact mem_image.mpr ⟨_,mem_insert_of_mem (mem_insert_of_mem a),eq⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    by_cases h : b = y
    · subst b; exact mem_image_of_mem _ (by simp [repSet,front])
    exfalso
    apply rain b hb y qv h _ (flex_ok i)
    unfold flex
    split_ifs <;> first | rfl | exact eq.symm | simp_all
  rw [← repSize p,←card_image_of_injOn inj]
  exact (card_le_card sub).trans card_image_le
end EarlyColors.SplitBound.V
