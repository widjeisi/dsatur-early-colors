module
public import Completion.FPaint
@[expose] public section
namespace EarlyColors.Flex.V
open Finset Graph
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {p : Par} {e : Bool}
variable {f : V p → Fin (p.m+1)} {s : Finset (V p)} {u : V p}

def ready (p : Par) := insert x (W p ∪ R p)

theorem cap (f : V p → Fin (p.m+1)) (u : V p) (D : Finset (V p)) (sub : D ⊆ s)
    (miss : ∀ w ∈ D, w ∉ nbr e u) : (g p e).sat f s u + D.card ≤ s.card := by
  have b : ((g p e).N u ∩ s) ⊆ s \ D := by
    intro w h
    obtain ⟨e,m⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨m,fun hw => miss w hw e⟩
  have le : (g p e).sat f s u ≤ (s \ D).card := card_image_le.trans (card_le_card b)
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

theorem limitZ (f : V p → Fin (p.m+1)) (sub : ready p ⊆ s) (j : p.Z) (ne : j ≠ z0 p) :
    (g p e).sat f (insert y s) (z j) + 2 ≤ s.card := by
  let E := insert x ((p.skip j).image (r : Fin 6 → V p))
  have sz : E.card = 3 := by
    unfold E
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ h => r.inj h)]
    simp
  have inc : E ⊆ insert y s := by
    intro w hw
    apply mem_insert_of_mem
    apply sub
    rcases mem_insert.mp hw with rfl|a
    · exact mem_insert_self _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    simp [ready,R]
  have no (v) (hv : v ∈ E) : v ∉ nbr e (z j) := by
    rcases mem_insert.mp hv with rfl|a
    · simp [nbr,W]; split_ifs <;> simp [T,C]
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    simp [nbr,W,h,skip_eq,ne]; split_ifs <;> simp [T,C]
  have := cap f (z j) E inc no
  have := card_insert_le y s
  omega


def stage (e : Bool) (s : Finset (V p)) :=
  insert y (insert (special p) (if e then insert (mark p) s else s))

theorem mem_stage {w : V p} : w ∈ stage e s ↔
    w = y ∨ w = special p ∨ (e = true ∧ w = mark p) ∨ w ∈ s := by
  cases e <;> simp [stage]
theorem left_in : s ⊆ stage e s := fun _ h => mem_stage.mpr (.inr (.inr (.inr h)))
theorem yout (i : s ⊆ allB p) : y ∉ s := fun h => by simpa [allB,W,R,T] using i h
theorem t_off (i : p.T) (off : t i ∉ s) : t i ∉ stage e s := by simp [mem_stage,special,mark,off]

theorem guard (hf : (g p e).Proper f) (sub : ready p ⊆ s) (inside : s ⊆ allB p)
    (out : u ∉ stage e s) (nt : u ∉ T p) :
    ((g p e).sat f (stage e s) u + 2 ≤ s.card) ∨
    ((g p e).sat f (stage e s) u + 1 ≤ s.card ∧ (g p e).deg u + 2 ≤ p.m+p.h+8) := by
  have data := out
  rw [mem_stage] at data
  simp only [not_or] at data
  have no : u ∉ ready p := fun h => data.2.2.2 (sub h)
  have := p.room
  have := p.high
  by_cases nz : u ∈ Z p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp nz
    have ne : i ≠ z0 p := fun eq => data.2.1 (by rw [eq])
    have inc : (g p e).N (z i) ∩ stage e s ⊆ (g p e).N (z i) ∩ insert y s := by
      intro v h
      obtain ⟨a,b⟩ := mem_inter.mp h
      refine mem_inter.mpr ⟨a,?_⟩
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c
      · simp
      · change special p ∈ nbr e (z i) at a
        simp [nbr,special,W] at a; split_ifs at a <;> simp [T,C] at a
      · change mark p ∈ nbr e (z i) at a
        simp [mark,nbr,Par.group,show p.box (a0 p) ≠ i from Ne.symm ne,W] at a
        split_ifs at a <;> simp [T,C] at a
      exact mem_insert_of_mem c
    exact .inl ((Nat.add_le_add_right (card_le_card (image_subset_image (f:=f) inc)) 2).trans
      (limitZ (e:=e) f sub i ne))
  by_cases na : u ∈ A p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp na
    have inc : (g p e).seen f (stage e s) (a i) ⊆ {f x,f (mark p)} ∪ (T p ∩ s).image f := by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      obtain ⟨a',b⟩ := mem_inter.mp hv
      change v ∈ nbr e (a i) at a'
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|h
      · simp [nbr,A,T] at a'
        split_ifs at a' <;> simp_all [mark]
      · simp [special,sameX hf,sameZ hf]
      · simp
      have m := inside h
      have noA : v ∉ A p := by cases v <;> simp [allB,W,R,T,A] at m ⊢
      have noz : v ≠ z (p.box i) := by rintro rfl; simp [allB,W,R,T] at m
      have noy : v ≠ y := by rintro rfl; exact yout inside h
      by_cases vv : v = x
      · subst v; simp
      apply mem_union_right
      exact mem_image_of_mem _ (mem_inter.mpr ⟨by
        simp [nbr,noA,noz,vv] at a'
        split_ifs at a' <;> simp_all,h⟩)
    have le := (card_le_card inc).trans (card_union_le _ _)
    have h₁ := card_insert_le (f x) {f (mark p)}
    have h₂ : ((T p ∩ s).image f).card ≤ (T p ∩ s).card := card_image_le
    have inc2 : ready p ∪ (T p ∩ s) ⊆ s := union_subset sub inter_subset_right
    have h₃ := card_le_card inc2
    rw [card_union_of_disjoint (by simp [disjoint_left,ready,W,R,T]),ready,
      card_insert_of_notMem (by simp [W,R]),card_union_of_disjoint (by simp [disjoint_left,W,R]),sizeR] at h₃
    simp only [card_singleton] at h₁
    left;unfold Graph.sat;omega
  by_cases nd : u ∈ D p
  · obtain ⟨i,_,rfl⟩ := mem_image.mp nd
    have inc : (g p e).N (d i) ∩ stage e s ⊆ s \ {x,r i} := by
      intro v h
      obtain ⟨a,b⟩ := mem_inter.mp h
      change v ∈ nbr e (d i) at a
      rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c
      · simp [nbr,W,R,D,T,C] at a
      · simp [special,nbr,W,R,D,T,C,exc] at a
      · simp [mark,nbr,W,R,D,T,C] at a
      apply mem_sdiff.mpr
      refine ⟨c,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> simp [nbr,W,R,D,T,C] at a
    have b := cap_at (f:=f) inc
    have sub2 : ({x,r i} : Finset (V p)) ⊆ s := by
      apply Subset.trans _ sub
      simp [insert_subset_iff,ready,R]
    have le := card_le_card sub2
    rw [card_sdiff_of_subset sub2] at b
    simp at le b
    left; omega
  right
  have prop : (g p e).deg u + 2 ≤ p.m+p.h+8 ∧ y ∉ nbr e u ∧ special p ∉ nbr e u ∧
      mark p ∉ nbr e u ∧ ∃ v ∈ ready p, v ∉ nbr e u := by
    have ny := data.1
    cases u <;> simp [ready,W,R,T,Z,A,D] at no nt nz na nd <;> try contradiction
    · exact ⟨by rw [degO];omega,by simp [nbr,W,R,D,T,C],by simp [special,nbr,W,R,D,T,C],
        by simp [mark,nbr,W,R,D,T,C],x,by simp [ready],by simp [nbr,W,R,D,T,C]⟩
    · exact ⟨by rw [degLeaf];omega,by simp [nbr],by simp [special,nbr],by simp [mark,nbr],
        r 0,by simp [ready,R],by simp [nbr]⟩
    · exact ⟨by rw [degC];omega,by simp [nbr,W,R,D,C],by simp [special,nbr,W,R,D,C,main0],
        by simp [mark,nbr,W,R,D,C],r 1,by simp [ready,R],by simp [nbr,W,R,D,C]⟩
    exact ⟨by apply Nat.le_trans (Nat.add_le_add_right (degL _) 2);omega,by simp [nbr],by simp [special,nbr],
      by simp [mark,nbr],w ⟨0,by omega⟩,by simp [ready,W],by simp [nbr]⟩
  obtain ⟨deg,ny,ns,nm,v,hv,miss⟩ := prop
  have inc : (g p e).N u ∩ stage e s ⊆ s.erase v := by
    intro w h
    obtain ⟨a,b⟩ := mem_inter.mp h
    change w ∈ nbr e u at a
    refine mem_erase.mpr ⟨fun eq => miss (eq ▸ a),?_⟩
    rcases mem_stage.mp b with rfl|rfl|⟨_,rfl⟩|c <;> first | contradiction | assumption
  have b := cap_at (f:=f) inc
  have := card_erase_add_one (sub hv)
  exact ⟨by omega,deg⟩
end EarlyColors.Flex.V
