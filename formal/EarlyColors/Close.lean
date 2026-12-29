module
public import EarlyColors.Period

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}

variable [Fintype V] {ρ : V → ℕ} {g : V → Fin 4}

def ZeroTail (G : Graph V) (ρ : V → ℕ) (s : Finset V) (g : V → Fin 4) :=
  ∃ q, G.Proper q ∧ (∀ z ∈ s, q z = g z) ∧ G.Ranked q ρ s 0

theorem zero_step {h : V → Fin 4} (top : G.Top g s ρ v) (old : h v ∈ s.image h)
    (eq : ∀ z ∈ s, h z = g z) (tail : G.ZeroTail ρ (insert v s) h) :
    G.ZeroTail ρ s g := by
  obtain ⟨q,hq,keep,r⟩ := tail
  have same (u) (hu : u ∈ s) := (keep u (mem_insert_of_mem hu)).trans (eq u hu)
  have new := top_same top same
  have used : q v ∈ s.image q := by
    rw [keep _ (mem_insert_self _ _),image_congr (show ∀ z ∈ s, q z = h z from
      fun z hz => keep z (mem_insert_of_mem hz))]
    exact old
  have pc : G.price q s v = 0 := by simp [price,used]
  have step := Ranked.step new.1 new.2 r
  rw [pc] at step
  exact ⟨q,hq,same,step⟩

theorem close_pair {a b c : Fin 4} (top : G.Top g s ρ v)
    (prop : G.Partial s g) (colors : s.image g = {a,b,c})
    (first : c ∉ G.seen g s v) (last : G.seen g s w = {a,b})
    (out : w ∉ s) (adj : v ∈ G.N w) (full : insert w (insert v s) = univ) :
    G.ZeroTail ρ s g := by
  have diff : w ≠ v := fun e => G.loopless _ (e ▸ adj)
  have outside : w ∉ insert v s := by simp [diff,out]
  obtain ⟨h,hh,hv,eq⟩ := add_fixed prop top.1.1 c (fun u hu e same =>
    first (mem_image.mpr ⟨u,mem_inter.mpr ⟨e,hu⟩,same⟩))
  have old : h v ∈ s.image h := by rw [hv,image_congr eq,colors]; simp
  have all : (insert v s).image h = {a,b,c} := by
    rw [image_insert,insert_eq_of_mem old,image_congr eq,colors]
  have small : G.sat h (insert v s) w < 4 := by
    have sub : G.seen h (insert v s) w ⊆ (insert v s).image h :=
      image_subset_image inter_subset_right
    rw [all] at sub
    have le := card_le_card sub
    have hi := card_insert_le a {b,c}
    have lo := card_insert_le b {c}
    rw [card_singleton] at lo
    unfold sat; omega
  obtain ⟨q,hq,keep⟩ := add_color hh outside small
  rw [full] at hq
  have unique (u) (hu : u ∉ insert v s) : u=w := by
    have e : u ∈ insert w (insert v s) := by rw [full]; simp
    exact (mem_insert.mp e).resolve_right hu
  have best : G.Top q (insert v s) ρ w := by
    refine ⟨⟨outside,?_⟩,?_⟩
    · intro u hu; rw [unique u hu]; exact ⟨le_rfl,fun _ => le_rfl⟩
    exact fun u hu ne => False.elim (ne (unique _ hu))
  have same : G.seen q (insert v s) w = (insert v s).image q := by
    rw [seen_same G keep,image_congr keep,all]
    have i : G.N w ∩ insert v s = insert v (G.N w ∩ s) := by
      ext z; simp only [mem_inter,mem_insert]; grind
    have a' := seen_same G eq w
    unfold seen at *
    rw [i,image_insert,a',last,hv]; ext; simp only [mem_insert,mem_singleton]; tauto
  have pc : G.price q (insert v s) w = 0 := by simp [price,same]
  have lastStep : G.Ranked q ρ (insert w (insert v s)) 0 := by rw [full]; exact .done
  have tail := Ranked.step best.1 best.2 lastStep
  rw [pc] at tail
  exact zero_step top old eq ⟨q,fun i j e => hq i (mem_univ _) j (mem_univ _) e,keep,tail⟩

namespace Gap
theorem end_two (A : G.Gap n p s l r) (b : Band p n l r s g)
    (prop : G.Partial s g) (inj : Function.Injective ρ) (rem : n%3=1)
    (end2 : l+1=r) : G.ZeroTail ρ s g := by
  obtain ⟨x,y,z,d1,d2,d3,cols,l1,l2,e⟩ := b
  obtain ⟨_,r1,r2⟩ := e.resolve_left (fun h => by omega)
    |>.resolve_left (fun h => by omega)
  have lo := A.out (i:=l) le_rfl (by omega)
  have ro := A.out (i:=r) (by omega) le_rfl
  have nonfinal : s ≠ univ := fun e => lo (by rw [e]; simp)
  obtain ⟨a1,a2,b1,b2⟩ := A.borders
  have el : G.N (p l) ∩ s = {p (l-2),p (l-1),p (r+1)} := by
    ext t; simp only [mem_inter,A.sq.edges,mem_insert,mem_singleton]
    rw [end2,show l+2=r+1 by omega]; grind
  have er : G.N (p r) ∩ s = {p (l-1),p (r+1),p (r+2)} := by
    ext t; simp only [mem_inter,A.sq.edges,mem_insert,mem_singleton]
    rw [show r-2=l-1 by omega,show r-1=l by omega]; grind
  have left : G.seen g s (p l) = {x,y} := by
    rw [seen,el]; simp only [image_insert,image_singleton,l1,l2,r1]
    ext; simp only [mem_insert,mem_singleton]; tauto
  have right : G.seen g s (p r) = {x,y} := by
    rw [seen,er]; simp only [image_insert,image_singleton,l2,r1,r2]
    ext; simp only [mem_insert,mem_singleton]; tauto
  have either (u) (out : u ∉ s) : u=p l ∨ u=p r := by
    obtain ⟨j,lo,hi,rfl⟩ := (A.range _).mp out
    rcases (show j=l ∨ j=r by omega) with eq|eq <;> simp [eq]
  have full : insert (p r) (insert (p l) s) = univ := by
    ext u; simp only [mem_insert,mem_univ,iff_true]; specialize either u; tauto
  have lr : p r ∈ G.N (p l) := end2 ▸ (A.sq.consecutive l).1
  obtain ⟨v,top⟩ := G.choose_rank g s nonfinal inj
  rcases either v top.1.1 with eq|eq
  · subst v
    exact close_pair top prop cols (by rw [left]; simp [d2.symm,d3.symm]) right ro (G.symm _ _ lr) full
  subst v
  exact close_pair top prop cols (by rw [right]; simp [d2.symm,d3.symm]) left lo lr
    (by rw [insert_comm]; exact full)

theorem zero {l r : ℤ} {s : Finset V} {g : V → Fin 4}
    (A : G.Gap n p s l r) (b : Band p n l r s g) (prop : G.Partial s g)
    (inj : Function.Injective ρ) (rem : n%3=1) : G.ZeroTail ρ s g := by
  have length := A.len
  by_cases two : l+1=r
  · exact A.end_two b prop inj rem two
  have long : l+2 ≤ r := by omega
  obtain ⟨v,top⟩ := G.choose_rank g s
    (fun e => A.out (i:=l) le_rfl (by omega) (by rw [e];simp)) inj
  have endpt := A.endpoint long prop (fun e => equality b (by omega)) top.1
  obtain ⟨c,hc⟩ := A.open_color b long endpt
  obtain ⟨old,miss⟩ := mem_sdiff.mp hc
  obtain ⟨h,hh,val,eq⟩ := add_fixed prop top.1.1 c (fun u hu e same =>
    miss (mem_image.mpr ⟨u,mem_inter.mpr ⟨e,hu⟩,same⟩))
  have use : h v ∈ s.image h := by rw [val,image_congr eq]; exact old
  obtain ⟨i,j,gap,band,size⟩ := A.advance (A.restrict_band b eq) long hh use endpt
  exact zero_step top use eq (zero gap band hh inj rem)
termination_by (r-l).toNat
decreasing_by omega

end Gap
end EarlyColors.Graph
