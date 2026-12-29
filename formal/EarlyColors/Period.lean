module
public import EarlyColors.Gap
public import EarlyColors.Thin

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {n i j l r : ℤ} {p : ℤ → V}
  {u v w x y z : V} {s : Finset V} {k : ℕ} {f : V → Fin k}

def Band (p : ℤ → V) (n l r : ℤ) (s : Finset V) (f : V → Fin 4) : Prop :=
  ∃ a b c : Fin 4, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ s.image f = {a,b,c} ∧
    f (p (l-2)) = a ∧ f (p (l-1)) = b ∧
    (((n+l-r-1)%3 = 0 ∧ f (p (r+1)) = c ∧ f (p (r+2)) = a) ∨
     ((n+l-r-1)%3 = 1 ∧ f (p (r+1)) = b ∧ f (p (r+2)) = c) ∨
     ((n+l-r-1)%3 = 2 ∧ f (p (r+1)) = a ∧ f (p (r+2)) = b))

namespace Gap
variable {g h : V → Fin 4} (A : G.Gap n p s l r)
include A

theorem restrict_band (b : Band p n l r s g) (eq : ∀ z ∈ s, h z = g z) :
    Band p n l r s h := by
  obtain ⟨u,v,w,t⟩ := b
  obtain ⟨a1,a2,b1,b2⟩ := A.borders
  refine ⟨u,v,w,?_⟩
  rw [image_congr eq,eq _ a1,eq _ a2,eq _ b1,eq _ b2]
  exact t

omit [DecidableEq V] A in
theorem equality (b : Band p n l r s g) (rem : (n+l-r-1)%3=1) :
    g (p (l-1)) = g (p (r+1)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := b
  grind

theorem open_color (b : Band p n l r s g) (long : l+2 ≤ r)
    (endpt : v=p l ∨ v=p r) : (s.image g \ G.seen g s v).Nonempty := by
  obtain ⟨x,y,z,d1,d2,d3,cols,l1,l2,e⟩ := b
  have three : (s.image g).card = 3 := by rw [cols]; simp [d1,d2,d3]
  apply sdiff_nonempty_of_card_lt_card
  rw [three]
  rcases endpt with rfl|rfl
  · rw [(A.ends long g).1]; have := card_insert_le (g (p (l-2))) {g (p (l-1))}
    rw [card_singleton] at this; omega
  rw [(A.ends long g).2]; have := card_insert_le (g (p (r+1))) {g (p (r+2))}
  rw [card_singleton] at this; omega

theorem advance_l (b : Band p n l r s g) (_long : l+2 ≤ r)
    (prop : G.Partial (insert (p l) s) g) (old : g (p l) ∈ s.image g) :
    Band p n (l+1) r (insert (p l) s) g := by
  obtain ⟨x,y,z,d1,d2,d3,cols,l1,l2,e⟩ := b
  obtain ⟨a1,a2,rest⟩ := A.borders
  have bad (i) (hi : p i ∈ s) (ei : p i ∈ G.N (p l)) : g (p i) ≠ g (p l) :=
    prop _ (mem_insert_self _ _) _ (mem_insert_of_mem hi) ei
  have x1 := bad _ a1 ((A.sq.edges _ _).mpr (by simp))
  have x2 := bad _ a2 ((A.sq.edges _ _).mpr (by simp))
  have val : g (p l) = z := by
    rw [l1] at x1; rw [l2] at x2
    simp only [cols,mem_insert,mem_singleton] at old
    grind
  refine ⟨y,z,x,d2,d3.symm,d1.symm,?_,?_,?_,?_⟩
  · rw [image_insert,insert_eq_of_mem old,cols]; ext; simp only [mem_insert,mem_singleton]; tauto
  · rw [show l+1-2=l-1 by omega,l2]
  · rw [show l+1-1=l by omega,val]
  rcases e with ⟨t,u,v⟩|⟨t,u,v⟩|⟨t,u,v⟩
  · exact .inr (.inl ⟨by omega,u,v⟩)
  · exact .inr (.inr ⟨by omega,u,v⟩)
  exact .inl ⟨by omega,u,v⟩

theorem advance_r (b : Band p n l r s g) (_long : l+2 ≤ r)
    (prop : G.Partial (insert (p r) s) g) (old : g (p r) ∈ s.image g) :
    Band p n l (r-1) (insert (p r) s) g := by
  obtain ⟨x,y,z,d1,d2,d3,cols,l1,l2,e⟩ := b
  obtain ⟨_,_,a1,a2⟩ := A.borders
  have x1 := prop _ (mem_insert_self _ _) _ (mem_insert_of_mem a1) (A.sq.consecutive r).1
  have x2 := prop _ (mem_insert_self _ _) _ (mem_insert_of_mem a2) (A.sq.consecutive r).2
  refine ⟨x,y,z,d1,d2,d3,by rw [image_insert,insert_eq_of_mem old,cols],l1,l2,?_⟩
  simp only [cols,mem_insert,mem_singleton] at old
  rw [show r-1+1=r by omega,show r-1+2=r+1 by omega]
  rcases e with ⟨t,u,v⟩|⟨t,u,v⟩|⟨t,u,v⟩
  · exact .inr (.inl ⟨by omega,by grind,u⟩)
  · exact .inr (.inr ⟨by omega,by grind,u⟩)
  exact .inl ⟨by omega,by grind,u⟩

theorem advance (b : Band p n l r s g) (long : l+2 ≤ r)
    (prop : G.Partial (insert v s) g) (old : g v ∈ s.image g) (endpt : v=p l ∨ v=p r) :
    ∃ i j, G.Gap n p (insert v s) i j ∧ Band p n i j (insert v s) g ∧ j-i = r-l-1 := by
  rcases endpt with rfl|rfl
  · exact ⟨_,_,A.left long,A.advance_l b long prop old,by omega⟩
  exact ⟨_,_,A.right long,A.advance_r b long prop old,by omega⟩

theorem collapse (b : Band p n l r s g) (prop : G.Proper g)
    (rem : n%3=2) (last : l+2=r) : False := by
  obtain ⟨x,y,z,d1,d2,d3,cols,l1,l2,e⟩ := b
  obtain ⟨_,r1,r2⟩ := e.resolve_left (fun h => by omega)
    |>.resolve_left (fun h => by omega)
  have close (i j : ℤ) (d : i<j) (e : j≤i+2) : g (p i) ≠ g (p j) := by
    apply prop
    apply (A.sq.edges _ _).mpr
    rcases (show i=j-1 ∨ i=j-2 by omega) with v|v <;> rw [v] <;> simp
  have a := close (l-2) l (by omega) (by omega)
  have c := close (l-1) l (by omega) (by omega)
  have d := close (l-1) (l+1) (by omega) (by omega)
  have f := close (l+1) (r+1) (by omega) (by omega)
  have i := close r (r+1) (by omega) (by omega)
  have j := close r (r+2) (by omega) (by omega)
  have u := close l (l+1) (by omega) (by omega)
  have v := close l r (by omega) (by omega)
  have w := close (l+1) r (by omega) (by omega)
  rw [l1] at a; rw [l2] at c d; rw [r1] at f i; rw [r2] at j
  have lim := card_finset_fin_le ({x,y,g (p l),g (p (l+1)),g (p r)} : Finset (Fin 4))
  simp [d1,a,c,d,f.symm,i.symm,j.symm,u,v,w] at lim

variable [Fintype V]

omit A in
theorem blocked {l r : ℤ} {s : Finset V} (gap : G.Gap n p s l r)
    (b : Band p n l r s g) (prop : G.Proper g)
    (rem : n%3=2) (long : l+2 ≤ r) (run : G.Run g s 0) : False := by
  by_cases end3 : l+2=r
  · exact gap.collapse b prop rem end3
  obtain ⟨v,m,ch,tail,cost⟩ := G.uncons run (gap.out (by omega : l ≤ l) (by omega))
  have endpt := gap.endpoint long (fun u _ w _ => prop u w)
    (fun h => False.elim (end3 h)) ch
  have open' := gap.open_color b long endpt
  have old : g v ∈ s.image g := by
    by_contra fresh
    simp [price,fresh,open'] at cost
    omega
  obtain ⟨i,j,more,next,eq⟩ := gap.advance b long (fun u _ w _ => prop u w) old endpt
  have zero : m=0 := by omega
  subst m
  exact blocked more next prop rem (by omega) tail
termination_by (r-l).toNat
decreasing_by omega
end Gap
end EarlyColors.Graph
