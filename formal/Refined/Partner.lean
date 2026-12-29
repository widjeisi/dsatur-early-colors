module
public import Refined.Roots

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

/-- A paid pair and a locally available colour. -/
structure Request (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (i j : Fin k) : Prop where
  paid : j ∉ s.image f
  small : (cls f j).card ≤ 2
  old : i ∈ (S j).image f
  node : ∃ v, f v = j ∧ Locked G f (S j) v ∧ i ∉ G.seen f (S j) v

def Supports (G : Graph V) (f : V → Fin k) (S : Fin k → Finset V)
    (i j : Fin k) (w : V) :=
  f w = i ∧ w ∉ S j ∧ Full G f w ∧ Twice G f w j

structure PrivateFor (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (i : Fin k) (w : V) (j : Fin k) : Prop extends
    Request G f s S i j where
  unique : ∀ x, Supports G f S i j x → x = w

theorem Request.some (R : Request G f s S i j) (good : G.Proper f) :
    ∃ w, Supports G f S i j w := by
  obtain ⟨v,eq,L,miss⟩ := R.node
  obtain ⟨w,fw,out,full,tw⟩ := L.witness good R.old miss
  exact ⟨w,fw,out,full,eq ▸ tw⟩

theorem PrivateFor.self (R : PrivateFor G f s S i w j) (good : G.Proper f) :
    Supports G f S i j w := by
  obtain ⟨a,h⟩ := R.some good
  exact (R.unique a h) ▸ h

theorem Request.fresh (R : Request G f s S i j) : j ∉ (S j).image f := by
  obtain ⟨v,eq,L,_⟩ := R.node
  exact eq ▸ L.fresh

theorem pair_cases (small : (cls f j).card ≤ 2) (ev : f v = j) (eu : f u = j)
    (ne : u ≠ v) (x) (hx : f x = j) : x = v ∨ x = u := by
  have sub : ({u,v} : Finset V) ⊆ cls f j :=
    insert_subset (mem_cls.mpr eu) (singleton_subset_iff.mpr (mem_cls.mpr ev))
  have eq := eq_of_subset_of_card_le sub ((card_pair ne).symm ▸ small : (cls f j).card ≤ ({u,v} : Finset V).card)
  have m : x ∈ ({u,v} : Finset V) := eq.symm ▸ (mem_cls.mpr hx : x ∈ cls f j)
  exact ((mem_insert.mp m).imp_right mem_singleton.mp).symm

omit [Fintype V] in
theorem one_of_two (v : V) (hit : Twice G g w (g v))
    (gpair : ∀ x, g x = g v → x = v ∨ x = p) :
    v ∈ G.N w ∧ p ∈ G.N w := by
  obtain ⟨a,ha,b,hb,n,ca,cb⟩ := hit
  have := gpair a ca
  have := gpair b cb
  grind

/-- Exchange the partners of the two pairs. Every private witness of j
must touch the new partner when nobody of colour i in the unvisited
part has two neighbours of colour t. -/
theorem partner (R : PrivateFor G f s S i w j) (good : G.Proper f)
    (ev : f v = j) (L : Locked G f (S j) v) (miss : i ∉ G.seen f (S j) v)
    (eu : f u = j) (uv : u ≠ v)
    (nt : t ∉ (S j).image f) (tj : t ≠ j)
    (ep : f p = t) (eq : f q = t) (pq : p ≠ q)
    (tpair : ∀ x, f x = t → x = p ∨ x = q)
    (vp : p ∉ G.N v) (uq : q ∉ G.N u)
    (sparse : ∀ x, f x = i → x ∉ S j → ¬ Twice G f x t) :
    p ∈ G.N w := by
  classical
  have ji : j ≠ i := fun a => R.fresh (a.symm ▸ R.old)
  have ti : t ≠ i := fun a => nt (a.symm ▸ R.old)
  have jpair := pair_cases R.small ev eu uv
  let g (x : V) := if x = u then t else if x = p then j else f x
  have gj (x) : g x = j ↔ x = v ∨ x = p := by
    have := jpair x
    unfold g
    grind
  have gt (x) : g x = t ↔ x = u ∨ x = q := by
    have := tpair x
    unfold g
    grind
  have gi (x) : g x = i ↔ f x = i := by unfold g; grind
  have valid : G.Proper g := by
    intro x y h
    have rev := G.symm _ _ h
    have a := good x y h
    have b := gj x
    have c := gj y
    have d := gt x
    have d' := gt y
    have rem (z) : g z = j ∨ g z = t ∨ g z = f z := by unfold g; grind
    have := rem x
    have := rem y
    grind
  have keep (x) (hx : x ∈ S j) : g x = f x := by
    have a := mem_image_of_mem f hx
    have b : x ≠ u := by rintro rfl; exact R.fresh (eu ▸ a)
    have c : x ≠ p := by rintro rfl; exact nt (ep ▸ a)
    simp [g,b,c]
  have same := image_congr keep
  have gv : g v = j := (gj v).mpr (.inl rfl)
  have ll : Locked G g (S j) v := by
    refine ⟨L.out,by rw [gv,same]; exact R.fresh,
      ⟨i,by rw [same]; exact R.old,by rwa [seen_same G keep]⟩,?_⟩
    intro h hh kk
    rw [same]
    exact L.must h hh (fun x hx => (kk x hx).trans (keep x hx))
  obtain ⟨a,ea,off,all,tw⟩ := ll.witness valid (i := i) (same.symm ▸ R.old)
    (by rwa [seen_same G keep])
  have fi := (gi a).mp ea
  have doub := one_of_two (p := p) v tw (by rw [gv]; exact fun x => (gj x).mp)
  have adj : u ∈ G.N a := by
    obtain ⟨x,hx,tx⟩ := all t (by rwa [ea])
    rcases (gt x).mp tx with rfl|rfl
    · exact hx
    exact False.elim (sparse a fi off ⟨p,doub.2,x,hx,pq,ep,eq⟩)
  have full : Full G f a := by
    intro c hc
    by_cases h : c = j
    · exact ⟨v,doub.1,ev.trans h.symm⟩
    by_cases h' : c = t
    · exact ⟨p,doub.2,ep.trans h'.symm⟩
    obtain ⟨x,hx,cx⟩ := all c (by rwa [ea,← fi])
    refine ⟨x,hx,?_⟩
    unfold g at cx
    grind
  have aw := R.unique a ⟨fi,off,full,v,doub.1,u,adj,uv.symm,ev,eu⟩
  exact aw ▸ doub.2

/-- The new partner must also see an already fixed vertex of i. -/
theorem prior (R : Request G f s S i j) (good : G.Proper f)
    (ev : f v = j) (L : Locked G f (S j) v) (miss : i ∉ G.seen f (S j) v)
    (eu : f u = j) (uv : u ≠ v)
    (nt : t ∉ (S j).image f) (tj : t ≠ j)
    (ep : f p = t) (eq : f q = t) (pq : p ≠ q)
    (tpair : ∀ x, f x = t → x = p ∨ x = q)
    (vp : p ∉ G.N v) (uq : q ∉ G.N u) :
    ∃ a ∈ S j, f a = i ∧ a ∈ G.N p := by
  classical
  by_contra no
  have ji : j ≠ i := fun a => R.fresh (a.symm ▸ R.old)
  have ti : t ≠ i := fun a => nt (a.symm ▸ R.old)
  have jpair := pair_cases R.small ev eu uv
  let g (x : V) := if x = v ∨ x = p then i else if f x = i ∧ x ∉ S j then t
    else if x = q then j else f x
  have byv (a) (ha : a ∈ S j) (fa : f a = i) (e : a ∈ G.N v) : False :=
    miss (mem_image.mpr ⟨a,mem_inter.mpr ⟨e,ha⟩,fa⟩)
  have byp (a) (ha : a ∈ S j) (fa : f a = i) (e : a ∈ G.N p) : False :=
    no ⟨a,ha,fa,e⟩
  have casesG (x) : (g x = i ∧ (x = v ∨ x = p ∨ (f x = i ∧ x ∈ S j))) ∨
      (g x = j ∧ (x = u ∨ x = q)) ∨ (g x = t ∧ f x = i) ∨
      (g x = f x ∧ f x ≠ i ∧ f x ≠ j ∧ f x ≠ t) := by
    have := jpair x
    have := tpair x
    unfold g
    grind
  have valid : G.Proper g := by
    intro x y h
    have rev := G.symm _ _ h
    have a := good x y h
    have := casesG x
    have := casesG y
    have bx := byv x
    have bxx := byp x
    have by' := byv y
    have byy := byp y
    grind
  have keep (x) (hx : x ∈ S j) : g x = f x := by
    have a := mem_image_of_mem f hx
    have b : f x ≠ j := fun eq => R.fresh (eq ▸ a)
    have c : f x ≠ t := fun eq => nt (eq ▸ a)
    unfold g
    grind
  exact L.must g valid keep (by simp [g,R.old])

end EarlyColors.Graph.Growth

