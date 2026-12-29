module
public import Growth.Trace

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w : V} {i j t : Fin k}

def Touch (G : Graph V) (f : V → Fin k) (v : V) (i : Fin k) :=
  ∃ w ∈ G.N v, f w = i

def Twice (G : Graph V) (f : V → Fin k) (v : V) (i : Fin k) :=
  ∃ x ∈ G.N v, ∃ y ∈ G.N v, x ≠ y ∧ f x = i ∧ f y = i

def Full (G : Graph V) (f : V → Fin k) (v : V) :=
  ∀ i, i ≠ f v → Touch G f v i

theorem Locked.adj (L : Locked G f s v) (hf : G.Proper f) (hi : i ∈ s.image f) :
    Touch G f v i := by
  by_contra no
  let g (x : V) := if x = v then i else f x
  have good : G.Proper g := by
    intro x y e
    have he := G.symm _ _ e
    have h := hf x y e
    have h1 : x = v → f y ≠ i := fun a b => no ⟨y,a ▸ e,b⟩
    have h2 : y = v → f x ≠ i := fun a b => no ⟨x,a ▸ he,b⟩
    have ne : x ≠ y := by rintro rfl; exact G.loopless _ e
    unfold g
    grind
  have keep (x) (hx : x ∈ s) : g x = f x := by
    simp [g,show x ≠ v from fun h => L.out (h ▸ hx)]
  exact L.must g good keep (by simpa [g] using hi)

/-- An unprocessed witness sees every other colour and sees the new one twice. -/
theorem Locked.witness (L : Locked G f s v) (hf : G.Proper f)
    (hi : i ∈ s.image f) (miss : i ∉ G.seen f s v) :
    ∃ w, f w = i ∧ w ∉ s ∧ Full G f w ∧ Twice G f w (f v) := by
  classical
  let B (x : V) := x ∈ G.N v ∧ f x = i
  have off (x) (hx : B x) : x ∉ s :=
    fun a => miss (mem_image.mpr ⟨x,mem_inter.mpr ⟨hx.1,a⟩,hx.2⟩)
  have get : ∃ w, B w ∧ ∀ t, t ≠ i → ∃ y ∈ G.N w, y ≠ v ∧ f y = t := by
    by_contra! h
    let : Nonempty (Fin k) := ⟨i⟩
    choose! d hd using h
    have safe (x) (b : B x) : d x ≠ i ∧ ∀ y ∈ G.N x, y ≠ v → f y ≠ d x := hd x b
    let g (x : V) := if x = v then i else if B x then d x else f x
    have keep (x) (hx : x ∈ s) : g x = f x := by
      simp [g, show x ≠ v from fun e => L.out (e ▸ hx),show ¬B x from fun b => off x b hx]
    have good : G.Proper g := by
      intro x y e
      have he := G.symm _ _ e
      have ne : x ≠ y := by rintro rfl; exact G.loopless _ e
      have diff := hf x y e
      have a (b : B x) := (safe x b).2 y e
      have b (c : B y) := (safe y c).2 x he
      have a1 (c : B x) := (safe x c).1
      have b1 (c : B y) := (safe y c).1
      have ax : B x ↔ x ∈ G.N v ∧ f x = i := Iff.rfl
      have ay : B y ↔ y ∈ G.N v ∧ f y = i := Iff.rfl
      unfold g
      grind
    exact L.must g good keep (by simpa [g] using hi)
  obtain ⟨w,hw,all⟩ := get
  have nv : f v ≠ i := by rintro rfl; exact L.fresh hi
  obtain ⟨y,ey,ny,fy⟩ := all (f v) nv
  refine ⟨w,hw.2,off w hw,?_,v,G.symm _ _ hw.1,y,ey,ny.symm,rfl,fy⟩
  intro t nt
  obtain ⟨z,ez,_,fz⟩ := all t (by rwa [← hw.2])
  exact ⟨z,ez,fz⟩

theorem Locked.after (L : Locked G f s v) (hf : G.Proper f) (ne : i ≠ f v) :
    ∃ u, f u = f v ∧ u ≠ v ∧ Touch G f u i := by
  by_contra! h
  let g (x : V) := if f x = f v ∧ x ≠ v then i else f x
  have keep (x) (hx : x ∈ s) : g x = f x := by
    have no : f x ≠ f v := fun e => L.fresh (mem_image.mpr ⟨x,hx,e⟩)
    simp [g,no]
  have same : g v = f v := by simp [g]
  have good : G.Proper g := by
    intro x y e
    have diff := hf x y e
    have a (b : f x = f v) (n : x ≠ v) : f y ≠ i :=
      fun c => h x b n ⟨y,e,c⟩
    have b (c : f y = f v) (n : y ≠ v) : f x ≠ i :=
      fun d => h y c n ⟨x,G.symm _ _ e,d⟩
    unfold g
    grind
  have old := image_congr keep
  have eq := G.seen_same keep v
  obtain ⟨a,ha,ma⟩ := L.avail
  have L' : Locked G g s v := by
    refine ⟨L.out,by rw [same,old]; exact L.fresh,⟨a,by rwa [old],by rwa [eq]⟩,?_⟩
    intro q hq e
    rw [old]
    exact L.must q hq (fun x hx => (e x hx).trans (keep x hx))
  obtain ⟨w,_,_,_,x,_,y,_,n,fx,fy⟩ := L'.witness good (i := a) (by rwa [old]) (by rwa [eq])
  unfold g at fx fy
  grind

/-- Repartition three classes. A later class is independent, so each of
its vertices could be placed separately if it missed one of the three parts. -/
theorem Locked.third (L : Locked G f s v) (hf : G.Proper f)
    (hi : i ∈ s.image f) (miss : i ∉ G.seen f s v)
    (ht : t ∉ s.image f) (nt : t ≠ f v) :
    ∃ z, f z = t ∧ (Twice G f z i ∨ Twice G f z (f v)) := by
  classical
  have iv : i ≠ f v := fun e => L.fresh (e ▸ hi)
  have it : i ≠ t := fun e => ht (e ▸ hi)
  let p (x : V) :=
    if x = v then i
    else if f x = f v then t
    else if f x = i ∧ x ∈ G.N v then f v else f x
  have keep (x) (hx : x ∈ s) : p x = f x := by
    have n : x ≠ v := fun e => L.out (e ▸ hx)
    have a : f x ≠ f v := fun e => L.fresh (mem_image.mpr ⟨x,hx,e⟩)
    have b : ¬(f x = i ∧ x ∈ G.N v) := fun h =>
      miss (mem_image.mpr ⟨x,mem_inter.mpr ⟨h.2,hx⟩,h.1⟩)
    simp [p,n,a,b]
  have valid (x y) (e : y ∈ G.N x) (nx : f x ≠ t) (ny : f y ≠ t) :
      p y ≠ p x := by
    have rev := G.symm _ _ e
    have diff := hf x y e
    unfold p
    grind
  let sees (z : V) (c : Fin k) := ∃ x ∈ G.N z, f x ≠ t ∧ p x = c
  have get : ∃ z, f z = t ∧ sees z i ∧ sees z (f v) ∧ sees z t := by
    by_contra h
    let d (z : V) := if ¬sees z i then i else if ¬sees z (f v) then f v else t
    have safe (z) (e : f z = t) : ¬sees z (d z) := by
      unfold d
      split
      · assumption
      split
      · assumption
      exact fun q => h ⟨z,e,by tauto,by tauto,q⟩
    let g (x : V) := if f x = t then d x else p x
    have good : G.Proper g := by
      intro x y e
      have diff := hf x y e
      have a (b : f x = t) (c : f y ≠ t) : p y ≠ d x :=
        fun q => safe x b ⟨y,e,c,q⟩
      have b (c : f y = t) (d' : f x ≠ t) : p x ≠ d y :=
        fun q => safe y c ⟨x,G.symm _ _ e,d',q⟩
      have r := valid x y e
      unfold g
      grind
    have old (x) (hx : x ∈ s) : g x = f x := by
      have no : f x ≠ t := fun e => ht (mem_image.mpr ⟨x,hx,e⟩)
      simp [g,no,keep x hx]
    exact L.must g good old (by simpa [g,nt.symm,p] using hi)
  obtain ⟨z,ez,⟨x,ex,nx,px⟩,⟨y,ey,ny,py⟩,u,eu,nu,pu⟩ := get
  have uy : f y = i := by unfold p at py; grind
  have uu : f u = f v ∧ u ≠ v := by unfold p at pu; grind
  refine ⟨z,ez,?_⟩
  by_cases e : x = v
  · right
    exact ⟨x,ex,u,eu,by grind,by rw [e],uu.1⟩
  left
  exact ⟨x,ex,y,ey,by grind,by unfold p at px; grind,uy⟩

end EarlyColors.Graph.Growth

