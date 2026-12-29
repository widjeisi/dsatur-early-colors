module
public import Completion.JoinEscape

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}
variable {A : Finset (Fin k)} {W L B : Fin k → V}
open CoreClique
open scoped Classical
variable {C : Finset (Fin k)} {P Q : Fin k → V} {l b c : Fin k}
  {U : Finset V} {R : V → V}

omit [Fintype V] in
theorem Escape.back {Z : Finset (Fin k)} (sub : A ⊆ Z)
    (move : Escape G g w A) (fw : g w = f w)
    (fix : ∀ z, f z ∉ Z → g z = f z)
    (hit : ∀ z, f z ∈ Z → g z ∈ Z) :
    Escape G f w Z := by
  obtain ⟨m,h,ok,x,y,q⟩ := move
  refine ⟨fw ▸ sub m,h,ok,?_,?_,fun z e => q z (e.trans fw.symm)⟩
  · intro z n
    have r := fix z n
    exact (x z (fun a => n (r ▸ sub a))).trans r
  intro z n
  by_cases a : g z ∈ A
  · exact sub (y z a)
  rw [x z a]
  exact hit z n

theorem TopPairs.rotate (H : TopPairs G f x y S C P Q) (good : G.Proper f)
    (u : l ∈ C) (v : b ∈ C) (z : c ∈ C) (lb : l ≠ b) (lc : l ≠ c) (bc : b ≠ c)
    (na : Q b ∉ G.N (P l)) (nb : Q c ∉ G.N (P b)) (nc : Q l ∉ G.N (P c)) :
    ∃ g : V → Fin k, G.Proper g ∧
      (∀ p i, i ∉ ({l,b,c} : Finset (Fin k)) → (g p = i ↔ f p = i)) ∧
      (∀ p, g p = l → p = P l ∨ p = Q b) := by
  let g := fun p => if p = Q l then c else if p = Q b then l else if p = Q c then b else f p
  have u1 := (H.high _ u).2
  have v1 := (H.high _ v).2
  have z1 := (H.high _ z).2
  have diff (p) (i) (m : i ∉ ({l,b,c} : Finset (Fin k))) : g p = i ↔ f p = i := by
    simp only [mem_insert,mem_singleton,not_or] at m
    unfold g;grind
  have cover (p) :
      (g p = l → p = P l ∨ p = Q b) ∧
      (g p = b → p = P b ∨ p = Q c) ∧
      (g p = c → p = P c ∨ p = Q l) := by
    have := H.both l u p
    have := H.both b v p
    have := H.both c z p
    unfold g;grind
  refine ⟨g,?_,diff,fun p => (cover p).1⟩
  have force (p q a d : V) (e : q ∈ G.N p) (n : d ∉ G.N a)
      (m : p = a ∨ p = d) (h : q = a ∨ q = d) : False := by
    have t := G.loopless p
    have r := G.symm _ _ e
    grind
  intro p q e eq
  by_cases a : g p = l
  · exact force _ _ _ _ e na ((cover p).1 a) ((cover q).1 (eq.trans a))
  by_cases h : g p = b
  · exact force _ _ _ _ e nb ((cover p).2.1 h) ((cover q).2.1 (eq.trans h))
  by_cases n : g p = c
  · exact force _ _ _ _ e nc ((cover p).2.2 n) ((cover q).2.2 (eq.trans n))
  have ns : g p ∉ ({l,b,c} : Finset (Fin k)) := by simp [a,h,n]
  exact good _ _ e (((diff q _ ns).mp eq).trans ((diff p _ ns).mp rfl).symm)

theorem TopPairs.shift (H : TopPairs G f x y S C P Q) (good : G.Proper f)
    (u : l ∈ C) (v : b ∈ C) (z : c ∈ C) (lb : l ≠ b) (lc : l ≠ c) (bc : b ≠ c)
    (na : Q b ∉ G.N (P l)) (nb : Q c ∉ G.N (P b)) (nc : Q l ∉ G.N (P c))
    (fr : f r = f w) (wz : f w ∉ C) (jw : f w ≠ j)
    (jt : j ∉ ({l,b,c} : Finset (Fin k)))
    (only : ∀ p, f p = f w → p ≠ w → Touch G f p j → p = r)
    (a : P l ∉ G.N r) (b0 : Q b ∉ G.N r) :
    Escape G f w {f w,j,l,b,c} := by
  obtain ⟨g,h,e,p⟩ := H.rotate good u v z lb lc bc na nb nc
  have k0 : f w ∉ ({l,b,c} : Finset (Fin k)) :=
    fun m => wz ((show ({l,b,c} : Finset (Fin k)) ⊆ C from
      insert_subset u (insert_subset v (singleton_subset_iff.mpr z))) m)
  have fw := (e w _ k0).mpr rfl
  have gr := (e r _ k0).mpr fr
  have wl : g w ≠ l := fun t => wz ((fw.symm.trans t).symm ▸ u)
  have how (v) (fv : g v = g w) (ne : v ≠ w) (touch : Touch G g v j) : v = r := by
    obtain ⟨q,m,n⟩ := touch
    exact only v ((e v _ k0).mp (fv.trans fw)) ne ⟨q,m,(e q _ jt).mp n⟩
  have no : ¬ Touch G g r l := by
    rintro ⟨q,m,n⟩
    exact (p q n).elim (fun t => a (t ▸ m)) (fun t => b0 (t ▸ m))
  have moved := shift_to_pair h (gr.trans fw.symm) (by rwa [fw]) wl how no
  refine Escape.back ?_ moved fw ?_ ?_
  · simp only [fw,insert_subset_iff,singleton_subset_iff];simp
  · intro s n
    exact (e s _ (by simp at n; simp [n])).mpr rfl
  intro s n
  by_contra off
  have u : g s ∉ ({l,b,c} : Finset (Fin k)) := fun m =>
    off (mem_insert_of_mem (mem_insert_of_mem m))
  exact off (((e s _ u).mp rfl) ▸ n)
end EarlyColors.Graph.Growth
