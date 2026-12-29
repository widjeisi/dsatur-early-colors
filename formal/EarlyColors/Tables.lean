module
public import EarlyColors.Extension

@[expose] public section
namespace EarlyColors.Graph
open Finset
set_option autoImplicit false

/-- Binary bag tree. Extra copies of a parent bag can split a node with
    many children. Each child table is indexed by colors on its bag. -/
inductive Tree (V : Type) where
  | leaf (b : Finset V)
  | fork (b : Finset V) (left right : Tree V)

namespace Tree
variable {V : Type} [DecidableEq V] {k : ℕ} {G : Graph V}

def root : Tree V → Finset V
  | .leaf b => b
  | .fork b _ _ => b

def verts : Tree V → Finset V
  | .leaf b => b
  | .fork b a c => b ∪ (verts a ∪ verts c)

def valid (G : Graph V) : Tree V → Prop
  | .leaf _ => True
  | .fork b l r =>
    valid G l ∧ valid G r ∧
    (b ∩ l.verts) ⊆ l.root ∧ (b ∩ r.verts) ⊆ r.root ∧
    (l.verts ∩ r.verts) ⊆ b ∧
    (∀ u ∈ b ∪ (l.verts ∪ r.verts), ∀ v ∈ b ∪ (l.verts ∪ r.verts), v ∈ G.N u →
      (u ∈ b ∧ v ∈ b) ∨ (u ∈ l.verts ∧ v ∈ l.verts) ∨ (u ∈ r.verts ∧ v ∈ r.verts))

def Agrees (s : Finset V) (f g : V → Fin k) : Prop :=
  ∀ u ∈ s, f u = g u

def localRow (G : Graph V) (s : Finset V) (f : V → Fin k) (b : Finset V) (g : V → Fin k) :=
  G.Partial b g ∧ Agrees (s ∩ b) g f

def accepts (G : Graph V) (s : Finset V) (f : V → Fin k) :
    Tree V → (V → Fin k) → Prop
  | .leaf b, g => localRow G s f b g
  | .fork b l r, g =>
    localRow G s f b g ∧
      (∃ a, accepts G s f l a ∧ Agrees (b ∩ l.root) a g) ∧
      (∃ a, accepts G s f r a ∧ Agrees (b ∩ r.root) a g)

theorem root_sub (t : Tree V) : t.root ⊆ t.verts := by
  cases t
  · exact fun _ h => h
  · exact subset_union_left

variable {s : Finset V} {f g : V → Fin k}

theorem complete (t : Tree V) (ok : G.Partial t.verts g)
    (fix : Agrees (s ∩ t.verts) g f) : accepts G s f t g := by
  induction t with
  | leaf b => exact ⟨ok,fix⟩
  | fork b l r ihl ihr =>
    have sl : l.verts ⊆ (fork b l r).verts :=
      fun _ h => mem_union_right _ (mem_union_left _ h)
    have sr : r.verts ⊆ (fork b l r).verts :=
      fun _ h => mem_union_right _ (mem_union_right _ h)
    have down (a : Finset V) (ha : a ⊆ (fork b l r).verts) :
        localRow G s f a g := by
      constructor
      · exact fun u hu v hv => ok u (ha hu) v (ha hv)
      · intro u hu
        obtain ⟨us,ua⟩ := mem_inter.mp hu
        exact fix u (mem_inter.mpr ⟨us,ha ua⟩)
    exact ⟨down b subset_union_left,
      ⟨g,ihl (down _ sl).1 (down _ sl).2,fun _ _ => rfl⟩,
      ⟨g,ihr (down _ sr).1 (down _ sr).2,fun _ _ => rfl⟩⟩

theorem sound {t : Tree V} (good : valid G t) (row : accepts G s f t g) :
    ∃ p, G.Partial t.verts p ∧ Agrees (s ∩ t.verts) p f ∧ Agrees t.root p g := by
  induction t generalizing g with
  | leaf b => exact ⟨g,row.1,row.2,fun _ _ => rfl⟩
  | fork b l r ihl ihr =>
    obtain ⟨gl,gr,cl,cr,sep,cover⟩ := good
    obtain ⟨here,⟨a,al,ma⟩,⟨c,ar,mc⟩⟩ := row
    obtain ⟨p,hp,fp,ap⟩ := ihl gl al
    obtain ⟨q,hq,fq,cq⟩ := ihr gr ar
    let h : V → Fin k := fun u => if u ∈ b then g u else if u ∈ l.verts then p u else q u
    have mid : Agrees b h g := fun u hu => by simp [h,hu]
    have left : Agrees l.verts h p := by
      intro u hu
      by_cases hb : u ∈ b
      · have ul := cl (mem_inter.mpr ⟨hb,hu⟩)
        exact (mid u hb).trans ((ma u (mem_inter.mpr ⟨hb,ul⟩)).symm.trans (ap u ul).symm)
      simp [h,hb,hu]
    have right : Agrees r.verts h q := by
      intro u hu
      by_cases hb : u ∈ b
      · have ur := cr (mem_inter.mpr ⟨hb,hu⟩)
        exact (mid u hb).trans ((mc u (mem_inter.mpr ⟨hb,ur⟩)).symm.trans (cq u ur).symm)
      have nl : u ∉ l.verts := fun hl => hb (sep (mem_inter.mpr ⟨hl,hu⟩))
      simp [h,hb,nl]
    refine ⟨h,?_,?_,mid⟩
    · intro u hu v hv edge
      rcases cover u hu v hv edge with h0|h1|h2
      · rw [mid u h0.1,mid v h0.2]; exact here.1 u h0.1 v h0.2 edge
      · rw [left u h1.1,left v h1.2]; exact hp u h1.1 v h1.2 edge
      · rw [right u h2.1,right v h2.2]; exact hq u h2.1 v h2.2 edge
    · intro u hu
      obtain ⟨us,incl⟩ := mem_inter.mp hu
      simp only [verts,mem_union] at incl
      rcases incl with ub|ul|ur
      · exact (mid _ ub).trans (here.2 _ (mem_inter.mpr ⟨us,ub⟩))
      · exact (left _ ul).trans (fp _ (mem_inter.mpr ⟨us,ul⟩))
      · exact (right _ ur).trans (fq _ (mem_inter.mpr ⟨us,ur⟩))

theorem table_iff [Fintype V] {t : Tree V} (good : valid G t) (full : t.verts = univ) :
    (∃ g, accepts G s f t g) ↔ ∃ p, G.Proper p ∧ Agrees s p f := by
  constructor
  · rintro ⟨g,a⟩
    obtain ⟨p,hp,hf,_⟩ := sound good a
    rw [full] at hp hf
    exact ⟨p,fun u v e => hp u (mem_univ _) v (mem_univ _) e,by simpa using hf⟩
  · rintro ⟨p,hp,hf⟩
    exact ⟨p,complete t (fun u _ v _ => hp u v) (fun u hu => hf u (mem_inter.mp hu).1)⟩

end Tree
end EarlyColors.Graph
