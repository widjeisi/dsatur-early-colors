module
public import Completion.ClipColor

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

set_option maxHeartbeats 1500000
variable {x y z : V} {d a n : ℕ} {T : Finset V} {J : V → Finset (Fin k)}

def ReprFor (G : Graph V) (f : V → Fin k) (J : V → Finset (Fin k)) (w r : V) :=
  r ≠ w ∧ f r = f w ∧ ∃ j ∈ J w, edges G f (f w) j = 3 ∧
    ∀ v, f v = f w → v ≠ w → Touch G f v j → v = r

def Shiftable  (f : V → Fin k) (B : Finset V)
    (l : V → Fin k) (r : V → V) (v : V) (c : Fin k) :=
  (c = f v ∧ c ∉ B.image f) ∨
  (∃ w ∈ B, f v = f w ∧ v ≠ w ∧ v ≠ r w ∧ c = l w)

namespace Family
variable (F : Family G f x y S (d+a) a T J) (D : Study G f x y S d a)
include F
include D

theorem can_keep (m : w ∈ T) (h : j ∈ J w) (e : edges G f (f w) j = 3) :
    ∃ r, ReprFor G f J w r ∧ Touch G f r j := by
  have p := (F.privateFor w m j h).1
  obtain ⟨v,ev,_,miss⟩ := p.node
  obtain ⟨u,eu,ne⟩ := D.book.another p.paid ev
  have a := p.self D.book.good
  obtain ⟨r,n,b,c,z⟩ := edge_direction p.toRequest D.book.good ev eu ne.symm miss a e
  refine ⟨r,⟨fun eq => a.2.1 (eq ▸ n),b,j,h,e,?_⟩,u,c,eu⟩
  rintro v fv ne ⟨q,hq,fq⟩
  exact (z v fv ne q hq fq).1

variable {B : Finset V} {l : V → Fin k} {r : V → V}

omit D in
theorem out_label (m : w ∈ T) (h : j ∈ J w) (sub : B ⊆ T) : j ∉ B.image f := by
  intro p
  obtain ⟨z,zB,rfl⟩ := mem_image.mp p
  have := (F.privateFor _ m _ h).1.small
  rw [F.size (sub zB)] at this
  contradiction

theorem transfer (labels : ∀ w ∈ B, l w ∈ J w ∧
    ∀ v, f v = f w → v ≠ w → Touch G f v (l w) → v = r w)
    (p : Shiftable f B l r u i) (q : Shiftable f B l r v i)
    (e : v ∈ G.N u) : False := by
  rcases p with ⟨p,_⟩|⟨w,m,fu,ne,d,a⟩ <;> rcases q with ⟨q,_⟩|⟨z,g,fv,n,b,c⟩
  · exact D.book.good u v e (q.symm.trans p)
  · exact b ((labels z g).2 v fv n ⟨u,G.symm _ _ e,p.symm.trans c⟩)
  · exact d ((labels w m).2 u fu ne ⟨v,e,q.symm.trans a⟩)
  · have wz := F.disjoint _ _ _ (a.symm ▸ (labels w m).1) (c.symm ▸ (labels z g).1)
    exact D.book.good u v e (fv.trans ((congrArg f wz).symm.trans fu.symm))

theorem free_count (chi : ∀ c, ∀ p : V → Fin c, G.Proper p → k ≤ c)
    (sub : B ⊆ T) (Z : Finset V) (zB : Z ⊆ B)
    (p : V → V) (rp : ∀ w ∈ B, ReprFor G f J w (r w) ∧ p w ∈ B \ Z)
    (safe : ∀ w ∈ B, ∀ v ∈ B, r v ∈ G.N (r w) → p v ≠ p w)
    (q : V → V) (qz : ∀ w ∈ B, q w ∈ Z)
    (free : ∀ w ∈ B, ∀ v ∈ B, v ∈ G.N w → q v ≠ q w) :
    ∀ z ∈ Z, ∃ w ∈ B, q w = z := by
  classical
  have select (w) : ∃ j, w ∈ B → j ∈ J w ∧
      ∀ v, f v = f w → v ≠ w → Touch G f v j → v = r w := by
    by_cases m : w ∈ B
    · obtain ⟨j,h,_,b⟩ := (rp w m).1.2.2
      exact ⟨j,fun _ => ⟨h,b⟩⟩
    exact ⟨f w,fun h => (m h).elim⟩
  choose l labels using select
  let paint (v : V) (c : Fin k) :=
      (Shiftable f B l r v c ∧ c ∉ B.image f) ∨
      (∃ w ∈ B, v = r w ∧ c = f (p w)) ∨ (∃ w ∈ B, v = w ∧ c = f (q w))
  have existsC (v) : ∃ c, paint v c := by
    by_cases m : f v ∈ B.image f
    · obtain ⟨w,h,eq⟩ := mem_image.mp m
      by_cases e : v = w
      · exact ⟨_,.inr (.inr ⟨w,h,e,rfl⟩)⟩
      by_cases a : v = r w
      · exact ⟨_,.inr (.inl ⟨w,h,a,rfl⟩)⟩
      exact ⟨l w,.inl ⟨.inr ⟨w,h,eq.symm,e,a,rfl⟩,F.out_label (sub h) (labels w h).1 sub⟩⟩
    exact ⟨f v,.inl ⟨.inl ⟨rfl,m⟩,m⟩⟩
  choose g h using existsC
  have pb (w) (m : w ∈ B) := (mem_sdiff.mp (rp w m).2).1
  have np (w) (m : w ∈ B) := (mem_sdiff.mp (rp w m).2).2
  have diff (w) (m : w ∈ B) (v) (n : v ∈ B) : f (p w) ≠ f (q v) :=
    fun eq => np w m ((F.injective (sub (pb _ m)) (sub (zB (qz v n))) eq).symm ▸ qz v n)
  have proper : G.Proper g := by
    intro u v e eq
    have b := h v
    rw [eq] at b
    rcases h u with ⟨a,m⟩|⟨w,m,rfl,bw⟩|⟨w,m,rfl,bw⟩ <;>
      rcases b with ⟨c,n⟩|⟨z,n,rfl,bz⟩|⟨z,n,rfl,bz⟩
    · exact F.transfer D labels a c e
    · exact m (bz.symm ▸ mem_image_of_mem _ (pb z n))
    · exact m (bz.symm ▸ mem_image_of_mem _ (zB (qz v n)))
    · exact n (bw.symm ▸ mem_image_of_mem _ (pb w m))
    · exact safe w m z n e (F.injective (sub (pb z n)) (sub (pb w m)) (bz.symm.trans bw))
    · exact diff w m v n (bw.symm.trans bz)
    · exact n (bw.symm ▸ mem_image_of_mem _ (zB (qz u m)))
    · exact diff z n u m (bz.symm.trans bw)
    · exact free u m v n e (F.injective (sub (zB (qz v n))) (sub (zB (qz u m))) (bz.symm.trans bw))
  intro z hz
  obtain ⟨v,b⟩ := all_used chi proper (f z)
  have a := h v
  rw [b] at a
  rcases a with ⟨_,n⟩|⟨w,m,_,c⟩|⟨w,m,_,c⟩
  · exact False.elim (n (mem_image_of_mem _ (zB hz)))
  · exact False.elim (np w m (F.injective (sub (zB hz)) (sub (pb w m)) c ▸ hz))
  exact ⟨w,m,F.injective (sub (zB (qz w m))) (sub (zB hz)) c.symm⟩
end Family
end EarlyColors.Graph.Growth
