module
public import Refined.Partner

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}


/-- Colours not yet in the prefix. -/
def rest (f : V → Fin k) (S : Fin k → Finset V) (j : Fin k) := univ \ (S j).image f

def dense (G : Graph V) (f : V → Fin k) (j : Fin k) :=
  univ.filter fun t => 3 ≤ edges G f j t

namespace Book
variable (B : Book G f s S e)
include B

theorem few_doubles (x : V) (D : Finset (Fin k))
    (base : ∀ a, a ∉ D → a ≠ f x → Touch G f x a) :
    (targets G f x).card ≤ e+1+D.card := by
  classical
  have h (a) (_ : a ∈ (univ : Finset (Fin k))) :
      1 + (if a ∈ targets G f x then 1 else 0) ≤ cnt G f x a +
      (if a = f x then 1 else 0) + (if a ∈ D then 1 else 0) := by
    split
    · rename_i n
      unfold targets at n
      have := two_cnt (mem_filter.mp n).2
      omega
    split
    · omega
    rename_i ne
    split
    · omega
    rename_i n
    have := one_cnt (base a n ne)
    omega
  have a := sum_le_sum h
  simp only [sum_add_distrib,weight,point,sum_cnt] at a
  simp at a
  have := B.degree x
  omega

theorem few_of_full (x : V) (h : Full G f x) : (targets G f x).card ≤ e+1 := by
  simpa using B.few_doubles x ∅ (fun a _ n => h a n)

theorem few_dense (hj : j ∉ s.image f) (small : (cls f j).card ≤ 2) :
    (dense G f j).card ≤ 2*(e+1) := by
  have h (t) (_ : t ∈ (univ : Finset (Fin k))) :
      2 + (if t ∈ dense G f j then 1 else 0) ≤
      edges G f j t + (if t = j then 2 else 0) := by
    split
    · rename_i he
      have := (mem_filter.mp he).2
      omega
    split
    · omega
    rename_i n
    have := B.separation hj (Ne.symm n)
    omega
  have a := sum_le_sum h
  simp only [sum_add_distrib,weight,point] at a
  simp at a
  have := B.total j small
  omega

theorem later_paid (hj : j ∉ s.image f) (nt : t ∉ (S j).image f) (ntj : t ≠ j) :
    t ∉ s.image f ∧ j ∈ (S t).image f := by
  have out : t ∉ s.image f := fun h => nt (image_subset_image (B.tr.node j hj).1 h)
  refine ⟨out,?_⟩
  rcases B.tr.ordered j hj t out ntj.symm with ⟨_,h⟩|⟨_,h⟩
  · exact h
  exact False.elim (nt h)

theorem later_touch (hj : j ∉ s.image f) (nt : t ∉ (S j).image f) (tj : t ≠ j)
    (sm : (cls f t).card ≤ 2) (ep : f p = t) : Touch G f p j := by
  obtain ⟨out,vis⟩ := B.later_paid hj nt tj
  obtain ⟨_,a,ea,A⟩ := B.tr.node t out
  obtain ⟨b,eb,ba,hit⟩ := A.after B.good (i := j) (by rw [ea]; exact tj.symm)
  rcases pair_cases sm ea (eb.trans ea) ba p ep with rfl|rfl
  · exact A.adj B.good vis
  exact hit

theorem another (ht : t ∉ s.image f) (_ep : f p = t) :
    ∃ q, f q = t ∧ p ≠ q := by
  by_contra no
  have sub : cls f t ⊆ {p} := fun x h =>
    mem_singleton.mpr (by by_contra ne; exact no ⟨x,mem_cls.mp h,Ne.symm ne⟩)
  have := card_le_card sub
  rw [card_singleton] at this
  have := B.paid_two ht
  omega

/-- Outside a short exceptional set there is one endpoint seen both by
the private witness and by some vertex already fixed in its colour. -/
theorem test_set (R : PrivateFor G f s S i w j) :
    ∃ D : Finset (Fin k), D.card ≤ 4*(e+1) ∧ j ∈ D ∧
    ∀ t, t ∉ D → t ∉ (S j).image f → (cls f t).card ≤ 2 →
    (∀ x, f x = i → x ∉ S j → ¬ Twice G f x t) →
    ∃ p, f p = t ∧ p ∈ G.N w ∧ ∃ a ∈ S j, f a = i ∧ a ∈ G.N p := by
  classical
  obtain ⟨v,ev,L,miss⟩ := R.node
  obtain ⟨u,fu,uv,_⟩ := L.after B.good (i := i) (fun h => L.fresh (h ▸ R.old))
  have eu := fu.trans ev
  have full : Full G f u := by
    intro a ne
    obtain ⟨x,fx,xv,hx⟩ := L.after B.good (i := a) (by rwa [←fu])
    rcases pair_cases R.small ev eu uv x (fx.trans ev) with h|h
    · exact False.elim (xv h)
    exact h ▸ hx
  let D := insert j (dense G f j ∪ targets G f u)
  refine ⟨D,?_,mem_insert_self _ _,?_⟩
  · have := B.few_dense R.paid R.small
    have := B.few_of_full u full
    have h := card_union_le (dense G f j) (targets G f u)
    have := card_insert_le j (dense G f j ∪ targets G f u)
    unfold D
    omega
  intro t off nt sm sparse
  have tj : t ≠ j := fun eq => off (eq.symm ▸ mem_insert_self _ _)
  have ht := B.later_paid R.paid nt tj
  have tu : t ≠ f u := by rwa [eu]
  obtain ⟨p,up,ep⟩ := full t tu
  obtain ⟨q,eq,pq⟩ := B.another ht.1 ep
  have uq : q ∉ G.N u := fun a => off (mem_insert_of_mem
    (mem_union_right _ (show t ∈ targets G f u from
      mem_filter.mpr ⟨mem_univ _,p,up,q,a,pq,ep,eq⟩)))
  have vp : p ∉ G.N v := by
    intro h
    obtain ⟨_,a,ea,A⟩ := B.tr.node t ht.1
    have tw : Twice G f p j := ⟨u,G.symm _ _ up,v,G.symm _ _ h,uv,eu,ev⟩
    have bd := extra_edge A B.good ht.2 p (ep.trans ea.symm) tw
    rw [ea,swap] at bd
    exact off (mem_insert_of_mem (mem_union_left _
      (show t ∈ dense G f j from mem_filter.mpr ⟨mem_univ _,bd⟩)))
  have pair := pair_cases sm ep eq pq.symm
  exact ⟨p,ep,partner R B.good ev L miss eu uv nt tj ep eq pq pair vp uq sparse,
    prior R.toRequest B.good ev L miss eu uv nt tj ep eq pq pair vp uq⟩
end Book
end EarlyColors.Graph.Growth

