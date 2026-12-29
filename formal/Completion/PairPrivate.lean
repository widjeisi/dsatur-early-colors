module
public import Completion.ExchangePair

@[expose] public section
namespace EarlyColors.Graph.Growth
open Finset
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {k : ℕ}
  {f g : V → Fin k} {s : Finset V} {v u w r p q : V} {i j t : Fin k}
  [Fintype V] {e : ℕ} {S : Fin k → Finset V}

def Wanted (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (e : ℕ) (i t j : Fin k) : Prop :=
  Request G f s S i j ∧ t ≠ j ∧ 4*e+5 < (rest f S j).card ∧ edges G f t j = 2

def Selects (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (e : ℕ) (i t : Fin k) (W : Finset V) :=
  ∀ j, Wanted G f s S e i t j → ∃ w ∈ W, Supports G f S i j w

def Exclusive (G : Graph V) (f : V → Fin k) (s : Finset V)
    (S : Fin k → Finset V) (e : ℕ) (i t : Fin k) (w : V) (j : Fin k) :=
  Wanted G f s S e i t j ∧ ∀ x, Supports G f S i j x → x = w

namespace Book
variable (B : Book G f s S e)
include B

theorem no_doubled (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2)
    (a : Wanted G f s S e i t j) (fw : f w = t) (out : w ∉ S j) :
    ¬ Twice G f w j := by
  intro twice
  obtain ⟨req,tj,tail,b⟩ := a
  have no (x) (fx : f x = t) (ne : x ≠ w) : ¬ Touch G f x j := by
    intro hit
    have h := count_two (G:=G) w x (j:=j) fw fx ne.symm
    have := two_cnt twice
    have := one_cnt hit
    omega
  have used : t ∈ (S j).image f := by
    by_contra na
    obtain ⟨q,fq,neq⟩ := B.another ht fw
    exact no q fq neq.symm (B.later_touch req.paid na tj sm fq)
  obtain ⟨v,fv,L,_⟩ := req.node
  have unseen : t ∉ G.seen f (S j) v := by
    intro seen
    obtain ⟨x,hx,fx⟩ := mem_image.mp seen
    exact no x fx (fun ex => out (ex ▸ (mem_inter.mp hx).2)) ⟨v,G.symm _ _ (mem_inter.mp hx).1,fv⟩
  exact tail.not_ge (B.suffix req.paid fv L used unseen sm req.small)

theorem absent_edge {Q D : Finset V} (A : Greedy G f s S)
    (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2) (hi : i ∈ (S t).image f)
    (C : ClosedPair G f t i Q D) (form : Q = cls f t ∨ ∀ u ∈ Q, ∀ v ∈ Q, u = v)
    (pop : D.Nonempty) : ∃ w ∈ D, ¬ ∃ j, Exclusive G f s S e i t w j := by
  classical
  by_contra! bad
  choose J priv using bad
  obtain ⟨w,m,h⟩ := exists_min_image D
    (fun x => if u : x ∈ D then (S (J x u)).card else 0) pop
  have a := priv w m
  have clear (x) (hx : x ∈ D) : x ∉ S (J w m) := by
    have b := priv x hx
    have le : (S (J w m)).card ≤ (S (J x hx)).card := by simpa [m,hx] using h x hx
    have sub := B.earlier a.1.1.paid b.1.1.paid le
    obtain ⟨z,hz⟩ := b.1.1.some B.good
    exact fun old => hz.2.1 ((b.2 z hz).symm ▸ sub old)
  have oq := C.outside A B.good ht hi a.1.1.paid B.tr form clear
  rcases C.transport a.1.1 B.good a.1.2.1 clear oq with ⟨x,p,miss⟩|⟨x,p,tw⟩
  · exact miss ((a.2 x p).symm ▸ m)
  exact B.no_doubled ht sm a.1 (C.left _ p) (oq _ p) tw

theorem unused_edge {Q D : Finset V} (A : Greedy G f s S)
    (ht : t ∉ s.image f) (sm : (cls f t).card ≤ 2) (hi : i ∈ (S t).image f)
    (C : ClosedPair G f t i Q D) (form : Q = cls f t ∨ ∀ u ∈ Q, ∀ v ∈ Q, u = v)
    (pop : D.Nonempty) (all : ∀ j, Wanted G f s S e i t j → ∀ x, Supports G f S i j x → x ∈ D) :
    ∃ w ∈ D, ¬ ∃ j, Wanted G f s S e i t j ∧ Supports G f S i j w := by
  classical
  by_contra! bad
  choose J priv using bad
  obtain ⟨w,m,h⟩ := exists_min_image D
    (fun x => if u : x ∈ D then (S (J x u)).card else 0) pop
  have a := priv w m
  have clear (x) (hx : x ∈ D) : x ∉ S (J w m) := by
    have b := priv x hx
    have le : (S (J w m)).card ≤ (S (J x hx)).card := by simpa [m,hx] using h x hx
    have sub := B.earlier a.1.1.paid b.1.1.paid le
    exact fun old => b.2.2.1 (sub old)
  have oq := C.outside A B.good ht hi a.1.1.paid B.tr form clear
  rcases C.transport a.1.1 B.good a.1.2.1 clear oq with ⟨x,p,miss⟩|⟨x,p,tw⟩
  · exact miss (all _ a.1 _ p)
  exact B.no_doubled ht sm a.1 (C.left _ p) (oq _ p) tw

omit B in
theorem reduced {W : Finset V}
    (all : ∀ j, Wanted G f s S e i t j → ∀ x, Supports G f S i j x → x ∈ W)
    (non : ¬ ∃ j, Exclusive G f s S e i t w j) :
    Selects G f s S e i t (W.erase w) := by
  intro j a
  by_contra no
  apply non
  refine ⟨j,a,?_⟩
  intro x h
  by_contra ne
  exact no ⟨x,mem_erase.mpr ⟨ne,all j a x h⟩,h⟩
end Book
end EarlyColors.Graph.Growth
