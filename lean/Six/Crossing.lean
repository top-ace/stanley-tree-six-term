module
public import Six.Selected

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts
variable {G H : Model}

def mix {V W : Type} (s : Set V) (t : Set W) : Set (V ⊕ W) :=
  {z | Sum.elim (· ∈ s) (· ∈ t) z}

@[simp] theorem mem_mixL {V W : Type} {s : Set V} {t : Set W} {x : V} :
    Sum.inl x ∈ mix s t ↔ x ∈ s := Iff.rfl

@[simp] theorem mem_mixR {V W : Type} {s : Set V} {t : Set W} {y : W} :
    Sum.inr y ∈ mix s t ↔ y ∈ t := Iff.rfl

theorem mix_eq {V W : Type} {s s' : Set V} {t t' : Set W} :
    mix s t = mix s' t' ↔ s = s' ∧ t = t' := by
  constructor
  · intro e
    exact ⟨Set.ext fun x => Set.ext_iff.mp e (.inl x),Set.ext fun y => Set.ext_iff.mp e (.inr y)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem decomp {V W : Type} (s : Set (V ⊕ W)) :
    ∃ a b, s = mix a b := by
  refine ⟨Sum.inl ⁻¹' s, Sum.inr ⁻¹' s, ?_⟩
  ext (x|y) <;> rfl

abbrev part (G H : Model) (s : Set G.V) (t : Set H.V) :=
  (whole (graft G H)).induce (mix s t)

def isoL (G H : Model) (s : Set G.V) : (whole G).induce s ≃g part G H s ∅ where
  toFun x := ⟨.inl x.val,x.property⟩
  invFun
    | ⟨.inl x,h⟩ => ⟨x,h⟩
    | ⟨.inr _,h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨(x|x),h⟩; rfl; exact False.elim h
  map_rel_iff' := by intro a b; exact left_adj a.val b.val

def isoR (G H : Model) (t : Set H.V) : (whole H).induce t ≃g part G H ∅ t where
  toFun y := ⟨.inr y.val,y.property⟩
  invFun
    | ⟨.inl _,h⟩ => False.elim h
    | ⟨.inr y,h⟩ => ⟨y,h⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨(x|x),h⟩; exact False.elim h; rfl
  map_rel_iff' := by intro a b; exact right_adj a.val b.val

def reverse (G H : Model) (s : Set G.V) (t : Set H.V) :
    part G H s t ≃g part H G t s where
  toFun
    | ⟨.inl x,h⟩ => ⟨.inr x,h⟩
    | ⟨.inr y,h⟩ => ⟨.inl y,h⟩
  invFun
    | ⟨.inl y,h⟩ => ⟨.inr y,h⟩
    | ⟨.inr x,h⟩ => ⟨.inl x,h⟩
  left_inv := by rintro ⟨(x|x),h⟩ <;> rfl
  right_inv := by rintro ⟨(x|x),h⟩ <;> rfl
  map_rel_iff' := by
    rintro ⟨(x|x),h⟩ ⟨(y|y),g⟩
    · exact (flipGraft G H).map_adj_iff (v := .inl x) (w := .inl y)
    · exact (flipGraft G H).map_adj_iff (v := .inl x) (w := .inr y)
    · exact (flipGraft G H).map_adj_iff (v := .inr x) (w := .inl y)
    · exact (flipGraft G H).map_adj_iff (v := .inr x) (w := .inr y)

variable {s : Set G.V} {t : Set H.V}

theorem crosses (h : (part G H s t).IsTree) (hs : s.Nonempty) (ht : t.Nonempty) :
    G.root ∈ s ∧ H.root ∈ t := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  let a : mix s t := ⟨.inl x,hx⟩
  let b : mix s t := ⟨.inr y,hy⟩
  have e := h.connected.preconnected a b
  rw [reachable_iff_reflTransGen] at e
  suffices ∀ z : mix s t, Relation.ReflTransGen (part G H s t).Adj a z →
      (∃ x, z.val = Sum.inl x) ∨ G.root ∈ s ∧ H.root ∈ t by
    rcases this b e with ⟨_,he⟩|h
    · cases he
    exact h
  intro z hz
  induction hz with
  | refl => exact Or.inl ⟨_,rfl⟩
  | @tail w z _ hw ih =>
    rcases ih with ⟨i,hi⟩|hh
    · rcases w with ⟨w,hs⟩
      change w = _ at hi
      subst w
      rcases z with ⟨(j|j),hj⟩
      · exact Or.inl ⟨_,rfl⟩
      obtain ⟨rfl,rfl⟩ := (bridge_adj (G := G) (H := H) i j).mp hw
      exact Or.inr ⟨hs,hj⟩
    exact Or.inr hh

def collapseL (hs : G.root ∈ s) (t : Set H.V) : mix s t → s
  | ⟨.inl x,h⟩ => ⟨x,h⟩
  | ⟨.inr _,_⟩ => ⟨G.root,hs⟩

theorem left_connected (h : (part G H s t).IsTree) (hs : G.root ∈ s) :
    ((whole G).induce s).Connected := by
  let f := collapseL hs t
  have e (a b : mix s t) (he : (part G H s t).Adj a b) :
      ((whole G).induce s).Reachable (f a) (f b) := by
    rcases a with ⟨(x|x),hx⟩ <;> rcases b with ⟨(y|y),hy⟩
    · exact Adj.reachable ((left_adj (G := G) (H := H) x y).mp he)
    · obtain ⟨rfl,_⟩ := (bridge_adj (G := G) (H := H) x y).mp he
      exact .rfl
    · obtain ⟨rfl,_⟩ := (bridge_adj (G := G) (H := H) y x).mp he.symm
      exact .rfl
    exact .rfl
  have reach (a b : mix s t) : ((whole G).induce s).Reachable (f a) (f b) := by
    have he := h.connected.preconnected a b
    rw [reachable_iff_reflTransGen] at he
    induction he with
    | refl => exact .rfl
    | tail _ h ih => exact ih.trans (e _ _ h)
  have : Nonempty s := ⟨⟨_,hs⟩⟩
  exact ⟨fun x y => reach ⟨.inl x.val,x.property⟩ ⟨.inl y.val,y.property⟩⟩

theorem split_mixed (hG : (whole G).IsTree) (hH : (whole H).IsTree)
    (h : (part G H s t).IsTree) (hs : s.Nonempty) (ht : t.Nonempty) :
    (((whole G).induce s).IsTree ∧ G.root ∈ s) ∧
    (((whole H).induce t).IsTree ∧ H.root ∈ t) := by
  obtain ⟨ha,hb⟩ := crosses h hs ht
  exact ⟨⟨⟨left_connected h ha,hG.isAcyclic.induce _⟩,ha⟩,
    ⟨⟨left_connected ((reverse G H s t).isTree_iff.mp h) hb,hH.isAcyclic.induce _⟩,hb⟩⟩

end Subtree
end Six
