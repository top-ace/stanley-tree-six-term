module
public import Six.Selected

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts

def width (a : RTree) := a.children.card
def branchTips : RTree → ℕ := fold (fun t => if t.card = 0 then 1 else t.sum)
def tips (a : RTree) := (a.children.map branchTips).sum

@[simp] theorem width_one : width 1 = 0 := by simp [width]
@[simp] theorem width_parent (a : RTree) : width (parent a) = 1 := by simp [width]
@[simp] theorem width_mul (a b : RTree) : width (a*b) = width a + width b := by simp [width]
@[simp] theorem width_zero (a : RTree) : width a = 0 ↔ a = 1 := by
  rw [width,Multiset.card_eq_zero,← children_one,children_inj.eq_iff]

@[simp] theorem tips_one : tips 1 = 0 := by simp [tips]
@[simp] theorem tips_mul (a b : RTree) : tips (a*b) = tips a + tips b := by simp [tips]

theorem tips_parent (a : RTree) :
    tips (parent a) = if a=1 then 1 else tips a := by
  rw [tips,children_parent,Multiset.map_singleton,Multiset.sum_singleton]
  have h : branchTips (node a.children) =
      if a.children.card = 0 then 1 else tips a := by
    simp only [branchTips,fold_node,Multiset.card_map,tips]
  rw [node_children,show a.children.card = width a from rfl] at h
  simpa using h

variable {X Y : Type} [Fintype X] [Fintype Y]

def leafCount (F : SimpleGraph X) : ℕ := ∑ x : X, if F.degree x = 1 then 1 else 0
def leaves (a : Tree) := leafCount (rep a)

theorem leaves_iso {F : SimpleGraph X} {G : SimpleGraph Y} (e : F ≃g G) :
    leafCount F = leafCount G := by
  rw [leafCount,leafCount,← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  rw [show e.toEquiv x = e x from rfl,e.degree_eq]

theorem leaves_graph {F : SimpleGraph X} (h : F.IsTree) :
    leaves (ofGraph h) = leafCount F := by
  obtain ⟨e⟩ := rep_iso h
  exact leaves_iso e

theorem degree_formula (F : SimpleGraph X) (u : X) :
    F.degree u = ∑ x, if F.Adj u x then 1 else 0 := by
  rw [← card_neighborSet_eq_degree,Finset.sum_boole,Nat.cast_id]
  exact Fintype.card_subtype (fun x => F.Adj u x)

theorem deg_left (G H : Model) (x : G.V) :
    (whole (graft G H)).degree (left G H x) =
      (whole G).degree x + if x=G.root then 1 else 0 := by
  rw [degree_formula,Fintype.sum_sum_type,degree_formula]
  change (∑ y, if (whole _).Adj (left G H x) (left G H y) then 1 else 0) +
    (∑ y, if (whole _).Adj (left G H x) (right G H y) then 1 else 0) = _
  simp only [left_adj,bridge_adj]
  by_cases h : x = G.root <;> simp [h]

theorem deg_right (G H : Model) (y : H.V) :
    (whole (graft G H)).degree (right G H y) =
      (whole H).degree y + if y=H.root then 1 else 0 := by
  rw [← (flipGraft G H).degree_eq]
  exact deg_left H G y

theorem new_count (f : X → ℕ) (r : X) :
    (∑ x, if f x + (if x=r then 1 else 0) = 1 then 1 else 0) +
      (if f r = 1 then 1 else 0) =
    (∑ x, if f x = 1 then 1 else 0) + (if f r = 0 then 1 else 0) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add _ (fun x => if f x = 1 then 1 else 0) (Finset.mem_univ r)]
  have he : (∑ x ∈ Finset.univ.erase r, if f x + (if x=r then 1 else 0) = 1 then 1 else 0) =
      ∑ x ∈ Finset.univ.erase r, if f x = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [he]; simp; omega

theorem leaf_join (G H : Model) :
    leafCount (whole (graft G H)) +
      (if (whole G).degree G.root = 1 then 1 else 0) +
      (if (whole H).degree H.root = 1 then 1 else 0) =
    leafCount (whole G) + (if (whole G).degree G.root = 0 then 1 else 0) +
      (leafCount (whole H) + (if (whole H).degree H.root = 0 then 1 else 0)) := by
  rw [leafCount,Fintype.sum_sum_type]
  have el := new_count (fun x => (whole G).degree x) G.root
  have er := new_count (fun x => (whole H).degree x) H.root
  have l (x : G.V) : (whole (graft G H)).degree (.inl x) = _ := deg_left G H x
  have r (x : H.V) : (whole (graft G H)).degree (.inr x) = _ := deg_right G H x
  simp only [l,r,leafCount]
  omega

theorem realized_leaves {G : Model} {a : RTree} (h : Realizes G a) :
    (whole G).degree G.root = width a ∧
    leafCount (whole G) = tips a + if width a = 1 then 1 else 0 := by
  induction h with
  | single =>
    have e : (whole leaf).degree leaf.root = 0 := by
      rw [degree_formula]
      simp [leaf]
    rw [show node 0 = 1 from rfl,width_one,tips_one,e]
    simp [leafCount,leaf]
  | @attach G H t y _ _ ih hg =>
    rw [node_cons,width_mul,width_parent,tips_mul,tips_parent]
    have he : (whole (graft G H)).degree (graft G H).root = width (node t) + 1 := by
      rw [show (graft G H).root = left G H G.root from rfl,deg_left,ih.1,ite_eq_left rfl]
    refine ⟨he,?_⟩
    have q := leaf_join G H
    rw [ih.1,hg.1,ih.2,hg.2] at q
    have z : width y = 0 → tips y = 0 := by rw [width_zero]; rintro rfl;exact tips_one
    simp only [← width_zero y]
    split_ifs at * <;> omega

theorem leaf_formula (x : RTree) :
    leaves (forgetT x) = tips x + if width x = 1 then 1 else 0 := by
  obtain ⟨G,h⟩ := exists_model x
  have hr : Represents (whole G) G.root x := ⟨_,h,Iso.refl,rfl⟩
  rw [← ofGraph_eq h.tree hr,leaves_graph]
  exact (realized_leaves h).2

end Subtree
end Six
