module
public import Six.Review.Keys

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open StanleyM3 StanleyM3.RTree StanleyM3.Cuts

/-! Direct graph interpretation of the multiplication on root names.
The two input graphs intersect precisely at their old roots and their
union is the entire output, with no other edge between the two sides. -/
structure Coalescence (G H K : Model) where
  l : G.V → K.V
  r : H.V → K.V
  il : Function.Injective l
  ir : Function.Injective r
  lr : l G.root = K.root
  rr : r H.root = K.root
  overlap : ∀ x y, l x = r y → x = G.root ∧ y = H.root
  cover : ∀ z, (∃ x, l x = z) ∨ (∃ y, r y = z)
  leftGraph : ∀ x y, (whole K).Adj (l x) (l y) ↔ (whole G).Adj x y
  rightGraph : ∀ x y, (whole K).Adj (r x) (r y) ↔ (whole H).Adj x y
  noCross : ∀ x y, x ≠ G.root → y ≠ H.root → ¬ (whole K).Adj (l x) (r y)

def withLeaf (G : Model) : Coalescence G leaf G where
  l := id
  r _ := G.root
  il := Function.injective_id
  ir := Function.injective_of_subsingleton _
  lr := rfl
  rr := rfl
  overlap x y e := ⟨e,Subsingleton.elim _ _⟩
  cover z := .inl ⟨z,rfl⟩
  leftGraph _ _ := Iff.rfl
  rightGraph _ _ := by simp [leaf]
  noCross _ y _ h := (h (Subsingleton.elim y _)).elim

def withBranch {G H K : Model} (c : Coalescence G H K) (B : Model) :
    Coalescence G (graft H B) (graft K B) where
  l x := .inl (c.l x)
  r := Sum.map c.r id
  il := Sum.inl_injective.comp c.il
  ir := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (c.ir (Sum.inl.inj he))
    · cases he
    · cases he
    exact congrArg Sum.inr (Sum.inr.inj he)
  lr := congrArg Sum.inl c.lr
  rr := congrArg Sum.inl c.rr
  overlap := by
    rintro x (y|y) e
    · obtain ⟨p,q⟩ := c.overlap _ _ (Sum.inl.inj e)
      exact ⟨p,congrArg Sum.inl q⟩
    cases e
  cover := by
    rintro (z|z)
    · rcases c.cover z with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact .inl ⟨x,rfl⟩
      exact .inr ⟨.inl y,rfl⟩
    exact .inr ⟨.inr z,rfl⟩
  leftGraph x y := (left_adj (c.l x) (c.l y)).trans (c.leftGraph x y)
  rightGraph := by
    have e (x : H.V) (y : B.V) :
        (whole (graft K B)).Adj (left K B (c.r x)) (right K B y) ↔
          (whole (graft H B)).Adj (left H B x) (right H B y) := by
      rw [bridge_adj,bridge_adj,← c.rr,c.ir.eq_iff]
    rintro (x|x) (y|y)
    · exact (left_adj (G := K) (H := B) (c.r x) (c.r y)).trans
        ((c.rightGraph x y).trans (left_adj x y).symm)
    · exact e x y
    · exact (adj_comm _ _ _).trans ((e y x).trans (adj_comm _ _ _))
    exact (right_adj (G := K) (H := B) x y).trans (right_adj x y).symm
  noCross := by
    rintro x (y|y) hx hy he
    · exact c.noCross x y hx (fun h => hy (congrArg Sum.inl h))
        ((left_adj (G := K) (H := B) _ _).mp he)
    have e := ((bridge_adj (G := K) (H := B) _ _).mp he).1
    exact hx (c.il (e.trans c.lr.symm))

theorem realize_fuse {G H : Model} {x y : RTree} (hg : Realizes G x) (hh : Realizes H y) :
    ∃ K, Realizes K (x*y) ∧ Nonempty (Coalescence G H K) := by
  induction hh with
  | single => rw [show node 0 = 1 from rfl,mul_one];exact ⟨G,hg,⟨withLeaf _⟩⟩
  | @attach H B t b _ hb ih _ =>
    obtain ⟨K,hk,⟨c⟩⟩ := ih
    rw [node_cons,← mul_assoc,← graftR_eq_mul]
    exact ⟨_,hk.graftR hb,⟨withBranch c B⟩⟩

def glued (g h : Raw) (i : Fin g.1) (j : Fin h.1) (a : Key) : Prop :=
  ∃ (f : Raw) (l : Fin g.1 → Fin f.1) (r : Fin h.1 → Fin f.1),
    Function.Injective l ∧ Function.Injective r ∧ l i = r j ∧
    (∀ x y, l x = r y → x = i ∧ y = j) ∧
    (∀ z, (∃ x, l x = z) ∨ (∃ y, r y = z)) ∧
    (∀ x y, f.2.val.Adj (l x) (l y) ↔ g.2.val.Adj x y) ∧
    (∀ x y, f.2.val.Adj (r x) (r y) ↔ h.2.val.Adj x y) ∧
    (∀ x y, x ≠ i → y ≠ j → ¬ f.2.val.Adj (l x) (r y)) ∧ key f (l i) = a

theorem public_glue (g h : Raw) (i : Fin g.1) (j : Fin h.1) :
    glued g h i j (fuse (key g i) (key h j)) := by
  obtain ⟨x,G,hg,a,ha⟩ := from_graph g.2.val i g.2.property
  obtain ⟨y,H,hh,b,hb⟩ := from_graph h.2.val j h.2.property
  obtain ⟨K,hk,⟨c⟩⟩ := realize_fuse hg hh
  let e := Iso.map (Fintype.equivFin K.V) (whole K)
  let f : Raw := ⟨_,_,e.isTree_iff.mp hk.tree⟩
  have hx : key g i = code x := code_eq (g := g) ⟨G,hg,a,ha⟩
  have hy : key h j = code y := code_eq (g := h) ⟨H,hh,b,hb⟩
  have hi : a.symm i = G.root := by rw [← ha,a.symm_apply_apply]
  have hj : b.symm j = H.root := by rw [← hb,b.symm_apply_apply]
  rw [hx,hy,fuse_code]
  refine ⟨f,fun u => e (c.l (a.symm u)),fun u => e (c.r (b.symm u)),
    e.injective.comp (c.il.comp a.symm.injective),e.injective.comp (c.ir.comp b.symm.injective),
    by simp only [hi,hj,c.lr,c.rr],?_,?_,?_,?_,?_,?_⟩
  · intro u v h
    obtain ⟨hu,hv⟩ := c.overlap _ _ (e.injective h)
    exact ⟨a.symm.injective (hu.trans hi.symm),b.symm.injective (hv.trans hj.symm)⟩
  · intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    rcases c.cover w with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨a u,by simp only [a.symm_apply_apply]⟩
    exact .inr ⟨b v,by simp only [b.symm_apply_apply]⟩
  · intro u v
    exact e.map_adj_iff.trans ((c.leftGraph _ _).trans a.symm.map_adj_iff)
  · intro u v
    exact e.map_adj_iff.trans ((c.rightGraph _ _).trans b.symm.map_adj_iff)
  · intro u v hu hv he
    exact c.noCross _ _ (fun h => hu (a.symm.injective (h.trans hi.symm)))
      (fun h => hv (b.symm.injective (h.trans hj.symm))) (e.map_adj_iff.mp he)
  simp only [hi,c.lr]
  exact code_eq (g := f) ⟨K,hk,e,rfl⟩

end Six.Review
