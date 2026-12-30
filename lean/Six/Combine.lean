module
public import Six.Crossing

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts

abbrev chosen (G : Model) := Hit (whole G) G.root
abbrev pieces (G : Model) := Sel (whole G)
variable {G H : Model}

def combineEquiv {V W : Type} (s : Set V) (t : Set W) : (s ⊕ t) ≃ mix s t where
  toFun
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr y => ⟨.inr y.val,y.property⟩
  invFun
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨(x|x),h⟩ <;> rfl

theorem both_rep (a : chosen G) (b : chosen H) :
    Represents (part G H a.val b.val) ⟨.inl G.root,a.property.2⟩
      (hitType a * parent (hitType b)) := by
  obtain ⟨A,hA,e,he⟩ := hit_rep a
  obtain ⟨B,hB,f,hf⟩ := hit_rep b
  let d := (Equiv.sumCongr e.toEquiv f.toEquiv).trans (combineEquiv a.val b.val)
  have hc (x : A.V) (y : B.V) :
      (part G H a.val b.val).Adj (d (.inl x)) (d (.inr y)) ↔
        (whole (graft A B)).Adj (.inl x) (.inr y) := by
    change (whole (graft G H)).Adj (left G H (e x).val) (right G H (f y).val) ↔
      (whole (graft A B)).Adj (left A B x) (right A B y)
    rw [bridge_adj,bridge_adj]
    have el : (e A.root).val = G.root := congrArg Subtype.val he
    have er : (f B.root).val = H.root := congrArg Subtype.val hf
    exact and_congr
      ⟨fun h => e.injective (Subtype.ext (h.trans el.symm)),fun h => (congrArg (fun z => (e z).val) h).trans el⟩
      ⟨fun h => f.injective (Subtype.ext (h.trans er.symm)),fun h => (congrArg (fun z => (f z).val) h).trans er⟩
  rw [← graftR_eq_mul]
  refine ⟨_,hA.graftR hB,⟨d,?_⟩,?_⟩
  · rintro (x|x) (y|y)
    · exact (left_adj (G := G) (H := H) (e x).val (e y).val).trans
        (e.map_adj_iff.trans (left_adj x y).symm)
    · exact hc x y
    · exact (adj_comm _ _ _).trans ((hc y x).trans (adj_comm _ _ _))
    exact (right_adj (G := G) (H := H) (f x).val (f y).val).trans
      (f.map_adj_iff.trans (right_adj x y).symm)
  exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val he))

def leftS (H : Model) (a : pieces G) : pieces (graft G H) :=
  ⟨mix a.val ∅,(isoL G H _).isTree_iff.mp a.property⟩
def rightS (G : Model) (b : pieces H) : pieces (graft G H) :=
  ⟨mix ∅ b.val,(isoR G H _).isTree_iff.mp b.property⟩
def crossS (a : chosen G) (b : chosen H) : pieces (graft G H) :=
  ⟨mix a.val b.val,(both_rep a b).agrees.1⟩
def leftH (H : Model) (a : chosen G) : chosen (graft G H) :=
  ⟨mix a.val ∅,(isoL G H _).isTree_iff.mp a.property.1,a.property.2⟩
def crossH (a : chosen G) (b : chosen H) : chosen (graft G H) :=
  ⟨mix a.val b.val,(both_rep a b).agrees.1,a.property.2⟩

@[simp] theorem leftS_type (H : Model) (a : pieces G) :
    subType (leftS H a) = subType a :=
  (ofGraph_eq_iff _ _).mpr ⟨(isoL G H _).symm⟩

@[simp] theorem rightS_type (G : Model) (b : pieces H) :
    subType (rightS G b) = subType b :=
  (ofGraph_eq_iff _ _).mpr ⟨(isoR G H _).symm⟩

@[simp] theorem crossS_type (a : chosen G) (b : chosen H) :
    subType (crossS a b) = forgetT (hitType a * parent (hitType b)) :=
  ofGraph_eq _ (both_rep a b)

@[simp] theorem leftH_type (H : Model) (a : chosen G) :
    hitType (leftH H a) = hitType a :=
  (hit_rep (leftH H a)).unique ((hit_rep a).transport (isoL G H _))

@[simp] theorem crossH_type (a : chosen G) (b : chosen H) :
    hitType (crossH a b) = hitType a * parent (hitType b) :=
  (hit_rep (crossH a b)).unique (both_rep a b)

theorem hit_ne_empty (a : chosen G) : a.val ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_,a.property.2⟩

def splitS (G H : Model) : pieces G ⊕ pieces H ⊕ (chosen G × chosen H) → pieces (graft G H)
  | .inl a => leftS H a
  | .inr (.inl b) => rightS G b
  | .inr (.inr (a,b)) => crossS a b

def splitH (G H : Model) : chosen G ⊕ (chosen G × chosen H) → chosen (graft G H)
  | .inl a => leftH H a
  | .inr (a,b) => crossH a b

theorem splitS_inj (G H : Model) : Function.Injective (splitS G H) := by
  rintro (a|b|⟨a,b⟩) (x|y|⟨x,y⟩) e <;>
    have h := mix_eq.mp (congrArg Subtype.val e)
  · rw [Subtype.ext h.1]
  · exact (Set.nonempty_iff_ne_empty.mp (sel_nonempty a) h.1).elim
  · exact (hit_ne_empty y h.2.symm).elim
  · exact (Set.nonempty_iff_ne_empty.mp (sel_nonempty b) h.2).elim
  · rw [Subtype.ext h.2]
  · exact (hit_ne_empty x h.1.symm).elim
  · exact (hit_ne_empty b h.2).elim
  · exact (hit_ne_empty a h.1).elim
  rw [Subtype.ext h.1,Subtype.ext h.2]

theorem splitH_inj (G H : Model) : Function.Injective (splitH G H) := by
  rintro (a|⟨a,b⟩) (x|⟨x,y⟩) e <;> have h := mix_eq.mp (congrArg Subtype.val e)
  · rw [Subtype.ext h.1]
  · exact (hit_ne_empty y h.2.symm).elim
  · exact (hit_ne_empty b h.2).elim
  rw [Subtype.ext h.1,Subtype.ext h.2]

variable (hG : (whole G).IsTree) (hH : (whole H).IsTree)
include hG hH

theorem splitS_surj : Function.Surjective (splitS G H) := by
  rintro ⟨s,hs⟩
  obtain ⟨a,b,rfl⟩ := decomp s
  rcases Set.eq_empty_or_nonempty a with rfl|ha
  · exact ⟨.inr (.inl ⟨b,(isoR G H b).isTree_iff.mpr hs⟩),rfl⟩
  rcases Set.eq_empty_or_nonempty b with rfl|hb
  · exact ⟨.inl ⟨a,(isoL G H a).isTree_iff.mpr hs⟩,rfl⟩
  obtain ⟨u,v⟩ := split_mixed hG hH hs ha hb
  exact ⟨.inr (.inr (⟨a,u⟩,⟨b,v⟩)),rfl⟩

theorem splitH_surj : Function.Surjective (splitH G H) := by
  rintro ⟨s,hs,hr⟩
  obtain ⟨a,b,rfl⟩ := decomp s
  rcases Set.eq_empty_or_nonempty b with rfl|hb
  · exact ⟨.inl ⟨a,(isoL G H a).isTree_iff.mpr hs,hr⟩,rfl⟩
  obtain ⟨u,v⟩ := split_mixed hG hH hs ⟨G.root,hr⟩ hb
  exact ⟨.inr (⟨a,u⟩,⟨b,v⟩),rfl⟩

end Subtree
end Six
