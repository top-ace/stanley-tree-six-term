module
public import Six.Combine

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts

variable {G H : Model}

theorem all_combine (hG : (whole G).IsTree) (hH : (whole H).IsTree) :
    allSum (whole (graft G H)) = allSum (whole G) + allSum (whole H) +
      π ℚ (hitSum (whole G) G.root * M ℚ (hitSum (whole H) H.root)) := by
  let e := Equiv.ofBijective (splitS G H) ⟨splitS_inj _ _,splitS_surj hG hH⟩
  rw [allSum,← e.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have he (x) : e x = splitS G H x := rfl
  simp only [he,splitS,allSum,hitSum,map_sum,Finset.sum_mul,M_rt,add_assoc]
  simp only [Finset.mul_sum,map_sum,← map_mul,π_rt]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun a _ => congrArg (basisT ℚ) (leftS_type H a)
  · exact Finset.sum_congr rfl fun b _ => congrArg (basisT ℚ) (rightS_type G b)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (basisT ℚ) (crossS_type a b)

theorem hit_combine (hG : (whole G).IsTree) (hH : (whole H).IsTree) :
    hitSum (whole (graft G H)) (graft G H).root = hitSum (whole G) G.root +
      hitSum (whole G) G.root * M ℚ (hitSum (whole H) H.root) := by
  let e := Equiv.ofBijective (splitH G H) ⟨splitH_inj _ _,splitH_surj hG hH⟩
  rw [hitSum,← e.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have he (x) : e x = splitH G H x := rfl
  simp only [he,splitH,hitSum,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,M_rt,← map_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun a _ => congrArg (rt ℚ) (leftH_type H a)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (rt ℚ) (crossH_type a b)

def fullSel {V : Type} {F : SimpleGraph V} (h : F.IsTree) : Sel F :=
  ⟨Set.univ,(F.induceUnivIso).isTree_iff.mpr h⟩
def fullHit {V : Type} {F : SimpleGraph V} (h : F.IsTree) (v : V) : Hit F v :=
  ⟨Set.univ,(F.induceUnivIso).isTree_iff.mpr h,Set.mem_univ _⟩

theorem fullSel_type {V : Type} [Fintype V] {F : SimpleGraph V} (h : F.IsTree) :
    subType (fullSel h) = ofGraph h :=
  (ofGraph_eq_iff _ _).mpr ⟨F.induceUnivIso⟩

theorem fullHit_type {V : Type} [Fintype V] {F : SimpleGraph V} {x : RTree} {v : V}
    (h : Represents F v x) : hitType (fullHit h.agrees.1 v) = x :=
  ((hit_rep (fullHit h.agrees.1 v)).transport F.induceUnivIso).unique h

theorem all_leaf : allSum (whole leaf) = π ℚ 1 := by
  have hr : Represents (whole leaf) leaf.root 1 :=
    ⟨_,.single,Iso.refl,rfl⟩
  rw [allSum,Fintype.sum_eq_single (fullSel hr.agrees.1),fullSel_type,ofGraph_eq _ hr,
    ← map_one (rt ℚ),π_rt]
  intro s h
  exfalso; apply h;apply Subtype.ext;apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y,hy⟩ := sel_nonempty s
  rwa [Subsingleton.elim x y]

theorem hit_leaf : hitSum (whole leaf) leaf.root = 1 := by
  have hr : Represents (whole leaf) leaf.root 1 :=
    ⟨_,.single,Iso.refl,rfl⟩
  rw [hitSum,Fintype.sum_eq_single (fullHit hr.agrees.1 leaf.root),fullHit_type hr,map_one]
  intro s h
  exfalso;apply h;apply Subtype.ext;apply Set.eq_univ_of_forall
  intro x
  rw [Subsingleton.elim x leaf.root]
  exact s.property.2

/-- The augmentation is one on every actual rooted type. -/
def eps : Root ℚ →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ RTree (1 : RTree →* ℚ)

@[simp] theorem eps_rt (a : RTree) : eps (rt ℚ a) = 1 := MonoidAlgebra.lift_of _ _
@[simp] theorem eps_M (a : Root ℚ) : eps (M ℚ a) = eps a := by
  induction a using root_ind with
  | basis => simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]

@[simp] theorem eps_s : eps (s ℚ) = 1 := by simp [s]
@[simp] theorem eps_h (a : Root ℚ) : eps (h ℚ a) = 0 := by
  rw [h_def,map_sub,map_mul,eps_M,eps_s,one_mul,sub_self]

def bud (a : Root ℚ) := M ℚ a + 1
def T : Root ℚ →ₐ[ℚ] Root ℚ :=
  MonoidAlgebra.lift ℚ _ RTree ⟨⟨value bud,value_one bud⟩,value_mul bud⟩

theorem T_rt (a : RTree) : T (rt ℚ a) = value bud a := MonoidAlgebra.lift_of _ _

theorem T_M (a : Root ℚ) : T (M ℚ a) = M ℚ (T a) + eps a • (1 : Root ℚ) := by
  induction a using root_ind with
  | basis a => rw [M_rt,T_rt,T_rt,value_parent,eps_rt,one_smul]; rfl
  | add _ _ h g => simp only [map_add,h,g,add_smul]; abel
  | smul _ _ h => simp only [map_smul,h,smul_add,smul_smul,smul_eq_mul]

end Subtree
end Six
