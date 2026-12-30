module
public import Six.SubsetSum

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts
abbrev A := Root ℚ
abbrev V := Forest ℚ
abbrev addRoot := M ℚ
abbrev fgt := π ℚ
abbrev op := h ℚ
abbrev edge := s ℚ
abbrev point := rt ℚ

theorem T_graft (x y : RTree) :
    T (point (x * parent y)) =
    T (point x) + T (point x) * addRoot (T (point y)) := by
  rw [map_mul,← M_rt,map_mul,T_M,eps_rt,one_smul,mul_add,mul_one,add_comm]

theorem realize_T {G : Model} {x : RTree} (h : Realizes G x) :
    hitSum (whole G) G.root = T (point x) := by
  induction h with
  | single => rw [hit_leaf,show node 0 = 1 from rfl,map_one,map_one]
  | @attach G H t y hg hh h1 h2 => rw [hit_combine hg.tree hh.tree,h1,h2,node_cons,T_graft]

theorem T_graph {W : Type} [Fintype W] {F : SimpleGraph W} {v : W} {x : RTree}
    (hr : Represents F v x) : T (point x) = hitSum F v := by
  obtain ⟨G,hg,e,he⟩ := hr
  rw [← realize_T hg,hit_iso e he]

theorem S_graft (x y : RTree) :
    S (fgt (point (x * parent y))) = S (fgt (point x)) + S (fgt (point y)) +
      fgt (T (point x) * addRoot (T (point y))) := by
  obtain ⟨G,hg⟩ := exists_model x
  obtain ⟨H,hh⟩ := exists_model y
  have ra : Represents (whole G) G.root x := ⟨_,hg,Iso.refl,rfl⟩
  have rb : Represents (whole H) H.root y := ⟨_,hh,Iso.refl,rfl⟩
  have rc : Represents (whole (graft G H)) (graft G H).root (x * parent y) := by
    rw [← graftR_eq_mul]; exact ⟨_,hg.graftR hh,Iso.refl,rfl⟩
  rw [S_rep ra,S_rep rb,S_rep rc,all_combine hg.tree hh.tree,realize_T hg,realize_T hh]

theorem S_pair (a b : A) :
    S (fgt (a * addRoot b)) = eps b • S (fgt a) + eps a • S (fgt b) + fgt (T a * addRoot (T b)) := by
  induction a using root_ind with
  | add _ _ h g => simp only [add_mul,map_add,h,g,smul_add,add_smul]; abel
  | smul _ _ h => simp only [smul_mul_assoc,map_smul,h,smul_add,smul_smul,
      smul_eq_mul]; ring_nf
  | basis a =>
    induction b using root_ind with
    | add _ _ h g => simp only [mul_add,map_add,h,g,smul_add,add_smul]; abel
    | smul _ _ h => simp only [mul_smul_comm,map_smul,h,smul_add,smul_smul,
        smul_eq_mul]; ring_nf
    | basis b =>
      rw [M_rt,← map_mul,S_graft,eps_rt,eps_rt,one_smul,one_smul]

theorem S_one : S (fgt 1) = fgt 1 := by
  have hr : Represents (whole leaf) leaf.root 1 := ⟨_,.single,Iso.refl,rfl⟩
  rw [← map_one point,S_rep hr,all_leaf,map_one point]

/-- Contribution from connected sets disjoint from the distinguished root. -/
def away : A →ₗ[ℚ] V := S.comp fgt - fgt.comp T.toLinearMap

theorem away_def (a : A) : away a = S (fgt a) - fgt (T a) := rfl

@[simp] theorem away_one : away 1 = 0 := by rw [away_def,S_one,map_one T,sub_self]

theorem away_step (a b : RTree) :
    away (point (a * parent b)) = away (point a) + S (fgt (point b)) := by
  rw [away_def,S_graft,T_graft,map_add,away_def]; abel

theorem away_tree (a b : RTree) : away (point (a*b)) = away (point a) + away (point b) := by
  induction b using branches_induction with
  | one => rw [mul_one,map_one,away_one,add_zero]
  | step b c h _ => rw [← mul_assoc,away_step,h,away_step,add_assoc]

theorem away_mul (a b : A) : away (a*b) = eps b • away a + eps a • away b := by
  induction a using root_ind with
  | add _ _ h g => simp only [add_mul,map_add,h,g,smul_add,add_smul]; abel
  | smul _ _ h => simp only [smul_mul_assoc,map_smul,h,smul_add,smul_smul,
      smul_eq_mul]; rw [mul_comm _ (eps b)]
  | basis a =>
    induction b using root_ind with
    | add _ _ h g => simp only [mul_add,map_add,h,g,smul_add,add_smul]; abel
    | smul r _ h =>
      simp only [mul_smul_comm,map_smul,h,smul_add,smul_smul,smul_eq_mul]
      rw [mul_comm r (eps (rt ℚ a))]
    | basis b => rw [← map_mul,away_tree,eps_rt,eps_rt,one_smul,one_smul]

theorem S_merge (a b : A) :
    S (fgt (a*b)) = fgt (T a * T b) + eps b • away a + eps a • away b := by
  rw [add_assoc,← away_mul,away_def,map_mul T,add_sub_cancel]

def E : A →ₗ[ℚ] A := T.toLinearMap - eps.toLinearMap.smulRight 1
theorem E_def (a : A) : E a = T a - eps a • (1 : A) := rfl
@[simp] theorem E_one : E 1 = 0 := by simp [E_def]

theorem T_s : T edge = edge + 1 := by
  rw [show edge = addRoot 1 from rfl,T_M,map_one T,map_one eps,one_smul]

theorem E_h (a : A) : E (op a) = op (E a) - E a := by
  rw [E_def,eps_h,zero_smul,sub_zero,h_def,map_sub,T_M,map_mul,T_s,E_def,
    map_sub,map_smul,h_one,smul_zero,sub_zero,h_def,add_mul,one_mul]
  abel

end Subtree
end Six
