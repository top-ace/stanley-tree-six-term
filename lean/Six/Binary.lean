module
public import Six.Weights
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Differential evaluation over the binary field. The variable u i in the
code is u_(i+1) in the manuscript. -/
abbrev Z2 := ZMod 2

theorem add_same {V : Type} [AddCommGroup V] [Module Z2 V] (v : V) : v + v = 0 := by
  rw [← two_smul Z2,show (2 : Z2) = 0 by decide,zero_smul]

namespace Bin
open MvPolynomial
abbrev A := Mark Z2
abbrev u : ℕ → A := mark Z2

def D : A →ₗ[Z2] A := (mkDerivation Z2 (fun i => u (i+1))).toLinearMap

@[simp] theorem D_u (i : ℕ) : D (u i) = u (i+1) := mkDerivation_X _ _ _
@[simp] theorem D_one : D 1 = 0 := Derivation.map_one_eq_zero _
@[simp] theorem D_C (a : Z2) : D (C a) = 0 := by simp [C_eq_smul_one]

theorem prodD (a b : A) : D (a*b) = D a * b + a * D b := by
  have e : D (a*b) = a • D b + b • D a := Derivation.leibniz _ _ _
  rw [e,smul_eq_mul,smul_eq_mul,mul_comm b,add_comm]

theorem der : Harvest.Der D := ⟨map_add _, prodD⟩

theorem D_square (a : A) : D (a*a) = 0 := by
  rw [prodD,mul_comm,CharTwo.add_self_eq_zero]

theorem DD_mul (a b : A) : D (D (a*b)) = D (D a)*b + a*D (D b) := by
  rw [prodD,map_add,prodD,prodD, ← add_assoc, add_assoc (D (D a)*b) (D a * D b),
    CharTwo.add_self_eq_zero, add_zero]

theorem D_six : Harvest.Six D where
  add := map_add _
  sub := map_sub _
  law := by intro a b; rw [prodD, DD_mul]; ring

theorem D_mono (m : Exps) (r : Z2) :
    D (monomial m r) = r • ∑ i ∈ m.support, monomial (m - unitExp i) (m i : Z2) * u (i+1) :=
  mkDerivation_monomial _ _ _ _

theorem D_mono_weight (m : Exps) (r : Z2) : D (monomial m r) ∈ W Z2 (mass m + 1) := by
  induction m using exp_ind with
  | zero => rw [monomial_zero',D_C]; exact Submodule.zero_mem _
  | step m i ih =>
    rw [mon_step,prodD, map_add,mass_unit]
    apply Submodule.add_mem
    · convert w_mul ih (w_var i) using 2; omega
    rw [show mark Z2 i = u i from rfl,D_u]
    convert w_mul (w_mon m r) (w_var (k := Z2) (i+1)) using 2

theorem D_weight {a : A} {n : ℕ} (ha : a ∈ W Z2 n) : D a ∈ W Z2 (n+1) := by
  refine w_ind (P := fun f => D f ∈ W Z2 (n+1)) ha (by simp) ?_ ?_
  · intro x y _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  intro d r h; rw [← h]; exact D_mono_weight d r

theorem layer_D (a : A) (n : ℕ) : layerP Z2 (n+1) (D a) = D (layerP Z2 n a) := by
  induction a using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,map_add,map_add,h,g]
  | monomial m r =>
    rw [layer_eq (D_mono_weight m r),layer_eq (w_mon m r)]
    simp [apply_ite D]

def DA : Submodule Z2 A := LinearMap.range D
def derivPart (n : ℕ) : Submodule Z2 A := (W Z2 n).map D

theorem mem_derivPart {n : ℕ} {v : A} (hv : v ∈ W Z2 (n+1)) :
    v ∈ derivPart n ↔ v ∈ DA := by
  constructor
  · rintro ⟨a,_,rfl⟩; exact ⟨_,rfl⟩
  rintro ⟨a,rfl⟩
  refine ⟨_,w_layer n a,?_⟩
  rw [← layer_D,layer_eq hv,ite_eq_left rfl]

def bud : A →ₗ[Z2] A := LinearMap.mul Z2 A (u 0) + D
def rho : Root Z2 →ₐ[Z2] A := evalRoot bud

theorem bud_apply (a : A) : bud a = u 0 * a + D a := rfl

@[simp] theorem rho_rt (x : RTree) : rho (rt Z2 x) = value bud x := evalRoot_rt .. 

theorem branch_formula (x : RTree) :
    rho (rt Z2 x) =
    (x.children.map (fun y => u 0 * rho (rt Z2 y) + D (rho (rt Z2 y)))).prod := by
  simp only [rho_rt]; exact value_children _ _

@[simp] theorem rho_s : rho (Six.s Z2) = u 0 := by
  rw [rho,evalRoot_s,bud_apply,D_one,mul_one,add_zero]

@[simp] theorem rho_h (a : Root Z2) : rho (Six.h Z2 a) = D (rho a) := by
  rw [rho,evalRoot_h,bud_apply,bud_apply,D_one,mul_one,add_zero,add_sub_cancel_left]

theorem rho_weight_tree (a : RTree) : rho (rt Z2 a) ∈ W Z2 a.wt := by
  induction a using branches_induction with
  | one => rw [map_one,map_one,RTree.wt_one]; exact w_one
  | step a b ha hb =>
    rw [map_mul,← M_rt,M_def,map_mul,map_add,rho_h,map_mul,rho_s,wt_mul,wt_parent,order_eq b]
    refine w_mul ha (Submodule.add_mem _ (D_weight hb) ?_)
    rw [Nat.add_comm]
    exact w_mul (w_var 0) hb

theorem rho_weight {a : Root Z2} {n : ℕ} (ha : a ∈ rootGrade Z2 n) :
    rho a ∈ W Z2 n := by
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨a,rfl,rfl⟩ := h; exact rho_weight_tree a
  | zero => simp
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul r _ _ x => rw [map_smul]; exact Submodule.smul_mem _ r x

end Bin
end Six
