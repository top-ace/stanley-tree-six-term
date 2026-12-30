module
public import Six.Straighten
public import Six.Coordinates

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Linear decoding of the normal words. The positive levels use the same
pairwise compatibility lemma as the rerooting submodule. -/
namespace Decode
open Polynomial Harvest
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (u : A →ₗ[k] A) (t : A)

def base : Mark k →ₐ[k] A :=
  MvPolynomial.aeval (fun i => if i = 0 then t else u (t ^ i))

@[simp] theorem base_zero : base u t (mark k 0) = t := by simp [base,mark]

theorem base_mark {i : ℕ} (hi : i ≠ 0) : base u t (mark k i) = u (t^i) := by
  simp [base,mark,hi]

def rule (j i : ℕ) : Mark k →ₗ[k] A :=
  (LinearMap.mulRight k (u (iter u j (t^i)))).comp (base u t).toLinearMap

theorem rule_apply (j i : ℕ) (a : Mark k) :
    rule u t j i a = base u t a * u (iter u j (t^i)) := rfl

variable (hb : ∀ a b, Harvest.B u a b = 0)
include hb

theorem rule_symm (r i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (a : Mark k) :
    rule u t r i (a * mark k j) = rule u t r j (a * mark k i) := by
  rw [rule_apply,rule_apply,map_mul,map_mul,base_mark _ _ hi,base_mark _ _ hj,
    mul_assoc,mul_assoc]
  have e := Straighten.swap_iter hb (t^j) (t^i) 0 r
  rw [Nat.zero_add,iter,mul_comm _ (u (t^i))] at e
  rw [e]

def level (j : ℕ) : Mark k →ₗ[k] A :=
  if j = 0 then (base u t).toLinearMap else
    (glue_linear (fun i => i ≠ 0) (rule u t j) (rule_symm u t hb j)).choose

theorem level_mark (j : ℕ) {i : ℕ} (hi : i ≠ 0) (a : Mark k) :
    level u t hb j (a * mark k i) = base u t a * u (iter u j (t^i)) := by
  by_cases hj : j = 0
  · simp [level,hj,base_mark _ _ hi,iter]
  unfold level
  rw [ite_eq_right hj]
  exact (glue_linear (fun i => i ≠ 0) (rule u t j) (rule_symm u t hb j)).choose_spec.1 i hi a

def read : OpenCut k →ₗ[k] A := Polynomial.lsum (level u t hb)

theorem read_at (p : Mark k) (j : ℕ) :
    read u t hb (C p * X ^ j) = level u t hb j p := by
  rw [read,C_mul_X_pow_eq_monomial,lsum_apply,sum_monomial_index _ _ (by simp)]

theorem read_C (p : Mark k) : read u t hb (C p) = base u t p := by
  simpa [level] using read_at u t hb p 0

theorem read_mark (j : ℕ) {i : ℕ} (hi : i ≠ 0) (p : Mark k) :
    read u t hb (C p * (C (mark k i) * X ^ j)) = base u t p * u (iter u j (t^i)) := by
  rw [← mul_assoc,← map_mul,read_at,level_mark _ _ _ j hi]

end Decode
end Six
