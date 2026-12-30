module
public import Six.Glue
public import Six.GraphCut

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Simultaneous translations of the open and closed coordinates. -/
open Polynomial
variable {k : Type} [CommRing k] (d : Mark k)

def sh : Mark k →ₐ[k] Mark k :=
  MvPolynomial.aeval fun i => close k ((X + C d) ^ i)
def shP : OpenCut k →ₐ[k] OpenCut k :=
  eval₂AlgHom (CAlgHom.comp (sh d)) (X + C d) (fun _ => Commute.all ..)

theorem sh_var (i : ℕ) : sh d (mark k i) = close k ((X + C d) ^ i) :=
  MvPolynomial.aeval_X _ _

@[simp] theorem sh_zero : sh d (mark k 0) = mark k 0 := by rw [sh_var,pow_zero,close_one]
@[simp] theorem shP_C (a : Mark k) : shP d (C a) = C (sh d a) := by
  rw [shP,eval₂AlgHom_apply,eval₂_C]; rfl
@[simp] theorem shP_X : shP d X = X + C d := by
  rw [shP,eval₂AlgHom_apply,eval₂_X]

theorem sh_close (f : OpenCut k) : sh d (close k f) = close k (shP d f) := by
  induction f using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,close_C_mul_X,map_mul,map_mul,map_pow,shP_C,
      shP_X,close_mul_C,sh_var,mul_comm]

theorem sh_cancel {e : Mark k} (he : sh d e = -d) :
    (sh d).comp (sh e) = AlgHom.id k (Mark k) := by
  apply MvPolynomial.algHom_ext
  intro i
  change sh d (sh e (mark k i)) = mark k i
  rw [sh_var,sh_close,map_pow,map_add,shP_X,shP_C,he,map_neg,add_neg_cancel_right,
    close_X_pow]

def closedShift (k : Type) [CommRing k] : Mark k ≃ₐ[k] Mark k :=
  AlgEquiv.ofAlgHom (sh (-mark k 0)) (sh (mark k 0))
    (sh_cancel _ (by simp)) (sh_cancel _ (by simp))

def G (k : Type) [CommRing k] : Root k →ₐ[k] OpenCut k :=
  (shP (-mark k 0)).comp (F k)

theorem close_G (a : Root k) : close k (G k a) = closedShift k (U k (π k a)) := by
  rw [G,AlgHom.comp_apply, ← sh_close, U_π]; rfl

@[simp] theorem G_s : G k (s k) = X := by simp [G,F_s]

theorem G_h (a : Root k) :
    G k (h k a) = C (close k (G k a)) - C (mark k 0) * G k a := by
  simp only [G,AlgHom.comp_apply,F_h,map_sub,map_mul,shP_C,sh_zero,sh_close]

def z (k : Type) [CommRing k] (i : ℕ) : OpenCut k :=
  C (mark k i) - C (mark k 0) * X ^ i

theorem G_h_pow (i : ℕ) : G k (h k (s k ^ i)) = z k i := by
  rw [G_h,map_pow,G_s,close_X_pow,z]

theorem G_hh (a : Root k) :
    G k (h k (h k a)) = -C (mark k 0) * G k (h k a) := by
  rw [G_h (h k a),close_G,π_h_zero,map_zero,map_zero,map_zero,zero_sub]; ring

end Six
