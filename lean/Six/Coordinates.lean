module
public import Six.Translate

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Polynomial coordinates with the outer variable standing for the
negative singleton variable, inner index zero for the open star variable,
and positive inner indices for z. Both substitutions have explicit inverses. -/
open Polynomial

variable {k : Type} [CommRing k]

def substP (v : ℕ → OpenCut k) (b : OpenCut k) : OpenCut k →ₐ[k] OpenCut k :=
  eval₂AlgHom (MvPolynomial.aeval v) b (fun _ => Commute.all ..)

@[simp] theorem substP_var (v : ℕ → OpenCut k) (b : OpenCut k) (i : ℕ) :
    substP v b (C (mark k i)) = v i := by
  rw [substP,eval₂AlgHom_apply,eval₂_C]
  exact MvPolynomial.aeval_X _ _

@[simp] theorem substP_X (v : ℕ → OpenCut k) (b : OpenCut k) :
    substP v b X = b := by
  rw [substP,eval₂AlgHom_apply,eval₂_X]

theorem open_ext {f g : OpenCut k →ₐ[k] OpenCut k}
    (hv : ∀ i, f (C (mark k i)) = g (C (mark k i))) (ht : f X = g X) : f = g :=
  Polynomial.algHom_ext' (MvPolynomial.algHom_ext hv) ht

def toCoord (k : Type) [CommRing k] : OpenCut k →ₐ[k] OpenCut k :=
  substP (fun i => if i = 0 then -X else C (mark k i) - X * C (mark k 0) ^ i)
    (C (mark k 0))

def fromCoord (k : Type) [CommRing k] : OpenCut k →ₐ[k] OpenCut k :=
  substP (fun i => if i = 0 then X else z k i) (-C (mark k 0))

@[simp] theorem toCoord_t : toCoord k X = C (mark k 0) := substP_X ..
@[simp] theorem toCoord_0 : toCoord k (C (mark k 0)) = -X := by simp [toCoord]
theorem toCoord_mark {i : ℕ} (hi : i ≠ 0) :
    toCoord k (C (mark k i)) = C (mark k i) - X * C (mark k 0) ^ i := by
  simp [toCoord,hi]
theorem toCoord_z {i : ℕ} (hi : i ≠ 0) : toCoord k (z k i) = C (mark k i) := by
  rw [z,map_sub,toCoord_mark hi,map_mul,toCoord_0,map_pow,toCoord_t]; ring

@[simp] theorem fromCoord_t : fromCoord k X = -C (mark k 0) := substP_X ..
@[simp] theorem fromCoord_0 : fromCoord k (C (mark k 0)) = X := by simp [fromCoord]
theorem fromCoord_mark {i : ℕ} (hi : i ≠ 0) : fromCoord k (C (mark k i)) = z k i := by
  simp [fromCoord,hi]

def coords (k : Type) [CommRing k] : OpenCut k ≃ₐ[k] OpenCut k :=
  AlgEquiv.ofAlgHom (toCoord k) (fromCoord k)
    (by
      apply open_ext
      · intro i
        by_cases hi : i = 0
        · simp [hi]
        rw [AlgHom.comp_apply, fromCoord_mark hi, toCoord_z hi]; rfl
      simp)
    (by
      apply open_ext
      · intro i
        by_cases hi : i = 0
        · simp [hi]
        rw [AlgHom.comp_apply,toCoord_mark hi,map_sub,fromCoord_mark hi,map_mul,fromCoord_t,
          map_pow,fromCoord_0,AlgHom.id_apply,z]; ring
      simp)

def encode (k : Type) [CommRing k] : Root k →ₐ[k] OpenCut k := (toCoord k).comp (G k)

@[simp] theorem encode_s : encode k (s k) = C (mark k 0) := by simp [encode]
theorem encode_base {i : ℕ} (hi : i ≠ 0) :
    encode k (h k (s k ^ i)) = C (mark k i) := by
  rw [encode,AlgHom.comp_apply,G_h_pow,toCoord_z hi]

theorem encode_step (a : Root k) :
    encode k (h k (h k a)) = X * encode k (h k a) := by
  simp only [encode,AlgHom.comp_apply,G_hh,map_mul,map_neg,toCoord_0,neg_neg]

end Six
