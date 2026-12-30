module
public import Six.Translate
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! The full kernel of closure is realized by differences of rootings.
The bracket with s^j realizes multiplication by the j-th independent
closed variable on every element already obtained. -/
open Polynomial

variable {k : Type} [CommRing k]

def rerootImage (k : Type) [CommRing k] : Submodule k (OpenCut k) :=
  (LinearMap.ker (π k)).map (G k).toLinearMap

def bracket (a b : Root k) : Root k := a * h k b - b * h k a

theorem bracket_zero (a b : Root k) : π k (bracket a b) = 0 := by
  rw [bracket,map_sub,← π_h,mul_comm,sub_self]

theorem bracket_G (a b : Root k) :
    G k (bracket a b) = G k a * C (close k (G k b)) - G k b * C (close k (G k a)) := by
  rw [bracket,map_sub,map_mul,map_mul,G_h,G_h]; ring

theorem bracket_mem (a b : Root k) : G k (bracket a b) ∈ rerootImage k :=
  Submodule.mem_map.mpr ⟨_,LinearMap.mem_ker.mpr (bracket_zero a b),rfl⟩

theorem reroot_pair (i j : ℕ) :
    X ^ i * C (mark k j) - X ^ j * C (mark k i) ∈ rerootImage k := by
  have e := bracket_mem (s k ^ i) (s k ^ j)
  simpa only [bracket_G,map_pow,G_s,close_X_pow] using e

theorem reroot_var {x : OpenCut k} (hx : x ∈ rerootImage k) (j : ℕ) :
    x * C (mark k j) ∈ rerootImage k := by
  obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hx
  change G k a * _ ∈ _
  have e := bracket_mem a (s k ^ j)
  rw [bracket_G, map_pow,G_s, close_X_pow, close_G, LinearMap.mem_ker.mp ha,
    map_zero,map_zero,map_zero,mul_zero,sub_zero] at e
  exact e

theorem reroot_coeff {x : OpenCut k} (hx : x ∈ rerootImage k) (a : Mark k) :
    x * C a ∈ rerootImage k := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    rw [mul_comm]
    exact (show r • x = C (MvPolynomial.C r) * x by
      rw [Algebra.smul_def]; rfl) ▸ (rerootImage k).smul_mem r hx
  | add a b ha hb => rw [map_add,mul_add]; exact (rerootImage k).add_mem ha hb
  | mul_X a i ha => rw [map_mul,← mul_assoc]; exact reroot_var ha i

def markRule (k : Type) [CommRing k] (i : ℕ) :
    Mark k →ₗ[k] OpenCut k ⧸ rerootImage k :=
  (rerootImage k).mkQ.comp
    ((LinearMap.mul k (OpenCut k) (X ^ i)).comp CAlgHom.toLinearMap)

theorem markRule_apply (i : ℕ) (a : Mark k) :
    markRule k i a = (rerootImage k).mkQ (X ^ i * C a) := rfl

theorem close_factor (k : Type) [CommRing k] :
    ∃ g : Mark k →ₗ[k] OpenCut k ⧸ rerootImage k,
      ∀ t, g (close k t) = (rerootImage k).mkQ t := by
  have he (i j : ℕ) (_ : True) (_ : True) (a : Mark k) :
      markRule k i (a * mark k j) = markRule k j (a * mark k i) := by
    rw [markRule_apply,markRule_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero,map_mul,map_mul]
    convert reroot_coeff (reroot_pair i j) a using 1
    ring
  obtain ⟨g,hg,_⟩ := glue_linear (fun _ => True) (markRule k) he
  refine ⟨g,fun t => ?_⟩
  induction t using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | monomial i a =>
    rw [close_monomial,mul_comm,hg i trivial,markRule_apply,mul_comm,C_mul_X_pow_eq_monomial]

theorem close_kernel (t : OpenCut k) :
    close k t = 0 ↔ ∃ a, π k a = 0 ∧ G k a = t := by
  constructor
  · intro ht
    obtain ⟨g,hg⟩ := close_factor k
    have hm : t ∈ rerootImage k := (Submodule.Quotient.mk_eq_zero _).mp
      (show (rerootImage k).mkQ t = 0 by rw [← hg,ht,map_zero])
    exact Submodule.mem_map.mp hm
  rintro ⟨a,ha,rfl⟩
  rw [close_G,ha,map_zero,map_zero]

theorem lift_cut_zero {v : Forest k} (hv : U k v = 0) :
    ∃ a, π k a = v ∧ G k a = 0 := by
  obtain ⟨a,rfl⟩ := π_surj v
  have z : close k (G k a) = 0 := by rw [close_G,hv,map_zero]
  obtain ⟨b,hb,hg⟩ := (close_kernel _).mp z
  exact ⟨a-b,by rw [map_sub,hb,sub_zero],by rw [map_sub,hg,sub_self]⟩

end Six
