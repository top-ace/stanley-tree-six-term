module
public import Six.Decode

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Simultaneous straightening retains the actual graph polynomial as the
second coordinate. No faithfulness of a context quotient is assumed. -/
namespace Pair
open Polynomial Harvest
variable {k : Type} [CommRing k]

def dc (k : Type) [CommRing k] : OpenCut k →ₗ[k] OpenCut k :=
  ((Algebra.linearMap (Mark k) (OpenCut k)).comp (close k) -
    LinearMap.mul (Mark k) _ (C (mark k 0))).restrictScalars k

theorem dc_apply (a : OpenCut k) :
    dc k a = C (close k a) - C (mark k 0) * a := rfl

theorem dc_eq : ⇑(dc k) = Harvest.delta (Cclose k) := by
  funext x
  simp [dc_apply,Harvest.delta,Cclose]

theorem dc_dc (a : OpenCut k) : dc k (dc k a) = -C (mark k 0) * dc k a := by
  have e : C (close k (dc k a)) = 0 := by
    rw [dc_eq]; exact Harvest.closedZero (closure k) a
  rw [dc_apply (dc k a), e]; ring

abbrev A (k : Type) [CommRing k] := Ctx (both k)
abbrev D (k : Type) [CommRing k] := A k × OpenCut k
abbrev op (k : Type) [CommRing k] := hop (both k)
abbrev g (k : Type) [CommRing k] := q (both k)

def pair (k : Type) [CommRing k] : Root k →ₐ[k] D k := (g k).prod (G k)
def d (k : Type) [CommRing k] : D k →ₗ[k] D k := (op k).prodMap (dc k)
def star (k : Type) [CommRing k] : D k := pair k (s k)

@[simp] theorem pair_fst (x : Root k) : (pair k x).1 = g k x := rfl
@[simp] theorem pair_snd (x : Root k) : (pair k x).2 = G k x := rfl
@[simp] theorem d_fst (x : D k) : (d k x).1 = op k x.1 := rfl
@[simp] theorem d_snd (x : D k) : (d k x).2 = dc k x.2 := rfl

theorem pair_h (x : Root k) : pair k (Six.h k x) = d k (pair k x) := by
  apply Prod.ext
  · rfl
  exact G_h x

theorem op_B (a b : A k) : Harvest.B (op k) a b = 0 :=
  hop_B (both k) le_sup_right a b

theorem d_B (a b : D k) : Harvest.B (d k) a b = 0 := by
  apply Prod.ext
  · exact op_B a.1 b.1
  change dc k a.2 * dc k (dc k b.2) - dc k b.2 * dc k (dc k a.2) = 0
  rw [dc_dc,dc_dc]; ring

theorem d_six : Harvest.Six (d k) where
  add := map_add _
  sub := map_sub _
  law := by
    intro a b
    apply Prod.ext
    · exact (hop_six (both k) le_sup_left).law a.1 b.1
    have hd : Harvest.Six (dc k) := by rw [dc_eq]; exact Harvest.evaluation (closure k)
    exact hd.law a.2 b.2

theorem d_one : d k 1 = 0 := by
  rw [← map_one (pair k), ← pair_h, h_one,map_zero]

theorem pair_normal (a : Root k) :
    pair k a ∈ Straighten.normal (d k) (star k) :=
  Straighten.all (k := k) (A := D k) (u := d k) (t := star k)
    (d_B (k := k)) (d_six (k := k)) (d_one (k := k)) (pair k) rfl (pair_h (k := k)) a

theorem star_pow (i : ℕ) : star k ^ i = pair k (Six.s k ^ i) :=
  (map_pow _ _ _).symm

theorem fst_star_pow (i : ℕ) : (star k ^ i).1 = (star k).1 ^ i := by
  rw [star_pow, pair_fst, map_pow]; rfl

theorem snd_seed {i : ℕ} (hi : i ≠ 0) :
    toCoord k (d k (star k ^ i)).2 = C (mark k i) := by
  rw [star_pow,← pair_h,pair_snd]
  exact encode_base hi

theorem fst_iter (x : D k) (j : ℕ) :
    (iter (d k) j x).1 = iter (op k) j x.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter,iter,d_fst,ih]

theorem snd_iter {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    toCoord k (d k (iter (d k) j (star k ^ i))).2 = C (mark k i) * X ^ j := by
  induction j with
  | zero => rw [iter,pow_zero,mul_one,snd_seed hi]
  | succ j ih =>
    rw [iter,d_snd,d_snd,dc_dc,map_mul,map_neg,toCoord_0,neg_neg,← d_snd,ih,pow_succ]
    ring

theorem plain {x : D k} (hx : Straighten.Plain (d k) (star k) x) :
    ∃ p : Mark k, toCoord k x.2 = C p ∧ x.1 = Decode.base (op k) (star k).1 p := by
  induction hx with
  | pure m =>
    refine ⟨mark k 0 ^ m,?_,?_⟩
    · rw [star_pow,pair_snd,map_pow,G_s,map_pow,toCoord_t,map_pow]
    rw [fst_star_pow,map_pow,Decode.base_zero]
  | push _ i hi ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨p * mark k i,?_,?_⟩
    · rw [Prod.snd_mul,map_mul,hp,snd_seed hi,map_mul]
    rw [Prod.fst_mul,d_fst,fst_star_pow,he,map_mul,Decode.base_mark _ _ hi]

def reader (k : Type) [CommRing k] : OpenCut k →ₗ[k] A k :=
  (Decode.read (op k) (star k).1 op_B).comp (toCoord k).toLinearMap

theorem correct {x : D k} (hx : Straighten.BasisWord (d k) (star k) x) :
    reader k x.2 = x.1 := by
  change Decode.read _ _ _ (toCoord k _) = _
  rcases hx with h|⟨x,i,j,h,hi,rfl⟩
  · obtain ⟨p,hp,he⟩ := plain h
    rw [hp,Decode.read_C,he]
  obtain ⟨p,hp,he⟩ := plain h
  rw [Prod.snd_mul,map_mul,hp,snd_iter hi,Decode.read_mark _ _ _ j hi,
    Prod.fst_mul,d_fst,fst_iter,fst_star_pow,he]

theorem read_normal {x : D k} (hx : x ∈ Straighten.normal (d k) (star k)) :
    reader k x.2 = x.1 := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact correct h
  | zero => exact map_zero _
  | add _ _ _ _ h e => rw [Prod.snd_add,Prod.fst_add,map_add,h,e]
  | smul _ _ _ h => rw [Prod.smul_snd,Prod.smul_fst,map_smul,h]

theorem read_G (a : Root k) : reader k (G k a) = q (both k) a :=
  read_normal (pair_normal a)

end Pair
end Six
