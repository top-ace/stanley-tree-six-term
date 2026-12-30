module
public import Six.WordBasis

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree Module
open scoped Classical

namespace Six.Spine
open Bin Change
variable {n : ℕ} (hn : 1 ≤ n) {k : Type} [CommRing k]

/-- The dual of the selected binary basis on the ambient free module. -/
def coefficient (b : Frame n) (i : Index n) (k : Type) [CommRing k] :
    Forest k →ₗ[k] Two k :=
  onTree k fun t => bit k (b.repr (bits hn (basisT ℤ t)) i)

theorem coeff_reduce (b : Frame n) (i : Index n) (v : Forest ℤ) :
    coefficient hn b i k (reduce k v) = bit k (b.repr (bits hn v) i) := by
  induction v using treeVec_ind with
  | basis t => rw [reduce_basis,coefficient,onTree_basis]
  | add _ _ h g =>
    rw [map_add,map_add,h,g,map_add,map_add,Finsupp.add_apply,map_add]
  | smul a _ h =>
    rw [map_smul,map_zsmul,h,map_smul,map_zsmul,Finsupp.smul_apply,map_zsmul]

theorem coeff_vanish (b : Frame n) (i : Index n) {x : Forest k} (hx : x ∈ Jord k n) :
    coefficient hn b i k x = 0 := by
  suffices Jord k n ≤ LinearMap.ker (coefficient hn b i k) from this hx
  apply family_le
  intro p r t e
  let a := six (rt ℤ p) (rt ℤ r) (rt ℤ t)
  have ha : a ∈ Jord ℤ n := family_mem e
  have he : reduce k a = six (rt k p) (rt k r) (rt k t) := by
    rw [show a = _ from rfl,reduce_six,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]
  have hz : bits hn a = 0 := (kernel_bits hn ⟨a,Jord_le ha⟩).mpr ha
  rw [← he,LinearMap.mem_ker,coeff_reduce,hz,map_zero,Finsupp.zero_apply,map_zero]

variable {f : Choice n} {b : Frame n} (hb : ∀ i, codes hn (f i) = b i)
include hb

theorem coeff_eval (i j : Index n) :
    coefficient hn b i k (q k (f j)) = if j=i then 1 else 0 := by
  rw [← q_reduce,coeff_reduce,show bits hn (q ℤ (f j)) = b j from hb j,Basis.repr_self_apply]
  split <;> simp

theorem free_mod_two (a : Index n → k) :
    (∑ i, a i • q k (f i)) ∈ Jord k n ↔ ∀ i, (2:k) ∣ a i := by
  constructor
  · intro h i
    have H := coeff_vanish hn b i h
    rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at H
    · rw [map_smul,coeff_eval hn hb,ite_eq_left rfl,Algebra.smul_def,mul_one] at H
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp H)
    intro j _ hji
    rw [map_smul,coeff_eval hn hb,ite_eq_right hji,smul_zero]
  intro h
  apply Submodule.sum_mem
  intro i _
  obtain ⟨r,hr⟩ := h i
  rw [hr,mul_comm,mul_smul,two_smul]
  exact Submodule.smul_mem _ r (twice_order (q_in _))

theorem unique_tags : Function.Injective f := by
  intro i j he
  exact b.injective (by rw [← hb,he,hb])

end Six.Spine
