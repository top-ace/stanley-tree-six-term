module
public import Six.BaseChange

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Change
open Bin Module
variable {n : ℕ} (hn : 1 ≤ n) {k : Type} [CommRing k]

theorem liftJ {x : Forest ℤ} (hx : x ∈ Jord ℤ n) : reduce k x ∈ Jord k n := by
  rw [Jord_eq] at hx ⊢
  exact ⟨reduce_grade hx.1,reduce_J hx.2⟩

theorem residues_kill {x : Forest k} (hx : x ∈ Jord k n) : residues hn k x = 0 := by
  suffices Jord k n ≤ LinearMap.ker (residues hn k) from this hx
  apply family_le
  intro a b c h
  let y := six (rt ℤ a) (rt ℤ b) (rt ℤ c)
  have hy : y ∈ Jord ℤ n := family_mem h
  have hz : bits hn y = 0 := (kernel_bits hn ⟨y,Jord_le hy⟩).mpr hy
  have he : reduce k y = six (rt k a) (rt k b) (rt k c) := by
    rw [show y = _ from rfl,reduce_six,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]
  rw [← he,LinearMap.mem_ker]
  funext i
  rw [residues_reduce,hz,Pi.zero_apply,map_zero,Pi.zero_apply]

def combine (a : Index n → k) := ∑ i, a i • reduce k (gen hn i).val

theorem combine_mem (a : Index n → k) : combine hn a ∈ Kord k n :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (reduce_K (gen hn i).property)

theorem combine_cast (a : Index n → ℤ) :
    combine hn (fun i => (a i : k)) = reduce k (∑ i, a i • (gen hn i).val) := by
  unfold combine
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Int.cast_smul_eq_zsmul]

theorem combine_L {v : Forest k} (hv : v ∈ Lord k n) :
    ∃ a : Index n → k, v - combine hn a ∈ Jord k n := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,h,rfl⟩ := h
    let y := extra (rt ℤ a) (rt ℤ b) (rt ℤ c)
    have hy : y ∈ Lord ℤ n := family_mem h
    have e : reduce k y = extra (rt k a) (rt k b) (rt k c) := by
      rw [show y = _ from rfl,Six.reduce_extra,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]
    obtain ⟨w,hw⟩ := integer_span hn ⟨y,Lord_le hy⟩
    exact ⟨fun i => (w i : k),by rw [combine_cast,← e,← map_sub]; exact liftJ hw⟩
  | zero => exact ⟨0,by simp [combine]⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    refine ⟨a+b,?_⟩
    simp only [combine,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [add_sub_add_comm]; exact Submodule.add_mem _ ha hb
  | smul c _ _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨c • a,?_⟩
    have e : combine hn (c • a) = c • combine hn a := by
      simp [combine,Finset.smul_sum,smul_smul]
    rw [e,← smul_sub]
    exact Submodule.smul_mem _ _ ha

theorem combine_K {v : Forest k} (hv : v ∈ Kord k n) :
    ∃ a : Index n → k, v - combine hn a ∈ Jord k n := by
  rw [presentation_order] at hv
  obtain ⟨j,hj,l,hl,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,ha⟩ := combine_L hn hl
  exact ⟨a,by rw [add_sub_assoc]; exact Submodule.add_mem _ hj ha⟩

theorem ker_residues {v : Forest k} (hv : v ∈ Kord k n) :
    residues hn k v = 0 ↔ v ∈ Jord k n := by
  refine ⟨fun h => ?_, residues_kill hn⟩
  obtain ⟨a,ha⟩ := combine_K hn hv
  have he := residues_kill hn ha
  rw [map_sub,sub_eq_zero,h,combine,residues_linear] at he
  have ht : combine hn a ∈ Jord k n := by
    apply Submodule.sum_mem
    intro i _
    have hi : modTwo k (a i) = 0 := (congrFun he i).symm
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi)
    rw [hc,mul_comm,mul_smul,two_smul]
    exact Submodule.smul_mem _ _ (twice_order (reduce_K (gen hn i).property))
  simpa only [sub_add_cancel] using (Jord k n).add_mem ha ht

variable (k)

def inside (n : ℕ) := (Jord k n).comap (Kord k n).subtype

theorem restricted_ker :
    LinearMap.ker ((residues hn k).domRestrict (Kord k n)) = inside k n := by
  ext x
  exact ker_residues hn x.property

theorem restricted_onto :
    Function.Surjective ((residues hn k).domRestrict (Kord k n)) := by
  intro q
  choose a ha using fun i => Ideal.Quotient.mk_surjective (q i)
  refine ⟨⟨_,combine_mem hn a⟩,?_⟩
  change residues hn k (combine hn a) = q
  rw [combine,residues_linear]
  exact funext ha

/-- Base change of the defect over an arbitrary commutative ring, with
no assumption of flatness, reducedness, or a characteristic dichotomy. -/
def universal :
    (@HasQuotient.Quotient (↥(Kord k n)) _ (Submodule.hasQuotient (R:=k)) (inside k n)) ≃ₗ[k] (Fin (d n) → Two k) :=
  (Submodule.quotEquivOfEq (R:=k) (M:=↥(Kord k n)) _ _ (restricted_ker hn k).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (restricted_onto hn k))

end Change
end Six
