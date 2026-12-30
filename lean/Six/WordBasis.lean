module
public import Six.WordLift
public import Six.UniversalIndex

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree Module
open scoped Classical

namespace Six.Spine
open Bin Change
variable {n : ℕ} (hn : 1 ≤ n)

abbrev Tests (n : ℕ) := Index n → Z2
abbrev Frame (n : ℕ) := Basis (Index n) Z2 (Tests n)
abbrev Choice (n : ℕ) := Index n → Tags n

/-- Select actual pairs of words as the correcting basis. -/
theorem select :
    ∃ (f : Choice n) (b : Frame n), ∀ i, codes hn (f i) = b i := by
  obtain ⟨t,ht,hs,hl⟩ := exists_linearIndependent Z2 (Set.range (codes hn))
  rw [codes_span] at hs
  have e : Set.range ((↑) : t → Tests n) = t := by ext x; simp
  let b : Basis t Z2 (Tests n) := Basis.mk hl (by rw [e,hs])
  have hc : Fintype.card t = Fintype.card (Index n) := by
    rw [← finrank_eq_card_basis b]
    exact finrank_pi Z2
  let g := Fintype.equivOfCardEq hc
  choose f hf using fun x : t => ht x.property
  refine ⟨fun i => f (g.symm i), b.reindex g,fun i => ?_⟩
  rw [Basis.reindex_apply,hf]
  simp [b]

variable {k : Type} [CommRing k]
variable {f : Choice n} {b : Frame n} (hb : ∀ i, codes hn (f i) = b i)
include hb

theorem int_combo (x : Kord ℤ n) :
    ∃ a : Index n → ℤ, x.val - ∑ i, a i • q ℤ (f i) ∈ Jord ℤ n := by
  let z := bits hn x.val
  choose a ha using fun i => ZMod.intCast_surjective (b.repr z i)
  let v : Forest ℤ := ∑ i, a i • q ℤ (f i)
  have hv : v ∈ Kord ℤ n := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (q_in _)
  refine ⟨a,(kernel_bits hn ⟨_,(Kord ℤ n).sub_mem x.property hv⟩).mp ?_⟩
  change bits hn (x.val-v) = 0
  rw [map_sub,sub_eq_zero,show v = _ from rfl,map_sum]
  change z = _
  refine (b.sum_repr z).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← Int.cast_smul_eq_zsmul Z2,ha]
  rw [show bits hn (q ℤ (f i)) = b i from hb i]

def chosen (k : Type) [CommRing k] (f : Choice n) :=
  Submodule.span k (Set.range (fun i => q k (f i)))

omit hb in
theorem chosen_le (f : Choice n) : chosen k f ≤ Kord k n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact q_in _

omit hb in
theorem chosen_mem (f : Choice n) (i : Index n) : q k (f i) ∈ chosen k f :=
  Submodule.subset_span ⟨i,rfl⟩

theorem cover (k : Type) [CommRing k] :
    Kord k n = Jord k n ⊔ chosen k f := by
  refine le_antisymm ?_ (sup_le Jord_le (chosen_le _))
  rw [presentation_order]
  refine sup_le le_sup_left ?_
  apply family_le
  intro x y z h
  let w := extra (rt ℤ x) (rt ℤ y) (rt ℤ z)
  have hw : w ∈ Lord ℤ n := family_mem h
  obtain ⟨a,ha⟩ := int_combo hn hb ⟨w,Lord_le hw⟩
  have hl : reduce k (∑ i, a i • q ℤ (f i)) ∈ chosen k f := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,q_reduce]
    exact (chosen k f).toAddSubgroup.zsmul_mem (chosen_mem f i) (a i)
  have eq : reduce k w = extra (rt k x) (rt k y) (rt k z) := by
    rw [show w = _ from rfl,reduce_extra,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]
  refine Submodule.mem_sup.mpr ⟨_,liftJ ha,_,hl,?_⟩
  rw [map_sub,sub_add_cancel,eq]

end Six.Spine
