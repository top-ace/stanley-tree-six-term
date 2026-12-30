module
public import Six.Words

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six.Spine
open Bin

def values := Submodule.span Z2 (Set.range eval)
theorem arm_in (v : List Bool) : eval v ∈ values :=
  Submodule.subset_span ⟨v,rfl⟩

theorem mul_first {a : A} (ha : a ∈ values) : u 0 * a ∈ values := by
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨v,rfl⟩ := h; rw [← eval_L]; exact arm_in _
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact values.add_mem h g
  | smul r _ _ h => rw [mul_smul_comm];exact values.smul_mem r h

theorem derived {a : A} (ha : a ∈ values) : D a ∈ values := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    have e := values.sub_mem (arm_in (true::v)) (arm_in (false::v))
    rwa [eval_M,eval_L,add_sub_cancel_right] at e
  | zero => simp
  | add _ _ _ _ h g => rw [map_add];exact values.add_mem h g
  | smul r _ _ h => rw [map_smul];exact values.smul_mem r h

theorem mul_any (i : ℕ) {a : A} (ha : a ∈ values) : u i * a ∈ values := by
  induction i generalizing a with
  | zero => exact mul_first ha
  | succ i h =>
    have e := values.sub_mem (derived (h ha)) (h (derived ha))
    rwa [prodD,D_u,add_sub_cancel_right] at e

theorem generate (a : A) : a ∈ values := by
  induction a using MvPolynomial.induction_on' with
  | add _ _ h g => exact values.add_mem h g
  | monomial m r =>
    rw [mon_smul]
    apply values.smul_mem
    induction m using exp_ind with
    | zero => simpa using arm_in []
    | step m i h =>
      rw [mon_step,mul_comm]; exact mul_any i h

def seen := (compact Z2).map obs

theorem two_words (v w : List Bool) :
    tr (u 0) (eval v) (eval w) ∈ seen := by
  refine ⟨extra (rt Z2 (arm v)) (rt Z2 (arm w)) (rt Z2 (parent 1)),
    family_mem ⟨v,w,rfl,rfl,rfl⟩,?_⟩
  rw [obs_extra,stick_rt,rho_s,tr_other]
  rfl

theorem one_word (v : List Bool) (b : A) : tr (u 0) (eval v) b ∈ seen := by
  induction generate b using Submodule.span_induction with
  | mem _ h => obtain ⟨w,rfl⟩ := h;exact two_words v w
  | zero => simp [tr]
  | add _ _ _ _ h g =>
    rw [tr,map_add,mul_add,map_add];exact seen.add_mem h g
  | smul r _ _ h =>
    rw [tr,map_smul,mul_smul_comm,map_smul];exact seen.smul_mem r h

theorem fixed_first (a b : A) : tr (u 0) a b ∈ seen := by
  induction generate a using Submodule.span_induction with
  | mem _ h => obtain ⟨v,rfl⟩ := h;exact one_word v b
  | zero => simp [tr]
  | add _ _ _ _ h g =>
    rw [tr,map_add,mul_add,add_mul,map_add];exact seen.add_mem h g
  | smul r _ _ h =>
    rw [tr,map_smul,mul_smul_comm,smul_mul_assoc,map_smul];exact seen.smul_mem r h

theorem first_word (v : List Bool) (b c : A) : tr (eval v) b c ∈ seen := by
  induction v generalizing b c with
  | nil => simp [tr]
  | cons x v h =>
    have e : tr (u 0 * eval v) b c ∈ seen := by
      rw [tr_product]
      exact seen.add_mem (h _ _) (fixed_first _ _)
    cases x
    · rw [eval_L];exact e
    rw [eval_M,tr,map_add,add_mul,add_mul,map_add]
    apply seen.add_mem _ e
    change tr (D (eval v)) b c ∈ seen
    rw [tr_D]
    exact seen.add_mem (h _ _) (h _ _)

theorem complete (a b c : A) : tr a b c ∈ seen := by
  induction generate a using Submodule.span_induction with
  | mem _ h => obtain ⟨v,rfl⟩ := h;exact first_word v b c
  | zero => simp [tr]
  | add _ _ _ _ h g =>
    rw [tr,map_add,add_mul,add_mul,map_add];exact seen.add_mem h g
  | smul r _ _ h =>
    rw [tr,map_smul,smul_mul_assoc,smul_mul_assoc,map_smul];exact seen.smul_mem r h

end Six.Spine
