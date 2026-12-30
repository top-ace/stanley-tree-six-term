module
public import Six.IndexFormula
public import Six.PartitionCount

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open Count

theorem mass_zero {m : Exps} (h : mass m = 0) : m = 0 := by
  ext i
  exact bounded ⟨m,h⟩ _ (Nat.zero_le _)

theorem w_zero_recover {p : A} (hp : p ∈ W Z2 0) : p = lifted (sem p) := by
  refine w_ind (P := fun f => f = lifted (sem f)) hp (by simp) ?_ ?_
  · intro a b _ _ ha hb
    rw [map_add,map_add,← ha,← hb]
  intro m r hm
  rw [mass_zero hm,mon_smul,map_smul,map_smul,MvPolynomial.monomial_zero',map_one,map_one]
  have e : lifted 1 = 1 := by
    rw [← t_unit,lifted,onTable_t,liftT_zero,pow_zero]
  rw [e]

theorem d_one : d 1 = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply bot_unique
  rintro _ ⟨a,⟨hi,hw⟩,rfl⟩
  have h := w_zero_recover hw
  rw [sem_I hi,map_zero] at h
  rw [h,map_zero]; exact Submodule.zero_mem _

def pcomp (n : ℕ) := count (n+n) n n
def dcomp (m : ℕ) := pcomp (m+1) + (if m%2=0 then pcomp (m/2) else 0)
  - (pcomp m + 1 + (m/2+1).choose 2)

theorem d_comp (m : ℕ) : d (m+2) = dcomp m := by
  have h := index_natural m
  unfold halfP at h
  simp only [partition_count] at h
  unfold dcomp pcomp
  omega

theorem d_small (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 9) : d n = 0 := by
  by_cases h : n=1
  · rw [h,d_one]
  let i : Fin 8 := ⟨n-2,by omega⟩
  have e : ∀ j : Fin 8, dcomp j.val = 0 := by decide
  rw [show n=i.val+2 by dsimp [i];omega,d_comp,e]

theorem d_ten : d 10 = 2 := by
  rw [show 10=8+2 by rfl,d_comp]
  decide

end Bin
end Six
