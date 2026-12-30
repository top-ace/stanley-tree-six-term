module
public import Six.Quartic

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six.Spine
open Bin Change
variable {n : ℕ} (hn : 1 ≤ n)

theorem binary_in {x : Forest Z2} (hx : U Z2 x = 0) : obs x ∈ seen := by
  have e : LinearMap.ker (U Z2) ≤ seen.comap obs := by
    rw [presentation]
    apply sup_le
    · intro v hv
      change obs v ∈ seen
      rw [LinearMap.mem_ker.mp (J_obs hv)]
      exact seen.zero_mem
    apply family_le
    intro a b c _
    change obs (extra _ _ _) ∈ seen
    rw [obs_extra,← tr_other]
    exact complete _ _ _
  exact e (show x ∈ LinearMap.ker (U Z2) from hx)

theorem integral_in {x : Forest ℤ} (hx : U ℤ x = 0) : x ∈ J ℤ ⊔ compact ℤ := by
  obtain ⟨y,hy,he⟩ := binary_in (reduce_ker (k:=Z2) hx)
  obtain ⟨z,hz,rfl⟩ := lift_rows (f:=extra) (g:=extra) (P:=sockets)
    (by intros; rw [reduce_extra,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]) hy
  have h : U ℤ z = 0 := L_ker (sub_L ℤ hz)
  refine Submodule.mem_sup.mpr ⟨x-z,?_,z,hz,sub_add_cancel _ _⟩
  rw [integral_test,map_sub,hx,h,sub_zero,map_sub,map_sub,he,sub_self]
  exact ⟨rfl,rfl⟩

def allQ (k : Type) [CommRing k] (n : ℕ) : Submodule k (Forest k) :=
  Submodule.span k (Set.range (q (n:=n) k))

theorem project_compact {x : Forest ℤ} (hx : x ∈ compact ℤ) (n : ℕ) :
    project ℤ n x ∈ allQ ℤ n := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,⟨v,w,rfl,rfl,rfl⟩,rfl⟩ := h
    have e : extra (rt ℤ (arm v)) (rt ℤ (arm w)) (rt ℤ (parent 1)) =
        row ℤ v.reverse w := by rw [row,List.reverse_reverse]
    rw [e,project_grade (row_grade _ _)]
    split
    · exact Submodule.subset_span ⟨⟨(v.reverse,w),by dsimp; omega⟩,rfl⟩
    exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ r h

theorem integral_span {x : Forest ℤ} (h : x ∈ Kord ℤ n) :
    ∃ y ∈ allQ ℤ n, x-y ∈ Jord ℤ n := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (integral_in h.2)
  have e := grade_iff.mp h.1
  rw [map_add] at e
  refine ⟨_,project_compact hb n,?_⟩
  rw [← e,add_sub_cancel_right]
  exact project_J ha n

def codes : Tags n → (Index n → Z2) := fun p => bits hn (q ℤ p)

theorem codes_surjective (x : Index n → Z2) :
    ∃ a ∈ Kord ℤ n, bits hn a = x := by
  obtain ⟨v,hv⟩ := (elementary n hn).surjective x
  obtain ⟨y,rfl⟩ := (inK n).mkQ_surjective v
  exact ⟨_,y.property,(bits_apply hn y).trans hv⟩

theorem codes_span : Submodule.span Z2 (Set.range (codes hn)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,hv,rfl⟩ := codes_surjective hn x
  obtain ⟨y,hy,he⟩ := integral_span hv
  have h : bits hn (v-y) = 0 := (kernel_bits hn ⟨_,Jord_le he⟩).mpr he
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  clear h he
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h;exact Submodule.subset_span ⟨i,rfl⟩
  | zero => simp
  | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul];exact (Submodule.span Z2 (Set.range (codes hn))).toAddSubgroup.zsmul_mem h r

end Six.Spine
