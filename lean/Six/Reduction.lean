module
public import Six.Lifts

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! Integral lifting uses actual signed rows. An equation over the binary
field is not taken as proof of an equation over the integers. -/
variable {k : Type} [CommRing k]

def reduceRoot (k : Type) [CommRing k] : Root ℤ →ₗ[ℤ] Root k := onRoot ℤ (rt k)

@[simp] theorem reduceRoot_rt (a : RTree) : reduceRoot k (rt ℤ a) = rt k a :=
  onRoot_rt _ _

@[simp] theorem reduceRoot_one : reduceRoot k 1 = 1 := by
  rw [← map_one (rt ℤ),reduceRoot_rt,map_one]

@[simp] theorem reduceRoot_mul (a b : Root ℤ) :
    reduceRoot k (a*b) = reduceRoot k a * reduceRoot k b := by
  induction a using root_ind with
  | add _ _ h g => rw [add_mul,map_add,h,g,map_add,add_mul]
  | smul r _ h => rw [smul_mul_assoc,map_smul,h,map_smul,smul_mul_assoc]
  | basis a =>
    induction b using root_ind with
    | add _ _ h g => rw [mul_add,map_add,h,g,map_add,mul_add]
    | smul r _ h => rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]
    | basis b => rw [← map_mul,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt,map_mul]

@[simp] theorem reduceRoot_M (a : Root ℤ) : reduceRoot k (M ℤ a) = M k (reduceRoot k a) := by
  induction a using root_ind with
  | basis => simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul r _ h => simp only [map_smul,map_zsmul,h]

@[simp] theorem reduceRoot_h (a : Root ℤ) : reduceRoot k (h ℤ a) = h k (reduceRoot k a) := by
  simp only [h_def,s,map_sub,reduceRoot_mul,reduceRoot_M,reduceRoot_one]

@[simp] theorem reduce_π (a : Root ℤ) : reduce k (π ℤ a) = π k (reduceRoot k a) := by
  induction a using root_ind with
  | basis => simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul r _ h => simp only [map_smul,map_zsmul,h]

theorem reduce_six (a b c : Root ℤ) :
    reduce k (six a b c) = six (reduceRoot k a) (reduceRoot k b) (reduceRoot k c) := by
  simp only [six_eq,reduce_π,H,reduceRoot_mul,map_add,map_sub,reduceRoot_h]

theorem reduce_extra (a b c : Root ℤ) :
    reduce k (extra a b c) = extra (reduceRoot k a) (reduceRoot k b) (reduceRoot k c) := by
  simp only [extra,reduce_π,B,reduceRoot_mul,map_sub,reduceRoot_h]

theorem reduce_proj (v : Forest ℤ) (n : ℕ) :
    reduce k (project ℤ n v) = project k n (reduce k v) := by
  induction v using treeVec_ind with
  | basis t =>
    rw [project_basis,reduce_basis,project_basis]
    split <;> simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul r _ h => simp only [map_smul,map_zsmul,h]

theorem reduce_J {v : Forest ℤ} (hv : v ∈ J ℤ) : reduce k v ∈ J k := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    rw [reduce_six]; exact six_mem _ _ _
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [map_smul]; exact (J k).toAddSubgroup.zsmul_mem h r

theorem reduce_grade {v : Forest ℤ} {n : ℕ} (hv : v ∈ grade ℤ n) : reduce k v ∈ grade k n := by
  rw [grade_iff,← reduce_proj,grade_iff.mp hv]

theorem reduce_ker {v : Forest ℤ} (hv : U ℤ v = 0) : U k (reduce k v) = 0 := by
  rw [reduce_U,hv,map_zero]

theorem reduce_K {v : Forest ℤ} {n : ℕ} (hv : v ∈ Kord ℤ n) : reduce k v ∈ Kord k n :=
  ⟨reduce_grade hv.1,reduce_ker hv.2⟩

theorem lift_rows {f : Family ℤ} {g : Family Z2} (hr : ∀ a b c : RTree,
    reduce Z2 (f (rt ℤ a) (rt ℤ b) (rt ℤ c)) = g (rt Z2 a) (rt Z2 b) (rt Z2 c))
    {P : RTree → RTree → RTree → Prop} {v : Forest Z2} (hv : v ∈ familySpan g P) :
    ∃ x ∈ familySpan f P, reduce Z2 x = v := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,hp,rfl⟩ := h
    exact ⟨_,family_mem hp,hr a b c⟩
  | zero => exact ⟨_,Submodule.zero_mem _,map_zero _⟩
  | add _ _ _ _ h g =>
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := g
    exact ⟨_,Submodule.add_mem _ hx hy, map_add _ x y⟩
  | smul r _ _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨_,Submodule.smul_mem _ a hx, by rw [map_smul,Int.cast_smul_eq_zsmul]⟩

theorem lift_J {v : Forest Z2} (hv : v ∈ J Z2) :
    ∃ x ∈ J ℤ, reduce Z2 x = v :=
  lift_rows (f := six) (g := six) (P := fun _ _ _ => True)
    (by intros; rw [reduce_six,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]) hv

theorem lift_K {v : Forest Z2} (hv : U Z2 v = 0) :
    ∃ x, U ℤ x = 0 ∧ reduce Z2 x = v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (ker_le_both (LinearMap.mem_ker.mpr hv))
  obtain ⟨x,hx,rfl⟩ := lift_J ha
  obtain ⟨y,hy,rfl⟩ := lift_rows (f := extra) (g := extra) (P := fun _ _ _ => True)
    (by intros; rw [reduce_extra,reduceRoot_rt,reduceRoot_rt,reduceRoot_rt]) hb
  exact ⟨x+y,by rw [map_add,LinearMap.mem_ker.mp (J_ker hx),LinearMap.mem_ker.mp (L_ker hy),
    zero_add],map_add _ _ _⟩

theorem even_vec {v : Forest ℤ} (h : reduce Z2 v = 0) : ∃ x : Forest ℤ, x+x = v := by
  refine ⟨Finsupp.mapRange (fun a : ℤ => a / 2) (by decide) v,?_⟩
  ext u
  have e : ((v u : ℤ) : Z2) = 0 := DFunLike.congr_fun h u
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e
  rw [Finsupp.add_apply,Finsupp.mapRange_apply,← two_mul]
  exact Int.mul_ediv_cancel' hd

theorem integral_injection {v : Forest ℤ} (hv : U ℤ v = 0) :
    reduce Z2 v ∈ J Z2 ↔ v ∈ J ℤ := by
  refine ⟨fun h => ?_,reduce_J⟩
  obtain ⟨j,hj,h⟩ := lift_J h
  obtain ⟨x,hx⟩ := even_vec (v := v-j) (by rw [map_sub,h,sub_self])
  have he := congrArg (U ℤ) hx
  rw [map_add,map_sub,hv,LinearMap.mem_ker.mp (J_ker hj),sub_zero,← two_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by norm_num)
  have ht := twice_ker hz
  rw [hx] at ht
  simpa only [sub_add_cancel] using (J ℤ).add_mem ht hj

end Six
