module
public import Six.Reduction

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

/-- Every binary cut relation has simultaneous polynomial and tree
representatives. Only here do we use the complete two-family theorem. -/
theorem represent_kernel {v : Forest Z2} (hv : U Z2 v = 0) :
    ∃ a ∈ I, obs v = DA.mkQ a ∧ (J Z2).mkQ v = trace (σ a) := by
  obtain ⟨j,hj,l,hl,rfl⟩ := Submodule.mem_sup.mp (ker_le_both (LinearMap.mem_ker.mpr hv))
  rw [map_add,LinearMap.mem_ker.mp (J_obs hj),zero_add,map_add,
    show (J Z2).mkQ j = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hj,zero_add]
  clear hv
  induction hl using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    exact ⟨_, I.mul_mem_left _ (B_poly _ _).1, obs_extra _ _ _, trace_extra _ _ _⟩
  | zero => exact ⟨0, I.zero_mem, by simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨x,hx,ox,tx⟩ := h
    obtain ⟨y,hy,oy,ty⟩ := g
    exact ⟨x+y,I.add_mem hx hy,by rw [map_add,map_add,ox,oy],
      by rw [map_add,map_add,map_add,tx,ty]⟩
  | smul c _ _ h =>
    obtain ⟨x,hx,ox,tx⟩ := h
    exact ⟨c • x,(I.restrictScalars Z2).smul_mem c hx,by rw [map_smul,map_smul,ox],
      by rw [map_smul,map_smul,map_smul,tx]⟩

theorem realizes_I {a : A} (ha : a ∈ I) : ∃ v, U Z2 v = 0 ∧ obs v = DA.mkQ a := by
  suffices ∀ b, ∃ v, U Z2 v = 0 ∧ obs v = DA.mkQ (b*a) by simpa using this 1
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    intro b
    refine ⟨extra (raw Z2 (u i)) (raw Z2 (u j)) (raw Z2 b), U_extra _ _ _,?_⟩
    rw [obs_extra,rho_raw,rho_raw,rho_raw]; rfl
  | zero => exact fun b => ⟨0,by simp⟩
  | add _ _ _ _ h g =>
    intro b
    obtain ⟨x,hx,ex⟩ := h b
    obtain ⟨y,hy,ey⟩ := g b
    exact ⟨x+y,by rw [map_add,hx,hy,zero_add],by rw [mul_add,map_add,map_add,ex,ey]⟩
  | smul c _ _ h => intro b; rw [smul_eq_mul,← mul_assoc]; exact h _

theorem detects {v : Forest Z2} (hv : U Z2 v = 0) :
    obs v = 0 ↔ v ∈ J Z2 := by
  refine ⟨fun he => ?_, fun h => J_obs h⟩
  obtain ⟨a,ha,ho,ht⟩ := represent_kernel hv
  have hd : a ∈ DA := (Submodule.Quotient.mk_eq_zero _).mp (ho.symm.trans he)
  exact (Submodule.Quotient.mk_eq_zero _).mp (ht.trans (trace_intersection ha hd))

theorem integral_test (v : Forest ℤ) :
    v ∈ J ℤ ↔ U ℤ v = 0 ∧ obs (reduce Z2 v) = 0 := by
  constructor
  · intro h
    exact ⟨J_ker h, J_obs (reduce_J h)⟩
  rintro ⟨h,ho⟩
  exact (integral_injection h).mp ((detects (reduce_ker h)).mp ho)

theorem integral_test_order {n : ℕ} {v : Forest ℤ} (hv : v ∈ grade ℤ n) :
    v ∈ Jord ℤ n ↔ U ℤ v = 0 ∧ obs (reduce Z2 v) = 0 := by
  rw [Jord_eq,Submodule.mem_inf, and_iff_right hv,integral_test]

theorem I_layer {f : A} (hf : f ∈ I) (m : ℕ) : layerP Z2 m f ∈ I := by
  let l := onTable (fun a b c => if a+2*b+c=m then t a b c else 0)
  have hl (p : A) : sem (layerP Z2 m p) = l (sem p) := by
    induction p using MvPolynomial.induction_on' with
    | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
    | monomial d r =>
      obtain ⟨a,b,c,_,hw,hs,_⟩ := mon_table d
      rw [mon_smul,map_smul,map_smul,map_smul,map_smul,hs,layer_eq (w_mon _ _),hw]
      simp only [l,onTable_t]
      split <;> simp [hs]
  rw [← sem_ker,hl,sem_I hf,map_zero]

theorem DA_layer {f : A} (hf : f ∈ DA) (m : ℕ) : layerP Z2 m f ∈ DA := by
  obtain ⟨a,rfl⟩ := hf
  cases m with
  | succ m => rw [layer_D]; exact ⟨_,rfl⟩
  | zero =>
    induction a using MvPolynomial.induction_on' with
    | add _ _ h g => rw [map_add,map_add]; exact DA.add_mem h g
    | monomial d r => rw [layer_eq (D_mono_weight d r),ite_eq_right (Nat.succ_ne_zero _)]; simp

def layerRes (m : ℕ) : Res →ₗ[Z2] Res :=
  DA.mapQ DA (layerP Z2 m) fun _ hx => DA_layer hx m

theorem layerRes_mk (m : ℕ) (f : A) : layerRes m (DA.mkQ f) = DA.mkQ (layerP Z2 m f) := rfl

theorem project_obs (v : Forest Z2) (m : ℕ) :
    obs (project Z2 (m+1) v) = layerRes m (obs v) := by
  induction v using treeVec_ind with
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]
  | basis v =>
    obtain ⟨a,rfl⟩ := forgetT_surj v
    rw [project_basis,order_forgetT,order_eq,← π_rt,obs_π,layerRes_mk,
      layer_eq (rho_weight_tree a)]
    by_cases hm : a.wt = m <;> simp [hm,obs_root]

theorem U_project_zero {k : Type} [CommRing k] {v : Forest k} (hv : U k v = 0) (n : ℕ) :
    U k (project k n v) = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (ker_le_both (LinearMap.mem_ker.mpr hv))
  rw [map_add,map_add,LinearMap.mem_ker.mp (Jord_le (project_J ha n)).2,
    LinearMap.mem_ker.mp (Lord_le (project_L hb n)).2,zero_add]

def It (m : ℕ) : Submodule Z2 A := I.restrictScalars Z2 ⊓ W Z2 m
def defect (m : ℕ) := (It m).map DA.mkQ

theorem defect_image (m : ℕ) (z : Res) :
    z ∈ defect m ↔ ∃ v ∈ Kord ℤ (m+1), obs (reduce Z2 v) = z := by
  constructor
  · rintro ⟨a,⟨hi,hw⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := realizes_I hi
    obtain ⟨v,hv,rfl⟩ := lift_K hx
    refine ⟨project ℤ (m+1) v,⟨⟨_,rfl⟩,U_project_zero hv _⟩,?_⟩
    rw [reduce_proj,project_obs,he,layerRes_mk,layer_eq hw,ite_eq_left rfl]
  rintro ⟨v, hv, rfl⟩
  obtain ⟨a,hi,ho,_⟩ := represent_kernel (reduce_ker hv.2)
  refine ⟨_,⟨I_layer hi m,w_layer m a⟩,?_⟩
  rw [← layerRes_mk,← ho,← project_obs, ← reduce_proj,grade_iff.mp hv.1]

end Bin
end Six
