module
public import Six.Slots

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open Module

theorem residual_weight {m : ℕ} {p : A} (hp : p ∈ W Z2 (m+1)) :
    residual p ∈ survivorSpan m := by
  refine w_ind (P := fun p => residual p ∈ survivorSpan m) hp (by simp) ?_ ?_
  · intro a b _ _ h g; rw [map_add]; exact Submodule.add_mem _ h g
  intro d r hw
  obtain ⟨a,b,c,hv,he,hs,_⟩ := mon_table d
  rw [mon_smul,map_smul]
  apply Submodule.smul_mem
  change reducedT (sem _) ∈ _
  rw [hs]
  exact reducedT_mem hv (he.symm.trans hw)

theorem residual_span (m : ℕ) :
    (resPart (m+1)).map quotientResidual = survivorSpan m := by
  apply le_antisymm
  · rintro _ ⟨_,⟨a,h,rfl⟩,rfl⟩
    exact residual_weight h
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  suffices ∃ a b c, valid b c ∧ a+2*b+c = m+1 ∧
      survivor m s = t a b c ∧ reducedT (t a b c) = t a b c by
    obtain ⟨a,b,c,hv,hw,e,hr⟩ := this
    have h := liftT_weight a b c hv
    rw [hw] at h
    refine ⟨DA.mkQ (liftT a b c), ⟨_,h,rfl⟩, ?_⟩
    change reducedT (sem (liftT a b c)) = _
    rw [sem_liftT _ _ _ hv,hr,e]
  rcases s with _|⟨i,j⟩
  · exact ⟨m+1,0,0,fun _ => rfl,by omega,survivor_none m,reducedT_pure _⟩
  exact ⟨_,_,_,by unfold valid;omega,by omega,survivor_some m i j,reducedT_odd (by omega)⟩

theorem residual_zero_iff (a : A) :
    residual a = 0 ↔ ∃ p ∈ I, DA.mkQ p = DA.mkQ a := by
  constructor
  · intro h
    let b := correction (sem a)
    refine ⟨a - D b,(sem_diff.mp (sub_eq_zero.mp h)),?_⟩
    rw [map_sub,show DA.mkQ (D b) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩, sub_zero]
  rintro ⟨p,hp,e⟩
  rw [← quotientResidual_mk,← e,quotientResidual_mk,residual_apply,sem_I hp]
  simp

theorem residual_kernel (m : ℕ) :
    resPart m ⊓ LinearMap.ker quotientResidual = defect m := by
  apply le_antisymm
  · rintro _ ⟨⟨a,ha,rfl⟩,hr⟩
    obtain ⟨p,hp,he⟩ := (residual_zero_iff a).mp (LinearMap.mem_ker.mp hr)
    refine ⟨_,⟨I_layer hp m,w_layer m p⟩,?_⟩
    rw [← layerRes_mk,he,layerRes_mk,layer_eq ha,ite_eq_left rfl]
  rintro _ ⟨a,⟨hi,hw⟩,rfl⟩
  exact ⟨⟨a,hw,rfl⟩,(residual_zero_iff a).mpr ⟨a,hi,rfl⟩⟩

def d (n : ℕ) := finrank Z2 (defect (n-1))

theorem rank_diff (m : ℕ) :
    1 + (m/2+1).choose 2 + d (m+2) = finrank Z2 (resPart (m+1)) := by
  have h := rank_on (resPart (m+1)) quotientResidual
  rw [residual_span,survivor_rank,residual_kernel] at h
  exact h

theorem index_natural (m : ℕ) :
    d (m+2) + partitionNo m + 1 + (m/2+1).choose 2 = partitionNo (m+1) + halfP m := by
  rw [← rank_res,← rank_diff]
  omega

/-- The signed form uses the guarded half-argument and floors only the
binomial parameter. -/
theorem index_formula (n : ℕ) (hn : 2 ≤ n) :
    (d n : ℤ) = (partitionNo (n-1) : ℤ) - partitionNo (n-2) +
    (if (n-2)%2 = 0 then (partitionNo ((n-2)/2) : ℤ) else 0) -
      1 - ((n/2).choose 2 : ℤ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m,show (m+2)/2=m/2+1 by omega,
    show m+2-1=m+1 by omega,show m+2-2=m by omega]
  have h := index_natural m
  unfold halfP at h
  split <;> split at h <;> omega

def elementary (n : ℕ) (hn : 1 ≤ n) :
    LatticeQuot n ≃+ (Fin (d n) → Z2) := by
  cases n with
  | zero => omega
  | succ m =>
    exact (defectEquiv m).toAddEquiv.trans (Module.finBasis Z2 (defect m)).equivFun.toAddEquiv

theorem index_card (n : ℕ) (hn : 1 ≤ n) : Nat.card (LatticeQuot n) = 2 ^ d n := by
  rw [Nat.card_congr (elementary n hn).toEquiv,Nat.card_fun,Nat.card_fin]
  simp [Z2,Nat.card_eq_fintype_card,ZMod.card]

end Bin
end Six
