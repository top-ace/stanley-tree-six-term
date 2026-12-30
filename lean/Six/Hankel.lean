module
public import Six.Defect

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

/-! The two-row minors and compatibility on their whole ideal. -/
def minor (i j : ℕ) : A := Harvest.B D (u i) (u j)
def I : Ideal A := Ideal.span (Set.range (fun p : ℕ × ℕ => minor p.1 p.2))

theorem minor_def (i j : ℕ) : minor i j =
    u (i+1) * u (j+2) - u (j+1) * u (i+2) := by simp [minor,Harvest.B]

theorem minor_I (i j : ℕ) : minor i j ∈ I := Ideal.subset_span ⟨(i,j),rfl⟩

theorem minor_ord : I = Ideal.span {v | ∃ i j, i < j ∧ minor i j = v} := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact Ideal.subset_span ⟨i,j,h,rfl⟩
    · change minor i i ∈ _
      rw [minor_def,sub_self]; exact Submodule.zero_mem _
    exact Ideal.subset_span ⟨j,i,h,B_swap D _ _⟩
  rintro _ ⟨i,j,_,rfl⟩
  exact minor_I i j

theorem minor_weight (i j : ℕ) : minor i j ∈ W Z2 (i+j+5) := by
  rw [minor_def]
  apply Submodule.sub_mem
  · convert w_mul (w_var (k := Z2) (i+1)) (w_var (j+2)) using 2; omega
  convert w_mul (w_var (k := Z2) (j+1)) (w_var (i+2)) using 2; omega

theorem σ_minor (i j : ℕ) :
    σ (minor i j) = Harvest.B op (σ (u i)) (σ (u j)) := by
  simp only [minor_def,Harvest.B,map_sub,map_mul,σ_u]

theorem B_add_A (a b c : A) :
    Harvest.B D (a+b) c = Harvest.B D a c + Harvest.B D b c := by
  simp only [Harvest.B,map_add]; ring

/-- Induction in one argument of the biderivation. -/
theorem by_vars (b : A) (hb : ∀ i, Harvest.B D (u i) b ∈ I ∧
    σ (Harvest.B D (u i) b) = Harvest.B op (σ (u i)) (σ b)) (a : A) :
    Harvest.B D a b ∈ I ∧ σ (Harvest.B D a b) = Harvest.B op (σ a) (σ b) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp [Harvest.B,MvPolynomial.C_eq_smul_one,op]
  | add x y hx hy =>
    rw [B_add_A,map_add,map_add,B_add,hx.2,hy.2]
    exact ⟨I.add_mem hx.1 hy.1,rfl⟩
  | mul_X a i h =>
    obtain ⟨hm,he⟩ := hb i
    change Harvest.B D (a*u i) b ∈ I ∧ _ = _
    rw [Harvest.biderivation D_six,map_add,map_mul,map_mul,
      map_mul,Harvest.biderivation op_law,h.2,he]
    exact ⟨I.add_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ h.1),rfl⟩

theorem B_poly (a b : A) : Harvest.B D a b ∈ I ∧
    σ (Harvest.B D a b) = Harvest.B op (σ a) (σ b) := by
  apply by_vars
  intro i
  rw [B_swap D,B_swap op]
  exact by_vars (u i) (fun j => ⟨minor_I j i,σ_minor j i⟩) b

theorem trace_extra (a b c : Root Z2) :
    (J Z2).mkQ (extra a b c) = trace (σ (rho c * Harvest.B D (rho a) (rho b))) := by
  rw [extra,← τ_q, reduce_extra, map_mul σ, (B_poly _ _).2]

theorem op_σ_mul (p : A) {a : A} (ha : a ∈ I) :
    op (σ p * σ a) = σ (D p) * σ a + σ p * op (σ a) := by
  induction ha using Submodule.span_induction generalizing p with
  | mem _ h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    rw [σ_minor, Harvest.hOnIdealGenerator op_law, Harvest.hOnB op_law]
    have he := N_kill (σ_error p) (σ (u i)) (σ (u j))
    rw [sub_mul,sub_eq_zero] at he
    rw [he]
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,mul_add,map_add,h,g,map_add,mul_add,mul_add]; ring
  | smul q a _ h =>
    rw [smul_eq_mul,map_mul σ,← mul_assoc,← map_mul σ,h,h q,prodD,map_add,map_mul σ,map_mul σ,map_mul σ]
    ring

theorem D_ideal {a : A} (ha : a ∈ I) : D a ∈ I ∧ op (σ a) = σ (D a) := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    have ed : D (minor i j) = minor (i+1) j + minor i (j+1) := by
      rw [minor,Harvest.hOnB D_six,D_u,D_u]; rfl
    rw [ed,σ_minor,Harvest.hOnB op_law,map_add,σ_minor,σ_minor,σ_u,σ_u]
    exact ⟨I.add_mem (minor_I _ _) (minor_I _ _),rfl⟩
  | zero => simp
  | add _ _ _ _ h g =>
    rw [map_add,map_add,map_add,map_add,h.2,g.2]; exact ⟨I.add_mem h.1 g.1,rfl⟩
  | smul q a ha h =>
    rw [smul_eq_mul,prodD,map_mul,op_σ_mul q ha,h.2,map_add,map_mul,map_mul]
    exact ⟨I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ h.1),rfl⟩

theorem trace_DI {a : A} (ha : a ∈ I) : trace (σ (D a)) = 0 := by
  rw [← (D_ideal ha).2]
  exact τ_hop _ _

end Bin
end Six
