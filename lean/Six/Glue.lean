module
public import Six.Cut

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

/-! A presentation of a coordinate ideal, valid without division in the base
ring. We use it both for open normal forms and for edge rerooting. -/
open MvPolynomial
variable {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]

def onMon (k : Type) [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
    (f : (ℕ →₀ ℕ) → W) : Mark k →ₗ[k] W :=
  (MvPolynomial.basisMonomials ℕ k).constr k f

@[simp] theorem onMon_apply (f : (ℕ →₀ ℕ) → V) (m : ℕ →₀ ℕ) :
    onMon k f (monomial m 1) = f m := by
  rw [onMon,show monomial m (1 : k) = MvPolynomial.basisMonomials ℕ k m from rfl]
  exact Module.Basis.constr_basis _ _ _ _

theorem mon_smul (m : ℕ →₀ ℕ) (a : k) :
    monomial m a = a • monomial m (1 : k) := by
  rw [smul_monomial,smul_eq_mul,mul_one]

theorem mon_step (m : ℕ →₀ ℕ) (i : ℕ) (a : k) :
    monomial (m + Finsupp.single i 1) a = monomial m a * mark k i := by
  rw [monomial_add_single,pow_one]

theorem common_pred {m n : ℕ →₀ ℕ} {i j : ℕ} (hij : i ≠ j)
    (e : m + Finsupp.single i 1 = n + Finsupp.single j 1) :
    ∃ z, m = z + Finsupp.single j 1 ∧ n = z + Finsupp.single i 1 := by
  have h : Finsupp.single j 1 ≤ m := by
    have h := DFunLike.congr_fun e j
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij.symm,add_zero] at h
    rw [Finsupp.single_le_iff,h]
    exact Nat.le_add_left .. 
  obtain ⟨z,hz⟩ := exists_add_of_le h
  rw [add_comm] at hz
  rw [hz,add_right_comm] at e
  exact ⟨z,hz,(add_right_cancel e).symm⟩

/-- Glue linear rules for monomials divisible by any of the selected variables.
On the remaining monomials the extension takes value zero. -/
theorem glue_linear (P : ℕ → Prop) (g : ℕ → Mark k →ₗ[k] V)
    (ok : ∀ i j, P i → P j → ∀ a, g i (a * mark k j) = g j (a * mark k i)) :
    ∃ u : Mark k →ₗ[k] V, (∀ i, P i → ∀ a, u (a * mark k i) = g i a) ∧
      ∀ m : ℕ →₀ ℕ, (∀ i, P i → m i = 0) → u (monomial m 1) = 0 := by
  let good (m : ℕ →₀ ℕ) := ∃ i, P i ∧ ∃ z, m = z + Finsupp.single i 1
  let φ (m : ℕ →₀ ℕ) : V := if h : good m then
    g h.choose (monomial h.choose_spec.2.choose 1) else 0
  have hφ (i : ℕ) (hi : P i) (d : ℕ →₀ ℕ) :
      φ (d + Finsupp.single i 1) = g i (monomial d 1) := by
    have hg : good (d + Finsupp.single i 1) := ⟨i,hi,d,rfl⟩
    unfold φ
    rw [dite_eq_left hg]
    suffices ∀ j y, P j → d + Finsupp.single i 1 = y + Finsupp.single j 1 →
        g j (monomial y 1) = g i (monomial d 1) from
      this _ _ hg.choose_spec.1 hg.choose_spec.2.choose_spec
    intro j y hj e
    by_cases q : i = j
    · rw [← q] at e ⊢
      rw [add_right_cancel e]
    obtain ⟨z,hd,hz⟩ := common_pred q e
    rw [hz,hd,mon_step,mon_step,ok _ _ hj hi]
  refine ⟨onMon k φ,?_,?_⟩
  · intro i hi a
    induction a using MvPolynomial.induction_on' with
    | add _ _ h l => rw [add_mul,map_add,map_add,h,l]
    | monomial m r =>
      rw [← mon_step,mon_smul,mon_smul m,map_smul,map_smul,onMon_apply,hφ i hi]
  intro m hm
  rw [onMon_apply]
  refine dite_eq_right ?_
  rintro ⟨i,hi,z,hz⟩
  have q := hm i hi
  rw [hz,Finsupp.add_apply,Finsupp.single_eq_same] at q
  omega

end Six
