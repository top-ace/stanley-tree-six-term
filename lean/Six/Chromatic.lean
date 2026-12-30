module
public import Six.GraphCut
public import StanleyM3.NW.Ordinary

@[expose] public section
/-! Proper colorings and linear kernels in the ordinary countable alphabet. -/
noncomputable section
open StanleyM3 StanleyM3.Cuts StanleyM3.NW SimpleGraph
open scoped Classical

namespace Six

def rep (u : Tree) : SimpleGraph (Fin u.order) :=
  (realizes_all _ ⟨u,rfl⟩).choose

theorem repTree (u : Tree) : (rep u).IsTree :=
  (realizes_all _ ⟨u,rfl⟩).choose_spec.choose

@[simp] theorem rep_spec (u : Tree) : ofGraph (repTree u) = u :=
  (realizes_all _ ⟨u,rfl⟩).choose_spec.choose_spec

theorem rep_iso {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsTree) :
    Nonempty (rep (ofGraph hg) ≃g G) :=
  (ofGraph_eq_iff (repTree _) hg).mp (rep_spec _)

theorem cut_rep (u : Tree) (k : Type) [CommRing k] : cut k u = graphCut k (rep u) := by
  simpa using (cut_ofGraph (k := k) (repTree u))

def chrom : Forest ℚ →ₗ[ℚ] MvPowerSeries ℕ+ ℚ :=
  onTree ℚ (fun u => ordinaryX (rep u))

@[simp] theorem chrom_basis (u : Tree) :
    chrom (basisT ℚ u) = ordinaryX (rep u) := onTree_basis ..

theorem chrom_ofGraph {V : Type} [Fintype V] {G : SimpleGraph V} (hg : G.IsTree) :
    chrom (basisT ℚ (ofGraph hg)) = ordinaryX G := by
  obtain ⟨e⟩ := rep_iso hg
  rw [chrom_basis,ordinaryX_eq_of_iso e]

def transform (m : ℕ) : Mark ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  (powerSums m).comp (twist.comp (MvPolynomial.rename Nat.succ))

theorem transform_cut (u : Tree) (m : ℕ) :
    transform m (cut ℚ u) = NW.X (rep u) m := by
  rw [cut_rep, transform, AlgHom.comp_apply,AlgHom.comp_apply,up_graphCut,
    X_eq_powerSums (repTree _).isAcyclic]

theorem palette_linear (v : Forest ℚ) {m : ℕ} (f : Fin m ↪ ℕ+) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain f d) (chrom v) =
      (transform m (U ℚ v)).coeff d := by
  induction v using treeVec_ind with
  | basis u => rw [chrom_basis, U_basis, transform_cut, ordinaryX_palette]
  | add _ _ i j => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, i, j]
  | smul _ _ i => simp only [map_smul, MvPolynomial.coeff_smul, i]

theorem transform_inj {a b : Mark ℚ} (e : ∀ m, transform m a = transform m b) :
    a = b := by
  have h : twist (MvPolynomial.rename Nat.succ a) =
      twist (MvPolynomial.rename Nat.succ b) := powerSums_injective e
  apply MvPolynomial.rename_injective Nat.succ Nat.succ_injective
  rw [← twist_twice (MvPolynomial.rename Nat.succ a), h, twist_twice]

/-- Equality for arbitrary finite rational linear combinations, with no common-order hypothesis. -/
theorem chrom_eq_iff (a b : Forest ℚ) : chrom a = chrom b ↔ U ℚ a = U ℚ b := by
  constructor
  · intro e
    apply transform_inj
    intro m
    ext d
    rw [← palette_linear a (palette m), ← palette_linear b (palette m), e]
  intro e
  apply MvPowerSeries.ext
  intro d
  obtain ⟨m,f,d',rfl⟩ := finite_palette d
  rw [palette_linear,palette_linear,e]

theorem chrom_zero_iff (v : Forest ℚ) : chrom v = 0 ↔ U ℚ v = 0 := by
  simpa using chrom_eq_iff v 0

theorem chrom_ker : LinearMap.ker chrom = LinearMap.ker (U ℚ) := by
  ext v
  exact chrom_zero_iff v

def reduce (k : Type) [CommRing k] : Forest ℤ →ₗ[ℤ] Forest k :=
  (Finsupp.mapRange.addMonoidHom (Int.castRingHom k).toAddMonoidHom).toIntLinearMap

@[simp] theorem reduce_basis (k : Type) [CommRing k] (u : Tree) :
    reduce k (basisT ℤ u) = basisT k u := by
  simp [reduce,basisT]

theorem reduce_U (k : Type) [CommRing k] (v : Forest ℤ) :
    U k (reduce k v) = MvPolynomial.map (Int.castRingHom k) (U ℤ v) := by
  induction v using treeVec_ind with
  | basis u => rw [reduce_basis,U_basis,U_basis,map_cut]
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | smul r _ a => rw [map_smul,map_zsmul,map_smul,map_zsmul,a]

theorem integral_chrom_zero_iff (v : Forest ℤ) :
    chrom (reduce ℚ v) = 0 ↔ U ℤ v = 0 := by
  rw [chrom_zero_iff,reduce_U]
  exact (map_eq_zero_iff _ (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective))

end Six
