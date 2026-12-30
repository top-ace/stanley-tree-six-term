module
public import Six.Review.Change

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review
open Six.Bin Six.Change

def probes (n : ℕ) : Poly →ₗ[ZMod 2] (Index n → ZMod 2) := (probe n).comp DA.mkQ

theorem annihilate (n : ℕ) (x : Poly) : probes n (derivative x) = 0 := by
  have h : DA.mkQ (derivative x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  rw [probes,LinearMap.comp_apply,h,map_zero]

variable {n : ℕ} (hn : 1 ≤ n) {k : Type} [CommRing k]

def testMap (hn : 1 ≤ n) (k : Type) [CommRing k] : Vec k →ₗ[k] (Index n → Two k) :=
  (residues hn k).comp (vec k).symm.toLinearMap

theorem testMap_vec (x : Forest k) : testMap hn k (vec k x) = residues hn k x := by
  change residues hn k ((vec k).symm (vec k x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem testMap_basis {x : Label} {a : Key} (ha : name a = some x)
    {b : Key → Poly} (hb : rules b) (i : Index n) :
    testMap hn k (Finsupp.single x 1) i = bit k (probes n (b a) i) := by
  obtain ⟨y,rfl,rfl⟩ := legal ha
  rw [← vec_basis,testMap_vec,residues,onTree_basis,rules_code hb]
  have e : bits hn (basisT ℤ (forgetT y)) = probe n (DA.mkQ (value bud y)) := by
    change probe n (obs (reduce Z2 (basisT ℤ (forgetT y)))) = _
    rw [reduce_basis,obs_root]
  rw [e]
  rfl

theorem testMap_sum (v : Vec k) (b : Key → Poly) (f : Label → Key)
    (hb : rules b) (hf : ∀ x ∈ v.support, name (f x) = some x) (i : Index n) :
    testMap hn k v i = ∑ x ∈ v.support,
      if probes n (b (f x)) i = 0 then 0 else modTwo k (v x) := by
  have e : v = ∑ x ∈ v.support, v x • Finsupp.single x (1:k) := by
    simpa [Finsupp.sum,Finsupp.smul_single] using (Finsupp.sum_single v).symm
  conv_lhs => rw [e]
  rw [map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul,Pi.smul_apply,testMap_basis hn (hf x hx) hb]
  generalize probes n (b (f x)) i = a
  have h : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
  rcases h with rfl | rfl
  · simp
  simp [Algebra.smul_def,modTwo]

theorem testMap_criterion (v : Vec k) (hv : v ∈ space k n) :
    v ∈ rows k n ↔ cuts k v = 0 ∧ testMap hn k v = 0 := by
  obtain ⟨x,rfl⟩ := (vec k).surjective v
  rw [← rows_eq,mem_vec,cuts_vec,testMap_vec]
  refine ⟨fun h => ⟨(Jord_le h).2,residues_kill hn h⟩,?_⟩
  rintro ⟨e,h⟩
  exact (ker_residues hn (v:=x) ⟨mem_space.mp hv,e⟩).mp h

theorem testMap_onto (q : Index n → Two k) :
    ∃ v ∈ kernel k n, testMap hn k v = q := by
  obtain ⟨x,hx⟩ := restricted_onto hn k q
  exact ⟨vec k x.val,by rw [← kernel_eq,mem_vec]; exact x.property,
    (testMap_vec hn x.val).trans hx⟩

/-- A single choice of binary tests works after every coefficient change.
The tree coefficients are read in the residue ring. -/
theorem public_probes (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : Poly →ₗ[ZMod 2] (Fin (signedD n).toNat → ZMod 2),
    (∀ p, L (derivative p) = 0) ∧
    ∀ (k : Type) [CommRing k],
      let q := Ideal.Quotient.mk (Ideal.span ({(2:k)} : Set k))
      ∃ t : Vec k →ₗ[k] (Fin (signedD n).toNat → k ⧸ Ideal.span ({(2:k)} : Set k)),
        (∀ (v : Vec k) (b : Key → Poly) (f : Label → Key), rules b →
          (∀ x ∈ v.support, name (f x) = some x) →
          ∀ i, t v i = ∑ x ∈ v.support, if L (b (f x)) i = 0 then 0 else q (v x)) ∧
        (∀ v ∈ space k n, v ∈ rows k n ↔ cuts k v = 0 ∧ t v = 0) ∧
        (∀ y, ∃ v ∈ kernel k n, t v = y) := by
  rw [signed_eq n hn,Int.toNat_natCast]
  refine ⟨probes n,annihilate n,?_⟩
  intro k _
  exact ⟨testMap hn k,testMap_sum hn,testMap_criterion hn,testMap_onto hn⟩

/-- A lower bound without requiring the tests to be zero on all six-term rows. -/
theorem public_lower (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (t : kernel ℤ n →+ (Fin r → ZMod 2))
    (ht : ∀ v : kernel ℤ n, t v = 0 → v.val ∈ rows ℤ n) :
    (signedD n).toNat ≤ r := by
  obtain ⟨_,⟨e⟩,_⟩ := public_index n hn
  choose a ha using fun y => (subSix n).mkQ_surjective (e.symm y)
  let f := fun y => t (a y)
  have hf : Function.Injective f := by
    intro x y h
    apply e.symm.injective
    rw [← ha,← ha,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (a x - a y).val ∈ rows ℤ n
    apply ht (a x - a y)
    rw [map_sub,sub_eq_zero]
    exact h
  have H := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at H
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp H

end Six.Review
