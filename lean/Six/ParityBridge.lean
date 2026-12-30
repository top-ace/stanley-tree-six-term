module
public import Six.ParityFibres
public import Six.TripleDiff

@[expose] public section
noncomputable section
open scoped Classical

namespace Six.Bin

/-! Link the coefficient classification of Lemma 3.5 to the actual Hankel
quotient. The rank proof can also proceed directly by elimination. -/
namespace CoefficientTable

def encode (z : Z2) := decide (z = 1)

theorem bit_cases : ∀ z : Z2, z = 0 ∨ z = 1 := by decide

theorem encode_plus : ∀ z w : Z2, encode (z+w) = xor (encode z) (encode w) := by decide

def coeffs (x : Table) : Harvest.Parity.Table := fun i j k => encode (x.coeff (i,j,k))

@[simp] theorem coeffs_zero (i j k : ℕ) : coeffs 0 i j k = false := rfl

theorem coeffs_add (x y : Table) (i j k : ℕ) :
    coeffs (x+y) i j k = xor (coeffs x i j k) (coeffs y i j k) := by
  unfold coeffs
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,encode_plus]

theorem coeffs_t (a b c i j k : ℕ) :
    coeffs (t a b c) i j k = decide (a=i ∧ b=j ∧ c=k) := by
  simp only [coeffs,t,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Prod.mk.injEq]
  split <;> simp_all [encode]

theorem all_zero (x : Table) :
    (∀ i j k, coeffs x i j k = false) ↔ x = 0 := by
  refine ⟨fun h => ?_,by rintro rfl; exact coeffs_zero⟩
  ext ⟨i,j,k⟩
  have he := h i j k
  simp only [coeffs,encode,decide_eq_false_iff_not] at he
  exact (bit_cases (x.coeff (i,j,k))).resolve_right he

theorem diff_terms (a b c i j k : ℕ) :
    coeffs (diffT a b c) i j k = Harvest.Parity.diff (coeffs (t a b c)) i j k := by
  rw [diffT,coeffs_add,Harvest.Parity.diff]
  congr 1
  · unfold Harvest.Parity.fromS
    apply (by decide : ∀ a b : Bool, (a=true ↔ b=true) → a=b)
    split_ifs <;> simp [coeffs_t] <;> omega
  · unfold Harvest.Parity.fromX
    apply (by decide : ∀ a b : Bool, (a=true ↔ b=true) → a=b)
    split_ifs <;> simp [coeffs_t] <;> omega

theorem diff_sum (x y : Table) (i j k : ℕ) :
    Harvest.Parity.diff (coeffs (x+y)) i j k =
    xor (Harvest.Parity.diff (coeffs x) i j k) (Harvest.Parity.diff (coeffs y) i j k) := by
  unfold Harvest.Parity.diff Harvest.Parity.fromS Harvest.Parity.fromX
  have e : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
  split_ifs
  · rw [coeffs_add,coeffs_add];exact e _ _ _ _
  all_goals simp [coeffs_add]

theorem admissible (p : A) : Harvest.Parity.Admissible (coeffs (sem p)) := by
  intro i k
  induction p using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,coeffs_add,h,g]; rfl
  | monomial m r =>
    obtain ⟨a,b,c,hv,_,he,_⟩ := mon_table m
    rcases bit_cases r with rfl|rfl
    · simp
    rw [he,coeffs_t]
    simp only [decide_eq_false_iff_not]
    unfold valid at hv
    omega

theorem differentiate (p : A) :
    coeffs (sem (D p)) = Harvest.Parity.diff (coeffs (sem p)) := by
  funext i j k
  induction p using MvPolynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,map_add,coeffs_add,diff_sum,h,g]
  | monomial m r =>
    obtain ⟨a,b,c,hv,_,he,_⟩ := mon_table m
    rcases bit_cases r with rfl|rfl
    · simp [Harvest.Parity.diff,Harvest.Parity.fromS,Harvest.Parity.fromX]
    have hs := deriv_congr (he.trans (sem_liftT a b c hv).symm)
    rw [he,hs,sem_D_liftT a b c hv,diff_terms]

theorem closed_sem (p : A) :
    D p ∈ I ↔ Harvest.Parity.Closed (coeffs (sem p)) := by
  rw [← sem_ker,← all_zero,differentiate]
  rfl

/-- The two families from Lemma 3.5 describe exactly the kernel after
applying the semigroup realization to the polynomial derivation. -/
theorem normal_iff (p : A) :
    D p ∈ I ↔ Harvest.Parity.Normal (coeffs (sem p)) :=
  (closed_sem p).trans (Harvest.Parity.classify (admissible p))

theorem recover_coefficients (p : A) (hp : D p ∈ I) :
    let f := coeffs (sem p)
    Harvest.Parity.fill f (fun a b c => f (a+1) b (c+1)) = f :=
  Harvest.Parity.reconstruction (admissible p) ((closed_sem p).mp hp)

theorem homogeneous {p : A} {m : ℕ} (h : p ∈ W Z2 m) :
    Harvest.Parity.Degree (coeffs (sem p)) m := by
  refine w_ind (P := fun x => Harvest.Parity.Degree (coeffs (sem x)) m) h ?_ ?_ ?_
  · intro i j k hh
    simp at hh
  · intro x y _ _ hx hy i j k hh
    rw [map_add,coeffs_add] at hh
    by_cases e : coeffs (sem x) i j k = true
    · exact hx i j k e
    exact hy i j k (by simpa [Bool.eq_false_iff.mpr e] using hh)
  intro d r hd i j k hh
  obtain ⟨a,b,c,_,hw,he,_⟩ := mon_table d
  rcases bit_cases r with rfl|rfl
  · simp at hh
  rw [he,coeffs_t,decide_eq_true_eq] at hh
  omega

theorem coeffs_injective : Function.Injective coeffs := by
  intro x y he
  ext ⟨i,j,k⟩
  have h := congrFun (congrFun (congrFun he i) j) k
  exact (by decide : ∀ u v : Z2, encode u = encode v → u = v) _ _ h

/-- A residue in ker D̄ is determined by exactly the slots in the two
families. Comparison on these slots is a test for equality modulo I. -/
theorem compare {p q : A} (hp : D p ∈ I) (hq : D q ∈ I) :
    p-q ∈ I ↔
    (∀ a b c, a%2=0 → b%2=0 → valid b c →
      coeffs (sem p) a b c = coeffs (sem q) a b c) ∧
    (∀ a b c, a%2=0 → b%2=0 → 2≤b →
      coeffs (sem p) (a+1) b (c+1) = coeffs (sem q) (a+1) b (c+1)) := by
  rw [← sem_diff]
  refine ⟨by intro he; rw [he]; simp,?_⟩
  rintro ⟨h,g⟩
  exact coeffs_injective (Harvest.Parity.representatives (admissible p) (admissible q)
    ((closed_sem p).mp hp) ((closed_sem q).mp hq) h g)

end CoefficientTable
end Six.Bin
