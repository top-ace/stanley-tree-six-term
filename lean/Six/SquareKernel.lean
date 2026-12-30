module
public import Six.Membership

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open MvPolynomial
/-! A leading term proof of the square-kernel lemma. Choose the greatest
index with an odd multiplicity anywhere in the support. Moving that part
creates a new odd multiplicity one step higher, with unique predecessor. -/

def moved (m : Exps) (i : ℕ) := m - unitExp i + unitExp (i+1)

theorem moved_inj {m n : Exps} {i : ℕ} (hm : i ∈ m.support) (hn : i ∈ n.support)
    (h : moved m i = moved n i) : m = n := by
  have he : m - unitExp i = n - unitExp i := add_right_cancel h
  have em : unitExp i ≤ m := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
  have en : unitExp i ≤ n := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn))
  exact (tsub_add_cancel_of_le em).symm.trans ((congrArg (· + unitExp i) he).trans
    (tsub_add_cancel_of_le en))

theorem moved_hit (m : Exps) (i : ℕ) : moved m i (i+1) = m (i+1) + 1 := by
  simp [moved,unitExp]

theorem moved_lower (m : Exps) {i j : ℕ} (h : j < i) :
    moved m j (i+1) = m (i+1) := by
  simp [moved,unitExp,Finsupp.single_eq_of_ne (show i+1≠j by omega),
    Finsupp.single_eq_of_ne (show i+1≠j+1 by omega)]

theorem coeff_D_mono (m z : Exps) (a : Z2) :
    (D (monomial m a)).coeff z =
    a * ∑ j ∈ m.support, if moved m j = z then (m j : Z2) else 0 := by
  rw [D_mono,coeff_smul,smul_eq_mul,coeff_sum]
  apply congrArg (a * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mon_step,coeff_monomial]; rfl

theorem parity_zero (a : ℕ) : (a : Z2) = 0 ↔ a%2 = 0 := by
  rw [← ZMod.val_eq_zero,ZMod.val_natCast]

theorem only_even {p : A} (hp : D p = 0) {m : Exps} (hm : m ∈ p.support) (i : ℕ) :
    (m i : Z2) = 0 := by
  by_contra hi
  let S := p.support.biUnion fun n => n.support.filter (fun j => (n j : Z2) ≠ 0)
  have hit (n : Exps) (hn : n ∈ p.support) (j : ℕ) (hj : (n j : Z2) ≠ 0) : j ∈ S := by
    refine Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_filter.mpr ⟨?_,hj⟩⟩
    exact Finsupp.mem_support_iff.mpr (fun h => hj (by rw [h,Nat.cast_zero]))
  have hs : S.Nonempty := ⟨i,hit _ hm _ hi⟩
  let r := S.max' hs
  obtain ⟨d,hd,hr⟩ := Finset.mem_biUnion.mp (show r ∈ S from Finset.max'_mem S hs)
  obtain ⟨hrd,hrv⟩ := Finset.mem_filter.mp hr
  have bound (n : Exps) (hn : n ∈ p.support) (j : ℕ) (hj : (n j : Z2) ≠ 0) : j ≤ r :=
    Finset.le_max' _ _ (hit _ hn j hj)
  have even (n : Exps) (hn : n ∈ p.support) : n (r+1)%2 = 0 := by
    apply (parity_zero _).mp
    by_contra h
    have := bound n hn (r+1) h
    omega
  have unique (n : Exps) (hn : n ∈ p.support) (j : ℕ) (hj : j ∈ n.support)
      (hc : (n j : Z2) ≠ 0) (e : moved n j = moved d r) : j = r ∧ n = d := by
    have hle := bound n hn _ hc
    rcases hle.eq_or_lt with rfl|hlt
    · exact ⟨rfl,moved_inj hj hrd e⟩
    have he := DFunLike.congr_fun e (r+1)
    rw [moved_lower n hlt,moved_hit] at he
    have := even n hn
    have := even d hd
    omega
  have e := congrArg (fun q : A => q.coeff (moved d r)) hp
  change (D p).coeff (moved d r) = 0 at e
  conv_lhs at e => rw [p.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single_of_mem d hd] at e
  · rw [coeff_D_mono,Finset.sum_eq_single_of_mem r hrd] at e
    · rw [ite_eq_left rfl] at e
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hd) hrv e
    intro j hj hjr
    split
    · by_contra h
      exact hjr (unique d hd j hj h ‹_›).1
    rfl
  intro n hn hnd
  rw [coeff_D_mono]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun j hj => ?_
  split
  · by_contra h
    exact hnd (unique n hn j hj h ‹_›).2
  rfl

def sq : A →ₗ[Z2] A where
  toFun p := p*p
  map_add' x y := by simpa only [pow_two] using CharTwo.add_sq x y
  map_smul' a x := by
    have h : a*a = a := (show ∀ b : Z2, b*b = b by decide) a
    change a • x * a • x = a • (x*x)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,h]

theorem sq_inj : Function.Injective sq := by
  intro a b e
  have h : sq (a-b) = 0 := by rw [map_sub,e,sub_self]
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

theorem sq_mono (m : Exps) (a : Z2) :
    sq (monomial m a) = monomial (m+m) a := by
  change monomial m a * monomial m a = _
  rw [monomial_mul_monomial,(show ∀ b : Z2, b*b = b by decide) a]

theorem even_exp {p : A} (hp : D p = 0) {m : Exps} (hm : m ∈ p.support) :
    ∃ z : Exps, m = z+z := by
  refine ⟨Finsupp.mapRange (fun n : ℕ => n/2) rfl m,?_⟩
  ext i
  rw [Finsupp.add_apply,Finsupp.mapRange_apply]
  have := (parity_zero _).mp (only_even hp hm i)
  omega

theorem D_kernel (p : A) : D p = 0 ↔ ∃ a, p = a*a := by
  refine ⟨fun h => ?_, by rintro ⟨a,rfl⟩; exact D_square a⟩
  have hm : p ∈ LinearMap.range sq := by
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hs => ?_
    obtain ⟨z,hz⟩ := even_exp h hs
    exact ⟨monomial z _,by rw [sq_mono,hz]⟩
  obtain ⟨a,rfl⟩ := hm
  exact ⟨a,rfl⟩

end Bin
end Six
