module
public import Six.SmallIndex

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin
open MvPolynomial

def locked (z : Exps) := ∀ i, z (i+1) ≠ 0 → z i % 2 = 1

theorem coeff_zero_of_locked {z : Exps} (hz : locked z) {a : A} (ha : a ∈ DA) :
    a.coeff z = 0 := by
  obtain ⟨p,rfl⟩ := ha
  induction p using MvPolynomial.induction_on' with
  | add _ _ h g => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h,g,add_zero]
  | monomial m r =>
    rw [coeff_D_mono]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i hi => ?_
    split
    · rename_i he
      have h := hz i (by rw [← he,moved_hit]; omega)
      rw [← he] at h
      have hm := Finsupp.mem_support_iff.mp hi
      simp [moved,unitExp] at h
      apply (parity_zero _).mpr
      omega
    rfl

def leftExp (m : Exps) := m + unitExp 1 + unitExp 3
def rightExp (m : Exps) := m + unitExp 2 + unitExp 2

theorem left_ne_right (m : Exps) : leftExp m ≠ rightExp m := by
  intro e
  have h := DFunLike.congr_fun e 1
  simp [leftExp,rightExp,unitExp] at h

theorem marked_minor (m : Exps) :
    monomial m 1 * minor 0 1 =
      monomial (leftExp m) 1 - monomial (rightExp m) 1 := by
  rw [minor_def,mul_sub,← mul_assoc,← mul_assoc]
  simp only [leftExp,rightExp,mon_step,u]

theorem witness {m : Exps} (h : locked (leftExp m) ∨ locked (rightExp m)) :
    0 < d (mass m + 7) := by
  let a : A := monomial m 1 * minor 0 1
  have ha : a ∈ I := I.mul_mem_left _ (minor_I _ _)
  have hw : a ∈ W Z2 (mass m + 7 - 1) := by
    convert w_mul (w_mon m (1 : Z2)) (minor_weight 0 1) using 2; omega
  have hd : a ∉ DA := by
    intro he
    rcases h with h|h <;>
      have hz := coeff_zero_of_locked h he <;>
      rw [show a = _ from marked_minor m] at hz <;>
      simp [CharTwo.sub_eq_add,coeff_monomial,left_ne_right,(left_ne_right m).symm] at hz
  rw [Nat.pos_iff_ne_zero,d,Ne,Submodule.finrank_eq_zero]
  intro e
  have hz : DA.mkQ a ∈ defect (mass m + 7 - 1) := ⟨a,⟨ha,hw⟩,rfl⟩
  rw [e,Submodule.mem_bot] at hz
  exact hd ((Submodule.Quotient.mk_eq_zero _).mp hz)

def lead (r i : ℕ) : Exps := Finsupp.single 0 (2*r+1) + unitExp i

theorem even_witness (r : ℕ) : locked (rightExp (lead r 1)) := by
  intro i
  rcases i with _|_|_|i
  all_goals simp [rightExp,lead,unitExp]

theorem odd_witness (r : ℕ) : locked (leftExp (lead r 2)) := by
  intro i
  rcases i with _|_|_|_|i
  all_goals simp [leftExp,lead,unitExp]

theorem d_pos (n : ℕ) (hn : 10 ≤ n) : 0 < d n := by
  let r := (n-10)/2
  by_cases he : n%2=0
  · rw [show n=mass (lead r 1)+7 by simp [lead,r];omega]
    exact witness (.inr (even_witness _))
  rw [show n=mass (lead r 2)+7 by simp [lead,r];omega]
  exact witness (.inl (odd_witness _))

theorem d_vanish_iff (n : ℕ) (hn : 1 ≤ n) : d n = 0 ↔ n ≤ 9 :=
  ⟨fun h => by by_contra! he; exact (d_pos n he).ne' h,d_small n hn⟩

end Bin
end Six
