module
public import Six.TripleDiff

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Bin

/-! Keep the projected derivative and the forgotten derivative together.
A common predecessor correction will control both components. -/
def testD : A →ₗ[Z2] Table × out :=
  (sem.toLinearMap.prod (trace.comp σ.toLinearMap)).comp D

theorem testD_eq (a : A) : testD a = (sem (D a), trace (σ (D a))) := rfl

theorem test_congr {a b : A} (e : sem a = sem b) : testD a = testD b :=
  Prod.ext (deriv_congr e) (trace_congr e)

theorem test_square (a : A) : testD (a*a) = 0 := by
  rw [testD_eq,D_square,map_zero,map_zero,map_zero]; rfl

theorem test_min (g : A) (i j : ℕ) :
    testD (g*g * (D (u i) * D (u j))) = 0 := by
  have he := Harvest.liftOdd (h := D) der g (u i) (u j) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  change D _ = g*g * minor i j at he
  rw [testD_eq,he, map_mul sem,sem_minor,mul_zero,map_mul σ,map_mul σ,σ_minor,
    Harvest.forgetSquare op_law tr_forget]
  rfl

theorem test_pair (g : A) (i j : ℕ) :
    testD (g*g * (u 0 * D (u i) * D (u j) + D (u 0) * D (u i) * u j)) = 0 := by
  have he := Harvest.liftPair (h := D) der g (u 0) (u i) (u j)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  change D _ = g*g * (u 0 * minor i j + u j * minor 0 i) at he
  rw [testD_eq,he,map_mul sem,map_add sem,map_mul sem,map_mul sem,map_mul sem,sem_minor,sem_minor,
    mul_zero,mul_zero,add_zero,mul_zero,map_mul σ,map_mul σ,map_add σ,map_mul σ,map_mul σ,
    σ_minor,σ_minor,Harvest.forgetPair op_law tr_forget]
  rfl

def headPower (a b : ℕ) := u 0 ^ a * u 1 ^ b
theorem sem_head (a b : ℕ) : sem (headPower a b) = t a b 0 := by
  simp [headPower,t_pow,t_mul,show sem (u 1) = t 0 1 0 from sem_next 0]

theorem test_even (a b c : ℕ) (hv : valid b c) (ha : a%2=0) (hb : b%2=0) :
    testD (liftT a b c) = 0 := by
  by_cases hc : c%2=0
  · let f := liftT (a/2) (b/2) (c/2)
    have ht : valid (b/2) (c/2) := by unfold valid at *;omega
    rw [← test_square f]
    apply test_congr
    rw [sem_liftT _ _ _ hv,map_mul,show sem f = _ from sem_liftT _ _ _ ht,t_mul]
    congr 1 <;> omega
  have hp : 2 ≤ b := by unfold valid at hv; omega
  rw [← test_min (headPower (a/2) (b/2-1)) (c/2) (c/2+1)]
  apply test_congr
  rw [sem_liftT _ _ _ hv,D_u,D_u,map_mul,map_mul,map_mul,sem_head,sem_next,sem_next,t_mul,t_mul,t_mul]
  congr 1 <;> omega

theorem test_mixed (a b c : ℕ) (ha : a%2=0) (hb : b%2=0) (hp : 2 ≤ b) :
    testD (liftT a (b+1) c) = testD (liftT (a+1) b (c+1)) := by
  suffices h : testD (liftT (a+1) b (c+1) + liftT a (b+1) c) = 0 by
    rw [map_add] at h
    exact add_left_cancel (h.trans (add_same _).symm)
  rw [← test_pair (headPower (a/2) (b/2-1)) 0 (c+1)]
  apply test_congr
  rw [map_add,sem_liftT _ _ _ (by unfold valid;omega),sem_liftT _ _ _ (by unfold valid;omega)]
  simp only [D_u,map_mul,map_add,sem_head,sem_first,sem_next,t_mul,
    show sem (u 1) = t 0 1 0 from sem_next 0]
  rw [mul_add,t_mul,t_mul]
  congr 2 <;> omega

theorem test_normal (a b c : ℕ) (hv : valid b c) :
    testD (liftT a b c) = testD (correction (diffT a b c)) := by
  by_cases ha : a%2=1
  · rw [correct_odd _ _ _ hv ha]
  have he : a%2=0 := by omega
  by_cases hb : b%2=0
  · rw [correct_even_even _ _ _ he hb, map_zero, test_even _ _ _ hv he hb]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  by_cases h : b = 0
  · subst b; rw [correct_even_one a c he]
  have hb' : b%2=0 := by omega
  have hp : 2 ≤ b := by omega
  rw [correct_even_odd a b c he hb' hp,test_mixed a b c he hb' hp]

theorem test_correction (x : A) : testD x = testD (correction (sem (D x))) := by
  induction x using MvPolynomial.induction_on' with
  | add _ _ h g => simp only [map_add,← h,← g]
  | monomial m r =>
    obtain ⟨a,b,c,hv,_,hs,_⟩ := mon_table m
    have e := hs.trans (sem_liftT a b c hv).symm
    rw [mon_smul,map_smul,map_smul,map_smul,map_smul,map_smul,
      test_congr e,deriv_congr e,sem_D_liftT _ _ _ hv,test_normal _ _ _ hv]

/-- The reverse inclusion needed for the membership test.
The primitive x itself need not belong to the ideal. -/
theorem trace_intersection {x : A} (h : x ∈ I) (hd : x ∈ DA) : trace (σ x) = 0 := by
  obtain ⟨v,rfl⟩ := hd
  have e := test_correction v
  rw [sem_I h,map_zero,map_zero] at e
  exact congrArg Prod.snd e

theorem sem_correction (x : A) : sem (D x) = sem (D (correction (sem (D x)))) :=
  congrArg Prod.fst (test_correction x)

end Bin
end Six
