module
public import Six.MoveSpaces

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree

def projected (n k : ℕ) : Submodule ℚ V :=
  (Jord ℚ n).map ((project ℚ k).comp S)

theorem power_project (j k : ℕ) {a b c : RTree} (ha : 0 < a.wt) (hb : 0 < b.wt)
    (hc : 0 < c.wt) :
    project ℚ k ((P^j) move (point a) (point b) (point c)) =
      if trWeight a b c+j+2=k then (P^j) move (point a) (point b) (point c) else 0 :=
  project_grade (slides_grade _ (powers_slide j ha hb hc)) k

theorem span_rule {j k p q r : ℕ} {B : Submodule ℚ V} {a b c : A}
    (ha : a ∈ bound p) (hb : b ∈ bound q) (hc : c ∈ bound r)
    (h : ∀ x y z : RTree, 0 < x.wt → 0 < y.wt → 0 < z.wt →
      trWeight x y z ≤ p+q+r → trWeight x y z+j+2=k →
      (P^j) move (point x) (point y) (point z) ∈ B) :
    project ℚ k ((P^j) move a b c) ∈ B := by
  refine tri_on_span (tri_power move_tri j) k ?_ ha hb hc
  intro x y z hx px hy py hz pz
  rw [power_project _ _ hx hy hz]
  split
  · exact h x y z hx hy hz (by unfold trWeight;omega) ‹_›
  exact B.zero_mem

theorem vanish {j k p q r : ℕ} {a b c : A}
    (ha : a ∈ bound p) (hb : b ∈ bound q) (hc : c ∈ bound r) (h : p+q+r+j+2 < k) :
    project ℚ k ((P^j) move a b c) = 0 := by
  apply (Submodule.mem_bot ℚ).mp
  exact span_rule ha hb hc (by intro x y z _ _ _ _ _;omega)

theorem diagonal {j k : ℕ} {a b c : RTree}
    (ha : 0 < a.wt) (hb : 0 < b.wt) (hc : 0 < c.wt) (hw : trWeight a b c+j+2=k) :
    project ℚ k ((P^j) move (E (point a)) (E (point b)) (E (point c))) =
      (P^j) move (point a) (point b) (point c) := by
  have ht := tri_power move_tri j
  have h1 := vanish (j := j) (k := k) (E_remainder ha) (E_bound b) (E_bound c)
    (by unfold trWeight at hw;omega)
  have h2 := vanish (j := j) (k := k) (point_bound ha le_rfl) (E_remainder hb) (E_bound c)
    (by unfold trWeight at hw;omega)
  have h3 := vanish (j := j) (k := k) (point_bound ha le_rfl) (point_bound hb le_rfl)
    (E_remainder hc) (by unfold trWeight at hw;omega)
  rw [tri_sub₁ ht,map_sub,sub_eq_zero] at h1
  rw [tri_sub₂ ht,map_sub,sub_eq_zero] at h2
  rw [tri_sub₃ ht,map_sub,sub_eq_zero] at h3
  rw [h1,h2,h3,power_project _ _ ha hb hc,ite_eq_left hw]

theorem projected_le (n k : ℕ) : projected n k ≤ slides k := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply family_le
  intro a b c _
  change project ℚ k (S (six (point a) (point b) (point c))) ∈ slides k
  rw [← P_move,← pow_one P,projection_identity 0,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  refine Submodule.smul_mem _ _ (span_rule (E_bound a) (E_bound b) (E_bound c) ?_)
  rintro x y z hx hy hz _ he
  rw [← he]
  exact powers_slide j hx hy hz

theorem recover_level {k n : ℕ} (hkn : k < n) (j : ℕ)
    (a b c : RTree) (ha : 0 < a.wt) (hb : 0 < b.wt) (hc : 0 < c.wt)
    (hw : trWeight a b c + j + 2 = k) :
    (P^j) move (point a) (point b) (point c) ∈ projected n k := by
  generalize hw' : trWeight a b c = w at *
  induction w using Nat.strong_induction_on generalizing a b c j with
  | ind w ih =>
    let r := n-w-3
    have hr : w+r+3=n := by unfold r;omega
    have hj : j ≤ r+1 := by omega
    have hin : (P^(r+1)) move (point a) (point b) (point c) ∈ Jord ℚ n := by
      have e := powers_J r ha hb hc
      rwa [hw',hr] at e
    have hout : project ℚ k (S ((P^(r+1)) move (point a) (point b) (point c))) ∈ projected n k :=
      ⟨_,hin,rfl⟩
    let f (l : ℕ) := ((r+1).choose l : ℚ) •
      project ℚ k ((P^l) move (E (point a)) (E (point b)) (E (point c)))
    have ht : (∑ l ∈ Finset.range (r+2), f l) ∈ projected n k := by
      rw [projection_identity,map_sum] at hout
      simpa only [f,map_smul] using hout
    have hjm : j ∈ Finset.range (r+2) := Finset.mem_range.mpr (by omega)
    have hother : (∑ l ∈ (Finset.range (r+2)).erase j, f l) ∈ projected n k := by
      apply Submodule.sum_mem
      intro l hl
      have hlj := (Finset.mem_erase.mp hl).1
      refine Submodule.smul_mem _ _ (span_rule (E_bound a) (E_bound b) (E_bound c) ?_)
      intro x y z hx hy hz hlower he
      have he' : trWeight x y z < w := by
        change trWeight x y z ≤ trWeight a b c at hlower
        omega
      exact ih _ he' _ x y z hx hy hz rfl he
    rw [← Finset.sum_erase_add _ f hjm] at ht
    have h0 := (projected n k).sub_mem ht hother
    rw [add_sub_cancel_left] at h0
    have hne : ((r+1).choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    have h1 := (projected n k).smul_mem ((r+1).choose j : ℚ)⁻¹ h0
    unfold f at h1
    rw [smul_smul,inv_mul_cancel₀ hne,one_smul,diagonal ha hb hc (by omega)] at h1
    exact h1

/-- The image of the rational relation space under the fixed-order
connected induced subset projection. The induction never cancels P. -/
theorem projected_eq {k n : ℕ} (hkn : k < n) : projected n k = slides k := by
  apply le_antisymm (projected_le _ _)
  apply family_le
  rintro a b c ⟨ha,hb,hc,hg⟩
  simpa using recover_level hkn 0 a b c ha hb hc hg

end Subtree
end Six
