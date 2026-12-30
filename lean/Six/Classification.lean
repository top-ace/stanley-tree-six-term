module
public import Six.Scores

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open Module SimpleGraph
variable {k n : ℕ}

def leafOnly (f : Scores k) : Prop :=
  ∀ x y : Types k, leaves x.val = leaves y.val → f x = f y

def extend (f : Scores k) (x : Tree) := score f (basisT ℚ x)

theorem score_move (f : Scores k) (a b c : RTree) :
    score f (move (point a) (point b) (point c)) =
      extend f (join (a*b) c) - extend f (join (c*b) a) := by
  simp only [move,extend,join,map_sub,M_rt,← map_mul,π_rt]

theorem move_order (a b c : RTree) : (join (a*b) c).order = trWeight a b c + 2 := by
  rw [join_order,wt_mul]; rfl

theorem move_order' (a b c : RTree) : (join (c*b) a).order = trWeight a b c + 2 := by
  simp only [join_order,wt_mul,trWeight];omega

theorem move_leaves {a b c : RTree} (ha : Pos a) (_hb : Pos b) (hc : Pos c) :
    leaves (join (a*b) c) = leaves (join (c*b) a) := by
  rw [join_leaves (pos_mul ha b) hc,join_leaves (pos_mul hc b) ha,tips_mul,tips_mul];omega

theorem slide_score (f : Scores k) :
    slides k ≤ LinearMap.ker (score f) ↔ SlideInvariant (extend f) := by
  constructor
  · intro h a b c ha hb hc
    by_cases hg : trWeight a b c + 2 = k
    · have e := slide_mem ha hb hc
      rw [hg] at e
      exact sub_eq_zero.mp ((score_move _ _ _ _).symm.trans (LinearMap.mem_ker.mp (h e)))
    simp only [extend,score_basis]
    rw [dite_eq_right (by rw [move_order]; exact hg),dite_eq_right
      (by rw [move_order'];exact hg)]
  intro h
  apply family_le
  rintro x y z ⟨hx,hy,hz,_⟩
  rw [LinearMap.mem_ker,score_move,h x y z hx hy hz,sub_self]

theorem leaf_implies (f : Scores k) (h : leafOnly f) : slides k ≤ LinearMap.ker (score f) := by
  apply family_le
  rintro a b c ⟨ha,hb,hc,he⟩
  rw [LinearMap.mem_ker,score_move,sub_eq_zero]
  let x : Types k := ⟨join (a*b) c,(move_order _ _ _).trans he⟩
  let y : Types k := ⟨join (c*b) a,(move_order' _ _ _).trans he⟩
  exact (score_type f x).trans ((h x y (move_leaves ha hb hc)).trans (score_type f y).symm)

/-- Theorem 1.3, both directions, including the small orders. -/
theorem classification (hk : 3 ≤ k) (hkn : k < n) (f : Scores k) :
    total n k f ∈ linearScores n ↔ leafOnly f := by
  rw [recover_projected,projected_eq hkn]
  refine ⟨fun h => ?_, leaf_implies f⟩
  have hs := (slide_score f).mp h
  intro x y hxy
  have ex := slide_value hs (u := x.val) (by rw [x.property];exact hk)
  have ey := slide_value hs (u := y.val) (by rw [y.property];exact hk)
  rw [x.property,hxy] at ex
  rw [y.property] at ey
  exact (score_type f x).symm.trans ((ex.trans ey.symm).trans (score_type f y))

theorem total_full (n : ℕ) (f : Scores n) : total n n f = f := by
  funext x
  have hg := repTree x.val
  have he : Fintype.card (Fin x.val.order) = n := (Fintype.card_fin _).trans x.property
  rw [total_basis,S_basis,allSum,map_sum,Fintype.sum_eq_single (fullSel hg)]
  · rw [fullSel_type,rep_spec,score_type]
  intro s hs
  have e : s.val ⊂ Set.univ := Set.ssubset_univ_iff.mpr fun h => hs (Subtype.ext h)
  have hlt := Set.ncard_lt_ncard e
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,← Set.fintypeCard_eq_ncard,he] at hlt
  rw [score_basis,dite_eq_right (show (subType s).order ≠ n by rw [sub_order];omega)]

def linearStatistics (n k : ℕ) : Submodule ℚ (Scores n) :=
  LinearMap.range (total n k) ⊓ linearScores n

theorem full_dimension (n : ℕ) (hn : 1 ≤ n) :
    finrank ℚ (linearStatistics n n) + (n-1) = partitionNo n := by
  have h : Function.Surjective (total n n) := fun f => ⟨f,total_full n f⟩
  rw [linearStatistics,LinearMap.range_eq_top.mpr h,inf_eq_right.mpr le_top]
  exact linearScores_dim n hn

end Subtree
end Six
