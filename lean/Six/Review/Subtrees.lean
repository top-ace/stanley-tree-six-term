module
public import Six.Review.Graph
public import Six.Independence

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open Module Six.Subtree

/-! Every selected vertex set is transported to a graph on Fin by a
bijection before taking the isomorphism class. -/
def finLabel {X : Type} [Fintype X] (G : SimpleGraph X) (hg : G.IsTree) : Label :=
  let e := SimpleGraph.Iso.map (Fintype.equivFin X) G
  Quot.mk iso ⟨Fintype.card X,_,e.isTree_iff.mp hg⟩

theorem finLabel_eq {X : Type} [Fintype X] (G : SimpleGraph X) (hg : G.IsTree) :
    finLabel G hg = label (ofGraph hg) := by
  let e := SimpleGraph.Iso.map (Fintype.equivFin X) G
  apply Quot.sound
  obtain ⟨a⟩ := rep_iso hg
  exact ⟨e.symm.trans a.symm⟩

theorem finLabel_size {X : Type} [Fintype X] (G : SimpleGraph X) (hg : G.IsTree) :
    size (finLabel G hg) = Fintype.card X := by
  rw [finLabel_eq,size_label,ofGraph_order]

def degreeOnes (a : Label) : ℕ :=
  let g := a.out
  ∑ x : Fin g.1, if g.2.val.degree x = 1 then 1 else 0

def scoreOn (k : ℕ) (f : Level k → ℚ) (t : Label) : ℚ :=
  if e : size t = k then f ⟨t,e⟩ else 0

def subtreeTotal (n k : ℕ) (f : Level k → ℚ) (x : Level n) : ℚ :=
  let g := x.val.out
  ∑ s : {s : Set (Fin g.1) // (g.2.val.induce s).IsTree},
    scoreOn k f (finLabel (g.2.val.induce s.val) s.property)

def readable (n : ℕ) (v : Level n → ℚ) :=
  ∃ ℓ : MvPowerSeries ℕ+ ℚ →ₗ[ℚ] ℚ, ∀ x : Level n, ℓ (columnX x.val) = v x

def stats (n k : ℕ) : Set (Level n → ℚ) :=
  {g | (∃ f : Level k → ℚ, subtreeTotal n k f = g) ∧ readable n g}

def align (n : ℕ) : Scores n ≃ₗ[ℚ] (Level n → ℚ) where
  toFun f x := f ((levels n).symm x)
  invFun g x := g (levels n x)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem align_apply {n : ℕ} (f : Scores n) (t : Types n) :
    align n f (levels n t) = f t := congrArg f ((levels n).symm_apply_apply _)

theorem degreeOnes_eq (a : Label) : degreeOnes a = leaves (graphType a) := by
  rw [← graphType_out,leaves_graph]
  unfold degreeOnes leafCount
  congr!

theorem scoreOn_label {k : ℕ} (f : Scores k) (t : Tree) :
    scoreOn k (align k f) (label t) = score f (basisT ℚ t) := by
  rw [scoreOn,score_basis]
  by_cases e : t.order = k
  · rw [dite_eq_left e,dite_eq_left ((size_label t).trans e)]
    exact align_apply f ⟨t,e⟩
  rw [dite_eq_right e,dite_eq_right (show size (label t) ≠ k by rw [size_label];exact e)]

theorem total_align (n k : ℕ) (f : Scores k) :
    subtreeTotal n k (align k f) = align n (total n k f) := by
  funext x
  let g := x.val.out
  change _ = total n k f ((levels n).symm x)
  rw [total_basis]
  change _ = score f (S (basisT ℚ (graphType x.val)))
  rw [← graphType_out,S_graph,allSum,map_sum]
  unfold subtreeTotal
  exact Finset.sum_congr rfl fun z _ => by
    rw [finLabel_eq]; exact scoreOn_label f _

theorem readable_align (n : ℕ) (v : Scores n) :
    readable n (align n v) ↔ v ∈ linearScores n := by
  rw [linearScores_iff,readable]
  constructor
  · rintro ⟨ℓ,h⟩
    refine ⟨ℓ,fun a => ?_⟩
    have e := h (levels n a)
    rw [align_apply,columnX_eq] at e
    change ℓ (chrom (basisT ℚ (graphType (label _)))) = _ at e
    rwa [graph_label] at e
  rintro ⟨ℓ,h⟩
  refine ⟨ℓ,fun a => ?_⟩
  rw [columnX_eq]
  exact h ((levels n).symm a)

theorem same_leaves (k : ℕ) (f : Scores k) :
    (∀ x y : Level k, degreeOnes x.val = degreeOnes y.val → align k f x = align k f y) ↔
      leafOnly f := by
  constructor
  · intro h x y e
    rw [← align_apply f x,← align_apply f y]
    apply h
    rw [degreeOnes_eq,degreeOnes_eq]
    change leaves (graphType (label _)) = leaves (graphType (label _))
    rwa [graph_label,graph_label]
  intro h x y e
  rw [degreeOnes_eq,degreeOnes_eq] at e
  exact h ((levels k).symm x) ((levels k).symm y) e

theorem stat_eq (n k : ℕ) :
    stats n k = ↑((linearStatistics n k).map (align n).toLinearMap) := by
  ext v
  obtain ⟨g,rfl⟩ := (align n).surjective v
  change ((∃ f : Level k → ℚ, subtreeTotal n k f = align n g) ∧ readable n (align n g)) ↔
    _ ∈ (linearStatistics n k).map (align n).toLinearMap
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,linearStatistics,Submodule.mem_inf,
    readable_align]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨f,e⟩
    obtain ⟨f,rfl⟩ := (align k).surjective f
    rw [total_align] at e
    exact ⟨_,(align n).injective e⟩
  rintro ⟨f,rfl⟩
  exact ⟨_,total_align n k f⟩

theorem stat_rank (n k : ℕ) :
    finrank ℚ (Submodule.span ℚ (stats n k)) = finrank ℚ (linearStatistics n k) := by
  rw [stat_eq,Submodule.span_eq,LinearEquiv.finrank_map_eq]

theorem public_classification (n k : ℕ) (hk : 3 ≤ k) (hkn : k < n) :
    (∀ f : Level k → ℚ, readable n (subtreeTotal n k f) ↔
      ∀ x y : Level k, degreeOnes x.val = degreeOnes y.val → f x = f y) ∧
    Function.Injective (subtreeTotal n k) ∧
    finrank ℚ (Submodule.span ℚ (stats n k)) = k-2 := by
  refine ⟨?_,?_,(stat_rank _ _).trans (stat_dimension hk hkn)⟩
  · intro f
    obtain ⟨f,rfl⟩ := (align k).surjective f
    rw [total_align,readable_align,same_leaves,classification hk hkn]
  intro f g e
  obtain ⟨f,rfl⟩ := (align k).surjective f
  obtain ⟨g,rfl⟩ := (align k).surjective g
  rw [total_align,total_align] at e
  exact congrArg _ (total_injective hk hkn.le ((align n).injective e))

theorem public_full (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : Level n → ℚ, subtreeTotal n n f = f) ∧
    finrank ℚ (Submodule.span ℚ (stats n n)) + (n-1) = Nat.card (Nat.Partition n) := by
  refine ⟨?_,by rw [stat_rank];exact full_dimension n hn⟩
  intro f
  obtain ⟨f,rfl⟩ := (align n).surjective f
  rw [total_align,total_full]

end Six.Review
