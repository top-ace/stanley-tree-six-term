module
public import Six.Free

@[expose] public section
/-! The exponent of an open root component is its order minus one.
The variable with Lean index i records closed components of order i+1. -/
noncomputable section
open StanleyM3 StanleyM3.Cuts StanleyM3.RTree Polynomial
open scoped Classical

namespace Six
abbrev Mark (k : Type) [CommRing k] := MvPolynomial ℕ k
abbrev OpenCut (k : Type) [CommRing k] := Polynomial (Mark k)
abbrev mark (k : Type) [CommRing k] (i : ℕ) : Mark k := MvPolynomial.X i

variable {k l : Type} [CommRing k] [CommRing l]

def close (k : Type) [CommRing k] : OpenCut k →ₗ[Mark k] Mark k :=
  Polynomial.lsum fun i => LinearMap.mul (Mark k) _ (mark k i)

@[simp] theorem close_monomial (i : ℕ) (c : Mark k) :
    close k (monomial i c) = mark k i * c := by
  rw [close, lsum_apply, sum_monomial_index _ _ (by simp)]; rfl

theorem close_C_mul_X (i : ℕ) (c : Mark k) :
    close k (C c * X ^ i) = mark k i * c := by
  rw [C_mul_X_pow_eq_monomial, close_monomial]

@[simp] theorem close_X_pow (i : ℕ) : close k (X ^ i) = mark k i := by
  simpa using close_C_mul_X i (1 : Mark k)

@[simp] theorem close_C (c : Mark k) : close k (C c) = mark k 0 * c := by
  simpa using close_C_mul_X 0 c

@[simp] theorem close_one : close k 1 = mark k 0 := by
  simpa using (close_X_pow (k := k) 0)

theorem close_mul_C (a : Mark k) (f : OpenCut k) : close k (C a * f) = a * close k f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

def parentCut (k : Type) [CommRing k] : OpenCut k →ₗ[k] OpenCut k :=
  ((LinearMap.mul (Mark k) _ X) +
    (Algebra.linearMap (Mark k) (OpenCut k)).comp (close k)).restrictScalars k

theorem parentCut_apply (f : OpenCut k) : parentCut k f = X*f + C (close k f) := rfl

def F (k : Type) [CommRing k] : Root k →ₐ[k] OpenCut k := evalRoot (parentCut k)
@[simp] theorem F_rt (x : RTree) : F k (rt k x) = value (parentCut k) x := evalRoot_rt .. 

theorem F_M (a : Root k) : F k (M k a) = X * F k a + C (close k (F k a)) :=
  (evalRoot_M _ _).trans (parentCut_apply _)

theorem F_s : F k (s k) = X + C (mark k 0) := by simp [s, F_M]

theorem F_h (a : Root k) :
    F k (h k a) = C (close k (F k a)) - C (mark k 0) * F k a := by
  rw [h_def,map_sub,map_mul,F_M,F_s]; ring

theorem map_close (j : k →+* l) (a : OpenCut k) :
    MvPolynomial.map j (close k a) =
      close l (a.map (MvPolynomial.map j)) := by
  induction a using Polynomial.induction_on' with
  | add _ _ h g => rw [map_add,map_add,Polynomial.map_add,map_add,h,g]
  | monomial n c =>
    rw [close_monomial, map_mul, map_monomial, close_monomial, MvPolynomial.map_X]

theorem map_value (j : k →+* l) (x : RTree) :
    (value (parentCut k) x).map (MvPolynomial.map j) = value (parentCut l) x := by
  induction x using branches_induction with
  | one => simp
  | step a b ha hb =>
    rw [value_mul, value_parent, parentCut_apply, Polynomial.map_mul, ha, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, map_close, hb, value_mul,
      value_parent, parentCut_apply]

section Graph
variable {V : Type} [Fintype V]

def closedMon (k : Type) [CommRing k] (s : Finset (Finset V)) : Mark k :=
  ∏ b ∈ s, mark k (b.card - 1)

def openMon (k : Type) [CommRing k] (G : SimpleGraph V) (r : V) : OpenCut k :=
  C (closedMon k (others G r)) * X ^ ((block G r).card - 1)

/-- Each subset of deleted edges is taken exactly once. -/
def graphOpen (k : Type) [CommRing k] (G : SimpleGraph V) (r : V) : OpenCut k :=
  ∑ S ∈ G.edgeFinset.powerset, openMon k (G.deleteEdges ↑S) r

def graphCut (k : Type) [CommRing k] (G : SimpleGraph V) : Mark k :=
  ∑ S ∈ G.edgeFinset.powerset, closedMon k (blocks (G.deleteEdges ↑S))

theorem graph_close (G : SimpleGraph V) (r : V) :
    close k (graphOpen k G r) = graphCut k G := by
  rw [graphOpen, map_sum, graphCut]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [openMon, close_C_mul_X, mul_comm, closedMon, others, closedMon]
  exact Finset.prod_erase_mul _ (fun c : Finset V => mark k (c.card - 1)) (block_mem _ r)

theorem map_graphOpen (j : k →+* l) (G : SimpleGraph V) (r : V) :
    (graphOpen k G r).map (MvPolynomial.map j) = graphOpen l G r := by
  change mapRingHom _ _ = _
  rw [graphOpen,map_sum,graphOpen]
  refine Finset.sum_congr rfl fun S _ => ?_
  change Polynomial.map _ _ = _
  rw [openMon,openMon,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  simp only [closedMon,map_prod,mark,MvPolynomial.map_X]

theorem map_graphCut (j : k →+* l) (G : SimpleGraph V) :
    MvPolynomial.map j (graphCut k G) = graphCut l G := by
  simp [graphCut,closedMon,mark]

theorem block_size_pos (G : SimpleGraph V) (v : V) : 0 < (block G v).card :=
  Finset.card_pos.mpr ⟨v,mem_block.mpr .rfl⟩

theorem up_closedMon (G : SimpleGraph V) :
    MvPolynomial.rename Nat.succ (closedMon ℚ (blocks G)) = mon (blocks G) := by
  rw [closedMon,map_prod,mon]
  refine Finset.prod_congr rfl fun c hc => ?_
  obtain ⟨v,rfl⟩ := mem_blocks.mp hc
  rw [mark,MvPolynomial.rename_X,Nat.succ_eq_add_one,Nat.sub_add_cancel (block_size_pos G v)]

theorem up_graphCut (G : SimpleGraph V) :
    MvPolynomial.rename Nat.succ (graphCut ℚ G) = cutU G := by
  simp only [graphCut,map_sum,up_closedMon,cutU]

end Graph
end Six
