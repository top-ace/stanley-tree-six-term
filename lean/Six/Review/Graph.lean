module
public import Six.TheoremOne

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

/-! Graph-only labels for the referee statements. The quotient contains
all finite tree isomorphism classes. Its representatives have Fin vertices. -/
abbrev Raw := Σ n : ℕ, {G : SimpleGraph (Fin n) // G.IsTree}
def iso (a b : Raw) := Nonempty (a.2.val ≃g b.2.val)
abbrev Label := Quot iso
def size (t : Label) := t.out.1
abbrev Level (n : ℕ) := {t : Label // size t = n}
abbrev Vec (R : Type) [CommRing R] := Label →₀ R

def graphType (t : Label) : Tree := Quot.lift (fun a : Raw => ofGraph a.2.property)
    (fun _ _ e => (ofGraph_eq_iff _ _).mpr e) t

theorem graphType_out (t : Label) : ofGraph t.out.2.property = graphType t :=
  congrArg graphType (Quot.out_eq t)

theorem graphType_order (t : Label) : (graphType t).order = size t := by
  rw [← graphType_out,ofGraph_order,Fintype.card_fin,size]

def label (t : Tree) : Label := Quot.mk iso ⟨t.order,rep t,repTree t⟩

@[simp] theorem graph_label (t : Tree) : graphType (label t) = t := rep_spec _

@[simp] theorem label_graph (t : Label) : label (graphType t) = t := by
  induction t using Quot.ind with
  | mk a => exact Quot.sound (r := iso) (rep_iso a.2.property)

def labels : Tree ≃ Label := ⟨label,graphType,graph_label,label_graph⟩

@[simp] theorem size_label (t : Tree) : size (label t) = t.order := by
  rw [← graphType_order,graph_label]

def levels (n : ℕ) : Types n ≃ Level n where
  toFun t := ⟨label t.val,(size_label _).trans t.property⟩
  invFun t := ⟨graphType t.val,(graphType_order _).trans t.property⟩
  left_inv _ := Subtype.ext (graph_label _)
  right_inv _ := Subtype.ext (label_graph _)

theorem label_eq_iff {a b : Raw} :
    Quot.mk iso a = Quot.mk iso b ↔ Nonempty (a.2.val ≃g b.2.val) := by
  exact ⟨fun h => (ofGraph_eq_iff _ _).mp (congrArg graphType h),fun h => Quot.sound h⟩

variable {k : Type} [CommRing k] {n : ℕ}

def vec (k : Type) [CommRing k] : Forest k ≃ₗ[k] Vec k := Finsupp.domLCongr labels

@[simp] theorem vec_basis (x : Tree) :
    vec k (basisT k x) = Finsupp.single (label x) 1 := Finsupp.domLCongr_single _ _ _

def space (k : Type) [CommRing k] (n : ℕ) : Submodule k (Vec k) :=
  Submodule.span k {v | ∃ a : Label, size a = n ∧ Finsupp.single a (1:k) = v}

theorem vec_space (k : Type) [CommRing k] (n : ℕ) :
    (grade k n).map (vec k).toLinearMap = space k n := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    induction v using space_ind with
    | zero => simp
    | add _ _ h g => rw [map_add,map_add]; exact Submodule.add_mem _ h g
    | single r a =>
      rw [map_smul,map_smul,inc_basis,LinearEquiv.coe_coe,vec_basis]
      exact Submodule.subset_span (R := k) (s := _) ⟨_,(size_label _).trans a.property,rfl⟩ |>
        (space k n).smul_mem r
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨basisT k (graphType a), by rw [← ha,← graphType_order];exact basis_grade _,
    by rw [LinearEquiv.coe_coe,vec_basis,label_graph]⟩

theorem mem_vec {M : Submodule k (Forest k)} {v : Forest k} :
    vec k v ∈ M.map (vec k).toLinearMap ↔ v ∈ M := by
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

theorem mem_space {v : Forest k} : vec k v ∈ space k n ↔ v ∈ grade k n := by
  rw [← vec_space,mem_vec]

def blocksOf (g : Raw) (s : Finset (Sym2 (Fin g.1))) (v : Fin g.1) :=
  Finset.univ.filter ((g.2.val.deleteEdges ↑s).Reachable v)

def cutColumn (k : Type) [CommRing k] (t : Label) : MvPolynomial ℕ k :=
  let g := t.out
  ∑ s ∈ g.2.val.edgeFinset.powerset,
    ∏ c ∈ Finset.univ.image (blocksOf g s), MvPolynomial.X (c.card-1)

def cuts (k : Type) [CommRing k] : Vec k →ₗ[k] MvPolynomial ℕ k :=
  Finsupp.linearCombination k (cutColumn k)

theorem cutColumn_eq (a : Label) : cutColumn k a = cut k (graphType a) := by
  rw [← graphType_out,cut_ofGraph]
  unfold cutColumn graphCut closedMon blocksOf StanleyM3.Cuts.blocks StanleyM3.Cuts.block mark
  dsimp
  congr!

@[simp] theorem cuts_vec (v : Forest k) : cuts k (vec k v) = U k v := by
  induction v using treeVec_ind with
  | basis x => rw [vec_basis,cuts,Finsupp.linearCombination_single,one_smul,cutColumn_eq,
      graph_label,U_basis]
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]

def columnX (t : Label) : MvPowerSeries ℕ+ ℚ :=
  let g := t.out
  fun d => ↑(Nat.card {f : Fin g.1 → ℕ+ //
    (∀ v w, g.2.val.Adj v w → f v ≠ f w) ∧
    (∑ v, Finsupp.single (f v) (1 : ℕ)) = d})

def csf : Vec ℚ →ₗ[ℚ] MvPowerSeries ℕ+ ℚ :=
  Finsupp.linearCombination ℚ columnX

theorem columnX_eq (t : Label) :
    columnX t = chrom (basisT ℚ (graphType t)) := by
  rw [← graphType_out,chrom_ofGraph]
  apply MvPowerSeries.ext
  intro d
  let g := t.out
  let e : {f : Fin g.1 → ℕ+ // (∀ v w, g.2.val.Adj v w → f v ≠ f w) ∧
      (∑ v, Finsupp.single (f v) (1 : ℕ)) = d} ≃ StanleyM3.NW.Fiber g.2.val d :=
    { toFun f := ⟨Coloring.mk f.1 (fun {v w} => f.2.1 v w),f.2.2⟩
      invFun c := ⟨c.1,fun _ _ h => c.1.valid h,c.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [StanleyM3.NW.ordinaryX_coeff,← Nat.card_congr e]
  rfl

@[simp] theorem csf_vec (v : Forest ℚ) : csf (vec ℚ v) = chrom v := by
  induction v using treeVec_ind with
  | basis x => rw [vec_basis,csf,Finsupp.linearCombination_single,one_smul,columnX_eq,graph_label]
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]

end Six.Review
