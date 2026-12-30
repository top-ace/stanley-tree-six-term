module
public import Six.Cut

@[expose] public section
/-! Compatibility of the free operated algebra with the ordinary edge sum.
The characteristic-zero comparison here is only between integer coefficient
tables. Injectivity of the inclusion of integers is used before base change. -/
noncomputable section
open StanleyM3 StanleyM3.Cuts StanleyM3.RTree Polynomial
open scoped Classical

namespace Six
variable {V : Type} [Fintype V] {k l : Type} [CommRing k] [CommRing l]

def down : R →ₐ[ℚ] Mark ℚ := MvPolynomial.rename Nat.pred
def downP : Polynomial R →ₐ[ℚ] OpenCut ℚ := Polynomial.mapAlgHom down

theorem downP_C (a : R) : downP (C a) = C (down a) := Polynomial.map_C _

omit [Fintype V] in
theorem down_mon (s : Finset (Finset V)) : down (mon s) = closedMon ℚ s := by
  simp [down,mon,p,closedMon,mark,Nat.pred_eq_sub_one]

theorem down_cutU (G : SimpleGraph V) : down (cutU G) = graphCut ℚ G := by
  rw [cutU,map_sum]
  simp only [down_mon,graphCut]

theorem reflect_sum' {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → R[X]) :
    reflect n (∑ i ∈ s, f i) = ∑ i ∈ s, reflect n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx,reflect_add,ih]

theorem down_openMon (G : SimpleGraph V) (r : V) :
    downP (reflect (Fintype.card V) (StanleyM3.wt (mon (others G r)))) =
      X * openMon ℚ G r := by
  let m := ∑ c ∈ others G r, c.card
  have he : (block G r).card + m = Fintype.card V :=
    (Finset.add_sum_erase _ _ (block_mem G r)).trans (size_blocks G)
  have hp := block_size_pos G r
  have hm : m ≤ Fintype.card V := by omega
  rw [mon_pure,reflect_C_mul_X_pow,revAt_le hm,
    show Fintype.card V - m = (block G r).card by omega,map_mul,map_pow,downP_C,down_mon,
    show downP X = X from Polynomial.map_X _,openMon,mul_left_comm,← pow_succ',
    Nat.sub_add_cancel hp]

theorem down_graphOpen (G : SimpleGraph V) (r : V) :
    downP (reflect (Fintype.card V) (StanleyM3.wt (cutP G r))) =
      X * graphOpen ℚ G r := by
  rw [cutP,map_sum,reflect_sum',map_sum,graphOpen,Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => down_openMon _ r

theorem rational_open (x : RTree) :
    downP x.L = X * value (parentCut ℚ) x ∧
    down x.U = close ℚ (value (parentCut ℚ) x) := by
  induction x using RTree.induction with
  | h t ih =>
    have hl : downP (node t).L = X * value (parentCut ℚ) (node t) := by
      rw [L_eq,children_node,map_mul,show downP X = X from Polynomial.map_X _,
        map_multiset_prod, Multiset.map_map, value_node]
      congr 2
      apply Multiset.map_congr rfl
      intro b hb
      rw [Function.comp_apply,D_eq,map_add,downP_C,(ih b hb).1,(ih b hb).2]
      rfl
    refine ⟨hl,?_⟩
    obtain ⟨A,ha⟩ := exists_model (node t)
    have he := down_graphOpen (whole A) A.root
    rw [ha.sizes.1, ha.cut_P] at he
    have hv : value (parentCut ℚ) (node t) = graphOpen ℚ (whole A) A.root :=
      mul_left_cancel₀ (Polynomial.X_ne_zero) (hl.symm.trans he)
    rw [hv, graph_close, ← down_cutU, ha.cut_U]

theorem graphOpen_rat {G : SimpleGraph V} {r : V} {x : RTree} (hx : Represents G r x) :
    graphOpen ℚ G r = value (parentCut ℚ) x := by
  have e := down_graphOpen G r
  rw [hx.agrees.2.1,hx.agrees.2.2.1] at e
  exact mul_left_cancel₀ Polynomial.X_ne_zero (e.symm.trans (rational_open x).1)

theorem graphOpen_int {G : SimpleGraph V} {r : V} {x : RTree} (hx : Represents G r x) :
    graphOpen ℤ G r = value (parentCut ℤ) x := by
  let j : ℤ →+* ℚ := Int.castRingHom ℚ
  have hj : Function.Injective j := Int.cast_injective
  apply Polynomial.map_injective (MvPolynomial.map j) (MvPolynomial.map_injective j hj)
  rw [map_graphOpen,map_value,graphOpen_rat hx]

theorem graphOpen_eq {G : SimpleGraph V} {r : V} {x : RTree} (hx : Represents G r x) :
    graphOpen k G r = F k (rt k x) := by
  simpa only [map_graphOpen,map_value,F_rt] using
    congrArg (Polynomial.map (MvPolynomial.map (Int.castRingHom k))) (graphOpen_int hx)

theorem graphCut_eq {G : SimpleGraph V} {r : V} {x : RTree} (hx : Represents G r x) :
    graphCut k G = close k (F k (rt k x)) := by
  rw [← graphOpen_eq hx,graph_close]

theorem reroot_close {x y : RTree} (hr : ReRoot x y) :
    close k (F k (rt k x)) = close k (F k (rt k y)) := by
  obtain ⟨A,ha⟩ := exists_model x
  have hx : Represents (whole A) A.root x := ⟨_,ha,SimpleGraph.Iso.refl,rfl⟩
  obtain ⟨_,hy⟩ := hx.changeRoot hr
  rw [← graphCut_eq hx,← graphCut_eq hy]

def cut (k : Type) [CommRing k] : Tree → Mark k :=
  Quotient.lift (fun x => close k (F k (rt k x))) (fun _ _ hr => reroot_close hr)

def U (k : Type) [CommRing k] : Forest k →ₗ[k] Mark k := onTree k (cut k)

@[simp] theorem cut_forgetT (x : RTree) :
    cut k (forgetT x) = close k (F k (rt k x)) := rfl

@[simp] theorem cut_ofGraph {G : SimpleGraph V} (hg : G.IsTree) :
    cut k (ofGraph hg) = graphCut k G :=
  (graphCut_eq (represents_rooted hg hg.connected.nonempty.some)).symm

@[simp] theorem U_basis (u : Tree) : U k (basisT k u) = cut k u := onTree_basis .. 

theorem U_π (x : Root k) : U k (π k x) = close k (F k x) := by
  induction x using root_ind with
  | basis x => rw [π_rt,U_basis,cut_forgetT]
  | add _ _ a b => simp only [map_add,a,b]
  | smul r x a =>
    rw [map_smul,map_smul,map_smul,a]
    exact ((close k).restrictScalars k).map_smul _ _ |>.symm

theorem map_cut (j : k →+* l) (u : Tree) :
    MvPolynomial.map j (cut k u) = cut l u := by
  induction u using tree_induction with
  | h a => rw [cut_forgetT, cut_forgetT, F_rt, F_rt, map_close, map_value]

end Six
