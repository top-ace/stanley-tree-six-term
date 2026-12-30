module
public import Six.Review.Gluing
public import Six.Review.Criterion
public import Six.Review.Subtrees

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open StanleyM3 StanleyM3.RTree StanleyM3.Cuts

def pendant (g : Raw) (i : Fin g.1) (a : Key) : Prop :=
  ∃ (f : Raw) (l : Fin g.1 → Fin f.1) (v : Fin f.1),
    Function.Injective l ∧ (∀ x, l x ≠ v) ∧ (∀ z, z = v ∨ ∃ x, l x = z) ∧
    (∀ x y, f.2.val.Adj (l x) (l y) ↔ g.2.val.Adj x y) ∧
    (∀ x, f.2.val.Adj v (l x) ↔ x = i) ∧ key f v = a

theorem public_pendant (g : Raw) (i : Fin g.1) : pendant g i (grow (key g i)) := by
  obtain ⟨x,G,hg,a,ha⟩ := from_graph g.2.val i g.2.property
  have h1 : Realizes leaf 1 := .single
  have hr : Realizes (graft leaf G) (parent x) := by
    simpa only [graftR_eq_mul,one_mul] using h1.graftR hg
  let K := graft leaf G
  let e := Iso.map (Fintype.equivFin K.V) (whole K)
  let f : Raw := ⟨_,_,e.isTree_iff.mp hr.tree⟩
  have hx : key g i = code x := code_eq (g := g) ⟨G,hg,a,ha⟩
  have hi : a.symm i = G.root := by rw [← ha,a.symm_apply_apply]
  rw [hx,grow_code]
  refine ⟨f,fun u => e (right leaf G (a.symm u)),e (left leaf G leaf.root),
    e.injective.comp (Sum.inr_injective.comp a.symm.injective),?_,?_,?_,?_,
    code_eq (g := f) ⟨_,hr,e,rfl⟩⟩
  · intro x h;cases e.injective h
  · intro z
    obtain ⟨u,rfl⟩ := e.surjective z
    rcases u with ⟨⟩|v
    · exact .inl rfl
    exact .inr ⟨a v,by simp only [a.symm_apply_apply]⟩
  · intro u v; exact e.map_adj_iff.trans ((right_adj _ _).trans a.symm.map_adj_iff)
  intro x
  refine e.map_adj_iff.trans ((bridge_adj _ _).trans ?_)
  exact ⟨fun h => a.symm.injective (h.2.trans hi.symm),by rintro rfl;exact ⟨rfl,hi⟩⟩

theorem public_key (g l : Raw) (i : Fin g.1) (j : Fin l.1) :
    (key g i = key l j ↔ ∃ e : g.2.val ≃g l.2.val, e i = j) ∧
    (Quot.mk iso g = Quot.mk iso l ↔ Nonempty (g.2.val ≃g l.2.val)) ∧
    name (key g i) = some (Quot.mk iso g) ∧
    size (Quot.mk iso g) = g.1 ∧ (key g i = keyOne ↔ g.1 = 1) := by
  have hr := represents_rooted g.2.property i
  have he := code_eq (g := g) hr
  have hn : name (key g i) = some (Quot.mk iso g) := by
    have e := name_independent he
    rw [he,name_code,e]
  have hs : size (Quot.mk iso g) = g.1 := by
    rw [← graphType_order]
    change (ofGraph g.2.property).order = _
    rw [ofGraph_order,Fintype.card_fin]
  refine ⟨key_iff _ _ _ _,label_eq_iff,hn,hs,?_⟩
  have hm := hr.agrees.2.1
  rw [Fintype.card_fin,order_eq] at hm
  rw [he,← code_one,code_inj.eq_iff,← wt_zero_iff]
  omega

theorem public_image (k : Type) [CommRing k] (n : ℕ) (hn : 1 ≤ n) :
    let W := MvPolynomial.weightedHomogeneousSubmodule k Nat.succ n
    let image := (space k n).map (cuts k)
    image ≤ W ∧ Nonempty ((W ⧸ image.comap W.subtype) ≃ₗ[k] (Fin (n-1) → k)) := by
  have h : (space k n).map (cuts k) = cutImage k n := by
    ext x
    rw [← vec_space]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨a,ha,(cuts_vec a).symm⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,cuts_vec _⟩
  dsimp only
  rw [h]
  exact ⟨image_le,⟨imageQuot k n (by omega)⟩⟩

end Six.Review
