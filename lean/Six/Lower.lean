module
public import Six.Ladder

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts

def bound (m : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ {v | ∃ a : RTree, 0 < a.wt ∧ a.wt ≤ m ∧ point a = v}

theorem point_bound {a : RTree} {m : ℕ} (ha : 0 < a.wt) (he : a.wt ≤ m) :
    point a ∈ bound m := Submodule.subset_span ⟨a,ha,he,rfl⟩

theorem bound_mono {m n : ℕ} (h : m ≤ n) : bound m ≤ bound n := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,hb,rfl⟩
  exact ⟨a,ha,hb.trans h,rfl⟩

theorem grade_bound {m : ℕ} (h : 0 < m) : rootGrade ℚ m ≤ bound m := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,ha.symm ▸ h,ha.le,rfl⟩

variable {G : Model}

def justRoot (h : (whole G).IsTree) : chosen G :=
  ⟨{G.root},⟨Connected.of_subsingleton,h.isAcyclic.induce _⟩,rfl⟩

theorem just_type (h : (whole G).IsTree) : hitType (justRoot h) = 1 := by
  have e := hit_order (justRoot h)
  rw [order_eq] at e
  rw [← wt_zero_iff]
  rw [Set.fintypeCard_eq_ncard,show (justRoot h).val = {G.root} from rfl,Set.ncard_singleton] at e
  omega

theorem other_positive {h : (whole G).IsTree} {a : chosen G} (ha : a ≠ justRoot h) :
    0 < (hitType a).wt := by
  have he : ({G.root} : Set G.V) ⊂ a.val :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr a.property.2,
      fun e => ha (Subtype.ext e.symm)⟩
  have hc := Set.card_lt_card he
  rw [Set.card_singleton,← hit_order,order_eq] at hc
  omega

theorem E_hits {x : RTree} (h : Realizes G x) :
    E (point x) = ∑ a ∈ (Finset.univ : Finset (chosen G)).erase (justRoot h.tree),
                       point (hitType a) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),just_type,map_one,
    E_def,eps_rt,one_smul,← realize_T h]
  rfl

theorem E_bound (x : RTree) : E (point x) ∈ bound x.wt := by
  obtain ⟨G,h⟩ := exists_model x
  rw [E_hits h]
  refine Submodule.sum_mem _ fun a ha => point_bound (other_positive (Finset.mem_erase.mp ha).1) ?_
  have e := Fintype.card_subtype_le (fun i => i ∈ a.val)
  change Fintype.card a.val ≤ Fintype.card G.V at e
  rw [← hit_order,h.sizes.1,order_eq,order_eq] at e
  exact Nat.le_of_succ_le_succ e

theorem E_remainder {x : RTree} (hx : 0 < x.wt) :
    E (point x) - point x ∈ bound (x.wt-1) := by
  obtain ⟨G,h⟩ := exists_model x
  have hr : Represents (whole G) G.root x := ⟨_,h,Iso.refl,rfl⟩
  let y := fullHit h.tree G.root
  let s := (Finset.univ : Finset (chosen G)).erase (justRoot h.tree)
  have ht : hitType y = x := fullHit_type hr
  have hy : y ∈ s := by
    rw [show s = _ from rfl,Finset.mem_erase]
    exact ⟨fun e => by rw [← ht,e,just_type,RTree.wt_one] at hx;omega,Finset.mem_univ _⟩
  have he : E (point x) - point x = ∑ a ∈ s.erase y, point (hitType a) := by
    rw [Finset.sum_erase_eq_sub hy,ht,E_hits h]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨h1,h2⟩ := Finset.mem_erase.mp ha
  apply point_bound (other_positive (Finset.mem_erase.mp h2).1)
  have hc : a.val ⊂ Set.univ := Set.ssubset_univ_iff.mpr (fun e => h1 (Subtype.ext e))
  have hl := Set.ncard_lt_ncard hc
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,← Set.fintypeCard_eq_ncard,← hit_order,
    h.sizes.1,order_eq,order_eq] at hl
  omega

end Subtree
end Six
