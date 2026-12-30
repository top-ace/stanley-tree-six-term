module
public import Six.WordCoordinates
public import Six.Review.Tests

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review
open StanleyM3 StanleyM3.RTree

def armKey (w : List Bool) : Key :=
  w.foldr (fun b a => if b then grow a else fuse (grow keyOne) a) keyOne

theorem armKey_code (w : List Bool) : armKey w = code (Spine.arm w) := by
  induction w with
  | nil => rw [Spine.arm_nil,code_one];rfl
  | cons b w h =>
    change (if b then grow (armKey w) else fuse (grow keyOne) (armKey w)) = _
    rw [h]
    cases b
    · rw [ite_eq_right (by decide),← code_one,grow_code,fuse_code,Spine.arm_L]
    rw [ite_eq_left rfl,grow_code,Spine.arm_M]

theorem arm_public (w : List Bool) :
    real (armKey w) ∧ (armKey w).1 = w.length+1 ∧
      ∃ x, name (armKey w) = some x ∧ size x = w.length+1 := by
  rw [armKey_code]
  refine ⟨real_code _,Spine.arm_order _,_,name_code _,?_⟩
  rw [size_label,order_forgetT,Spine.arm_order]

def wordVector (k : Type) [CommRing k] (w : List Bool) : Vec k := singleton k (armKey w)

def quartic (k : Type) [CommRing k] (u v : List Bool) :=
    wordVector k (u++[true,false,true,true]++v) - wordVector k (u++[true,false,true,false]++v)
    - wordVector k (u++[true,true,false,true]++v) + wordVector k (u++[true,true,false,false]++v)
    - wordVector k (u++[false,false,true,true]++v) + wordVector k (u++[false,false,true,false]++v)
    + wordVector k (u++[false,true,false,true]++v) - wordVector k (u++[false,true,false,false]++v)

theorem wordVector_eq (k : Type) [CommRing k] (w : List Bool) :
    wordVector k w = vec k (Spine.word k w) := by
  rw [wordVector,armKey_code,singleton_code,π_rt];rfl

theorem quartic_eq (k : Type) [CommRing k] (u v : List Bool) :
    quartic k u v = vec k (Spine.row k u v) := by
  simp only [quartic,Spine.eight,map_add,map_sub,wordVector_eq]

theorem quartic_is (k : Type) [CommRing k] (u v : List Bool) :
    quartic k u v = supplement k (armKey u.reverse) (armKey v) (grow keyOne) := by
  rw [quartic_eq,armKey_code,armKey_code,← code_one,grow_code,supplement_code]
  rfl

theorem quartic_mem (k : Type) [CommRing k] (u v : List Bool) :
    quartic k u v ∈ kernel k (u.length+v.length+5) := by
  rw [quartic_eq,← kernel_eq,mem_vec]
  exact ⟨Spine.row_grade _ _,Spine.row_zero _ _⟩

theorem map_chosen {n : ℕ} (k : Type) [CommRing k] (f : Spine.Choice n) :
    (Spine.chosen k f).map (vec k).toLinearMap =
    Submodule.span k (Set.range fun i => quartic k (f i).val.1 (f i).val.2) := by
  rw [Spine.chosen,Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,LinearEquiv.coe_coe,quartic_eq,Spine.q]

theorem public_quartic (n : ℕ) (hn : 1 ≤ n) :
    (∀ w : List Bool, real (armKey w) ∧ (armKey w).1 = w.length+1 ∧
      ∃ x, name (armKey w) = some x ∧ size x = w.length+1) ∧
    (∀ (k : Type) [CommRing k] (u v : List Bool),
      quartic k u v = supplement k (armKey u.reverse) (armKey v) (grow keyOne) ∧
      quartic k u v ∈ kernel k (u.length+v.length+5)) ∧
    ∃ f : Fin (signedD n).toNat → {p : List Bool × List Bool // p.1.length+p.2.length+5=n},
      Function.Injective f ∧
      ∀ (k : Type) [CommRing k],
        let v := fun i => quartic k (f i).val.1 (f i).val.2
        kernel k n = rows k n ⊔ Submodule.span k (Set.range v) ∧
        (∀ a : Fin (signedD n).toNat → k,
          (∑ i, a i • v i) ∈ rows k n ↔ ∀ i, (2:k) ∣ a i) := by
  rw [signed_eq n hn,Int.toNat_natCast]
  obtain ⟨f,b,hb⟩ := Spine.select hn
  refine ⟨arm_public,fun k _ u v => ⟨quartic_is _ _ _,quartic_mem _ _ _⟩,
    f,Spine.unique_tags hn hb,?_⟩
  intro k _
  dsimp only
  refine ⟨?_,fun a => ?_⟩
  · rw [← kernel_eq,Spine.cover hn hb,Submodule.map_sup,rows_eq,map_chosen]
  have e : (∑ i, a i • quartic k (f i).val.1 (f i).val.2) =
      vec k (∑ i, a i • Spine.q k (f i)) := by
    simp only [map_sum,map_smul,quartic_eq,Spine.q]
  rw [e,← rows_eq,mem_vec,Spine.free_mod_two hn hb]

end Six.Review
