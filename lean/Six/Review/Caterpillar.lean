module
public import Six.Review.SpinePath

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

open StanleyM3 StanleyM3.RTree StanleyM3.Cuts

theorem spine_model (w : List Bool) :
    ∃ G, Realizes G (Spine.arm w) ∧ onSpine (whole G) G.root := by
  have h1 : Realizes leaf 1 := .single
  induction w with
  | nil =>
    refine ⟨leaf,h1,0,(fun _ => ()),rfl,(by intro i j _;omega),?_,?_⟩
    · intro i j
      rw [show i=0 by omega,show j=0 by omega]
      simp
    intro x h
    exact (h ⟨0,Subsingleton.elim _ _⟩).elim
  | cons c w ih =>
    obtain ⟨G,hg,hp⟩ := ih
    cases c
    · refine ⟨graft G leaf,?_,?_⟩
      · rw [Spine.arm_L,mul_comm,← graftR_eq_mul];exact hg.graftR h1
      refine (hp.attach (H:=whole (graft G leaf)) (left G leaf) (right G leaf leaf.root)
        Sum.inl_injective (by intro x h;cases h) ?_ (fun x y => left_adj x y) ?_).1
      · rintro (x|⟨⟩)
        · exact .inr ⟨x,rfl⟩
        exact .inl rfl
      intro x
      rw [adj_comm,bridge_adj];simp
    refine ⟨graft leaf G,?_,?_⟩
    · rw [Spine.arm_M];simpa only [graftR_eq_mul,one_mul] using h1.graftR hg
    refine (hp.attach (H:=whole (graft leaf G)) (right leaf G) (left leaf G leaf.root)
      Sum.inr_injective (by intro x h;cases h) ?_ (fun x y => right_adj x y) ?_).2
    · rintro (⟨⟩|x)
      · exact .inl rfl
      exact .inr ⟨x,rfl⟩
    intro x
    rw [bridge_adj];simp

def caterpillar (x : Label) :=
  ∃ (g : Raw) (r : Fin g.1), Quot.mk iso g = x ∧ onSpine g.2.val r

theorem arm_caterpillar (w : List Bool) : caterpillar (label (forgetT (Spine.arm w))) := by
  obtain ⟨G,hg,hp⟩ := spine_model w
  let e := Iso.map (Fintype.equivFin G.V) (whole G)
  let g : Raw := ⟨_,_,e.isTree_iff.mp hg.tree⟩
  have h : key g (e G.root) = code (Spine.arm w) := code_eq (g:=g) ⟨_,hg,e,rfl⟩
  exact ⟨g,e G.root,name_independent h,hp.iso e⟩

variable {k : Type} [CommRing k] {n a b : ℕ}

def supported (x : Vec k) (n l : ℕ) :=
  x.support.card ≤ l ∧ ∀ y ∈ x.support, size y = n ∧ caterpillar y

theorem supported.join {x y z : Vec k} (hx : supported x n a) (hy : supported y n b)
    (hz : z.support ⊆ x.support ∪ y.support) : supported z n (a+b) := by
  refine ⟨(Finset.card_le_card hz).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hx.1 hy.1)),?_⟩
  intro v h
  exact (Finset.mem_union.mp (hz h)).elim (hx.2 v) (hy.2 v)

theorem supported.plus {x y : Vec k} (hx : supported x n a) (hy : supported y n b) :
    supported (x+y) n (a+b) := hx.join hy Finsupp.support_add

theorem supported.minus {x y : Vec k} (hx : supported x n a) (hy : supported y n b) :
    supported (x-y) n (a+b) := hx.join hy Finsupp.support_sub

theorem word_supported (k : Type) [CommRing k] (w : List Bool) (h : w.length+1=n) :
    supported (wordVector k w) n 1 := by
  rw [wordVector_eq,Spine.word,vec_basis]
  refine ⟨(Finset.card_le_card Finsupp.support_single_subset).trans (by simp),?_⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  exact ⟨by rw [size_label,order_forgetT,Spine.arm_order,h],arm_caterpillar _⟩

theorem public_support (k : Type) [CommRing k] (u v : List Bool) :
    (quartic k u v).support.card ≤ 8 ∧
    (∀ y ∈ (quartic k u v).support, size y = u.length+v.length+5 ∧ caterpillar y) := by
  have s (b c d e : Bool) : supported (wordVector k (u++[b,c,d,e]++v))
      (u.length+v.length+5) 1 := word_supported _ _ (by simp;omega)
  exact (((((((s true false true true).minus (s true false true false)).minus
    (s true true false true)).plus (s true true false false)).minus
    (s false false true true)).plus (s false false true false)).plus
    (s false true false true)).minus (s false true false false)

end Six.Review
