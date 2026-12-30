module
public import Six.TheoremOne

@[expose] public section
noncomputable section
open StanleyM3 StanleyM3.RTree
open scoped Classical

namespace Six

namespace Subtree
open SimpleGraph StanleyM3.Cuts

/-! A connected induced set is specified by its vertex subset, not an
embedding. Finite subsets are represented by sets of a finite vertex type. -/
abbrev Sel {V : Type} (G : SimpleGraph V) := {s : Set V // (G.induce s).IsTree}
abbrev Hit {V : Type} (G : SimpleGraph V) (v : V) :=
  {s : Set V // (G.induce s).IsTree ∧ v ∈ s}

variable {V W : Type} {F : SimpleGraph V} {G : SimpleGraph W}

theorem sel_iff (h : F.IsTree) (s : Set V) :
    (F.induce s).IsTree ↔ (F.induce s).Connected :=
  ⟨fun h => h.connected,fun e => ⟨e,h.isAcyclic.induce s⟩⟩

theorem sel_nonempty (s : Sel F) : s.val.Nonempty := by
  obtain ⟨x⟩ := s.property.connected.nonempty
  exact ⟨x.val,x.property⟩

def selMap (e : F ≃g G) (s : Sel F) : Sel G :=
  ⟨e '' s.val,(e.induce (e.injective.injOn.bijOn_image)).isTree_iff.mp s.property⟩

def hitMap {u : V} {v : W} (e : F ≃g G) (he : e u = v) (s : Hit F u) : Hit G v :=
  ⟨e '' s.val, (e.induce (e.injective.injOn.bijOn_image)).isTree_iff.mp s.property.1,
    ⟨u,s.property.2,he⟩⟩

def selEquiv (e : F ≃g G) : Sel F ≃ Sel G where
  toFun := selMap e
  invFun := selMap e.symm
  left_inv s := by apply Subtype.ext; simp [selMap,Set.image_image]
  right_inv s := by apply Subtype.ext; simp [selMap,Set.image_image]

def hitEquiv {u : V} {v : W} (e : F ≃g G) (he : e u = v) : Hit F u ≃ Hit G v where
  toFun := hitMap e he
  invFun := hitMap e.symm (by rw [← he,e.symm_apply_apply])
  left_inv s := by apply Subtype.ext; simp [hitMap,Set.image_image]
  right_inv s := by apply Subtype.ext; simp [hitMap,Set.image_image]

variable [Fintype V] [Fintype W]

def subType (s : Sel F) : Tree := ofGraph s.property

def hitType {u : V} (s : Hit F u) : RTree :=
  rooted s.property.1 ⟨u,s.property.2⟩

theorem hit_rep {u : V} (s : Hit F u) :
    Represents (F.induce s.val) ⟨u,s.property.2⟩ (hitType s) :=
  represents_rooted _ _

theorem hit_order {u : V} (s : Hit F u) :
    (hitType s).order = Fintype.card s.val := (hit_rep s).agrees.2.1.symm

theorem sub_order (s : Sel F) : (subType s).order = Fintype.card s.val :=
  ofGraph_order _

theorem sel_transport (e : F ≃g G) (s : Sel F) :
    subType s = subType (selEquiv e s) :=
  (ofGraph_eq_iff _ _).mpr ⟨e.induce (e.injective.injOn.bijOn_image)⟩

theorem hit_transport {u : V} {v : W} (e : F ≃g G) (he : e u = v) (s : Hit F u) :
    hitType s = hitType (hitEquiv e he s) := by
  let b := e.induce (s := s.val) e.injective.injOn.bijOn_image
  have hb : b ⟨u,s.property.2⟩ = (⟨v,(hitEquiv e he s).property.2⟩ : (hitEquiv e he s).val) :=
    Subtype.ext he
  have h := (hit_rep s).transport b
  rw [hb] at h
  exact h.unique (hit_rep _)

def allSum (F : SimpleGraph V) : Forest ℚ :=
  ∑ s : Sel F, basisT ℚ (subType s)

def hitSum (F : SimpleGraph V) (u : V) : Root ℚ :=
  ∑ s : Hit F u, rt ℚ (hitType s)

theorem all_iso (e : F ≃g G) : allSum F = allSum G :=
  Fintype.sum_equiv (selEquiv e) _ _ fun s => congrArg (basisT ℚ) (sel_transport e s)

theorem hit_iso {u : V} {v : W} (e : F ≃g G) (he : e u = v) :
    hitSum F u = hitSum G v :=
  Fintype.sum_equiv (hitEquiv e he) _ _ fun s => congrArg (rt ℚ) (hit_transport e he s)

def S : Forest ℚ →ₗ[ℚ] Forest ℚ := onTree ℚ fun t => allSum (rep t)

@[simp] theorem S_basis (t : Tree) : S (basisT ℚ t) = allSum (rep t) := onTree_basis ..

theorem S_graph (h : F.IsTree) : S (basisT ℚ (ofGraph h)) = allSum F := by
  obtain ⟨e⟩ := rep_iso h
  rw [S_basis,all_iso e]

theorem S_rep {x : RTree} {v : V} (h : Represents F v x) :
    S (π ℚ (rt ℚ x)) = allSum F := by
  rw [π_rt,← ofGraph_eq h.agrees.1 h,S_graph]

end Subtree
end Six
