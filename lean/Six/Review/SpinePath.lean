module
public import Six.Review.WordReview

@[expose] public section
noncomputable section
open SimpleGraph
open scoped Classical

namespace Six.Review

/-- A path starting at r, with every other vertex a leaf at a path vertex. -/
def onSpine {V : Type} (G : SimpleGraph V) (r : V) :=
  ∃ (m : ℕ) (p : Fin (m+1) → V), p 0 = r ∧ Function.Injective p ∧
    (∀ i j, G.Adj (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, x ∉ Set.range p → ∃ i, ∀ y, G.Adj x y ↔ y = p i)

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r : V}

theorem onSpine.iso (h : onSpine G r) (e : G ≃g H) : onSpine H (e r) := by
  obtain ⟨m,p,hp,hin,hpath,ho⟩ := h
  refine ⟨m,e ∘ p,congrArg e hp,e.injective.comp hin,
    fun i j => e.map_adj_iff.trans (hpath i j),?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := e.surjective z
  obtain ⟨i,hi⟩ := ho x (by rintro ⟨i,rfl⟩;exact hz ⟨i,rfl⟩)
  refine ⟨i,fun y => ?_⟩
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [e.map_adj_iff,hi,Function.comp_apply,e.injective.eq_iff]

theorem onSpine.attach (h : onSpine G r) (e : V → W) (z : W)
    (he : Function.Injective e) (hz : ∀ x, e x ≠ z)
    (cover : ∀ y, y=z ∨ ∃ x, e x=y)
    (edges : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y)
    (new : ∀ x, H.Adj z (e x) ↔ x=r) :
    onSpine H (e r) ∧ onSpine H z := by
  obtain ⟨m,p,hp,hin,hpath,ho⟩ := h
  have leaf (x : V) (hx : x ∉ Set.range p) :
      ∃ i, ∀ y, H.Adj (e x) y ↔ y = e (p i) := by
    obtain ⟨i,hi⟩ := ho x hx
    refine ⟨i,fun y => ?_⟩
    rcases cover y with rfl|⟨v,rfl⟩
    · exact iff_of_false (fun h => hx ⟨0,hp.trans ((new x).mp h.symm).symm⟩)
        (Ne.symm (hz _))
    rw [edges,hi,he.eq_iff]
  constructor
  · refine ⟨m,e ∘ p,congrArg e hp,he.comp hin,fun i j => (edges _ _).trans (hpath i j),?_⟩
    intro y hy
    rcases cover y with rfl|⟨x,rfl⟩
    · refine ⟨0,fun w => ?_⟩
      rcases cover w with rfl|⟨x,rfl⟩
      · exact iff_of_false (by simp) (Ne.symm (hz _))
      rw [new,Function.comp_apply,hp,he.eq_iff]
    exact leaf x (by rintro ⟨i,rfl⟩;exact hy ⟨i,rfl⟩)
  let q : Fin (m+2) → W := Fin.cons z (e ∘ p)
  have q0 : q 0 = z := rfl
  have qs (i : Fin (m+1)) : q i.succ = e (p i) := Fin.cons_succ ..
  refine ⟨m+1,q,q0,?_,?_,?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rw [q0,qs] at h;exact (hz _ h.symm).elim
    · rw [qs,q0] at h;exact (hz _ h).elim
    · rw [qs,qs] at h;rw [hin (he h)]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [q0]
    · rw [q0,qs,new,← hp,hin.eq_iff,Fin.ext_iff];simp only [Fin.val_zero,Fin.val_succ];omega
    · rw [qs,q0,adj_comm,new,← hp,hin.eq_iff,Fin.ext_iff];simp only [Fin.val_zero,Fin.val_succ];omega
    · rw [qs,qs,edges,hpath,Fin.val_succ,Fin.val_succ];omega
  intro y hy
  rcases cover y with rfl|⟨x,rfl⟩
  · exact (hy ⟨0,q0⟩).elim
  obtain ⟨i,hi⟩ := leaf x (by rintro ⟨i,rfl⟩;exact hy ⟨i.succ,qs i⟩)
  exact ⟨i.succ,by rw [qs];exact hi⟩

end Six.Review
