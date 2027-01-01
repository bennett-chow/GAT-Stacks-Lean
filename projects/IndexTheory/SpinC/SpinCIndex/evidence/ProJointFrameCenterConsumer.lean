import SpinCIndex.evidence.ProJointOutputFrameConsumer

/-! Diagonal normalization of the SAME jointly constructed output frame.
The actual inverse's left law and the SAME transport's central identity suffice.
No fixed-center frame or transport is independently reselected. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
open IndexTheory.SpinCIndex.ProTransportedFrameConsumer
namespace IndexTheory.SpinCIndex.ProJointFrameCenterConsumer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]
  (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens E)
  (Φ : M → E → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
  (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
  (h₀ : (0 : E) ∈ U)

omit [NormedSpace ℝ E] in
include hzero in
/-- The actual left inverse at the zero vector gives diagonal membership and
its SAME center/zero parameter. No new inverse is selected. -/
theorem openInverse_diagonal
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ D,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a) (p : S) :
    ∃ h : ((p : M), (p : M)) ∈ D,
      Ψ ⟨((p : M), (p : M)), h⟩ = (p, ⟨0, h₀⟩) := by
  simpa only [hzero p p.property] using hleft (p, ⟨0, h₀⟩)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
  (q₀ : ∀ p, V p ≃ₗᵢ[ℂ] F)
  (T : ∀ a : S × U,
    V (Φ a.1 ((0 : ℝ) • (a.2 : E))) ≃L[ℝ] V (Φ a.1 ((1 : ℝ) • (a.2 : E))))
  (hcentral : ∀ p : S, ∀ v : V (Φ p ((0 : ℝ) • (0 : E))),
    HEq (T (p, ⟨0, h₀⟩) v) v)

include hcentral in
/-- The transported source vector on the SAME zero ray is its original source
vector, under only the proved initial-base equality. -/
theorem central_transport_source_heq (p : S) (ξ : F) :
    HEq (T (p, ⟨0, h₀⟩) ((centerInitialCoframe S U Φ hzero q₀ (p, ⟨0, h₀⟩)).symm ξ))
      ((q₀ p).symm ξ) := by
  apply (hcentral p _).trans
  exact sourceCoframeAlongEqualBase_inverse_heq
    (s := fun a : S × U => Φ a.1 ((0 : ℝ) • (a.2 : E)))
    (fun a => by rw [zero_smul]; exact hzero a.1 a.1.property)
    (fun a : S × U => q₀ a.1) (p, ⟨0, h₀⟩) ξ

include h₀ hcentral in
/-- Diagonal normalization of the SAME output coframe, using the actual inverse
law and endpoint vector identity. This does not yet prove radial coherence. -/
theorem jointOutputCoframe_diagonal
    (q : M → ∀ y, V y ≃ₗᵢ[ℂ] F)
    (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ D,
      Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a)
    (hendpoint : ∀ z : D, ∀ ξ : F,
      HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T (Ψ z) ((centerInitialCoframe S U Φ hzero q₀ (Ψ z)).symm ξ)))
    (p : S) : q p p = q₀ p := by
  obtain ⟨hp, hΨp⟩ := openInverse_diagonal S U Φ hzero D Ψ h₀ hleft p
  have hi (ξ : F) : (q p p).symm ξ = (q₀ p).symm ξ := by
    have h := hendpoint ⟨((p : M), (p : M)), hp⟩ ξ
    have hc : HEq
        (T (Ψ ⟨((p : M), (p : M)), hp⟩)
          ((centerInitialCoframe S U Φ hzero q₀ (Ψ ⟨((p : M), (p : M)), hp⟩)).symm ξ))
        ((q₀ p).symm ξ) := by
      rw [hΨp]
      exact central_transport_source_heq S U Φ hzero h₀ q₀ T hcentral p ξ
    exact eq_of_heq (h.trans hc)
  ext v
  apply (q p p).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, hi, LinearIsometryEquiv.symm_apply_apply]

#check @openInverse_diagonal
#print axioms openInverse_diagonal
#check @central_transport_source_heq
#print axioms central_transport_source_heq
#check @jointOutputCoframe_diagonal
#print axioms jointOutputCoframe_diagonal
end IndexTheory.SpinCIndex.ProJointFrameCenterConsumer
