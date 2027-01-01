/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicProjectedCoframe
import RicciFlow.Geometry.Metric.OrthonormalFrame.OrbitLabels

/-! # Coherent corrected coframes on actual exponential fibers

The actual radial orbit comparison constructs labels for every short fiber
point. A single family of labels is chosen on each actual fiber, so different
local inverse-branch enumerations use the same corrected samples.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)


/-- A separated subgroup approximating actual radial transitions gives one
coherent label family on each actual fiber. Corrected coframes lie near their
reference and change by one common subgroup element when that reference
changes. Distinct fiber points are retained even when their frames coincide. -/
theorem exists_intrinsicProjectedCoframe_labels (J : Subgroup (E ≃ₗᵢ[ℝ] E))
    {r δ ε : ℝ}
    (hsep : ∀ a b : J, a ≠ b → δ ≤ ‖(a : E →L[ℝ] E) - (b : E →L[ℝ] E)‖)
    (hsmall : 3 * ε ≤ δ)
    (horbit : ∀ (y z : Metric.ball (0 : E) R), ‖(y : E)‖ < r → ‖(z : E)‖ < r →
      ∀ himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z,
        ∃ a : J, ‖(intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
          ).toContinuousLinearMap - (a : E →L[ℝ] E)‖ < ε) :
    let B (q : M) := {y : Metric.ball (0 : E) R //
      ‖(y : E)‖ < r ∧ intrinsicFramedExp g hEnorm p y = q}
    let C (q : M) (y : B q) :=
      intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric y.val q y.property.2
    ∃ L : ∀ q, B q → B q → J,
      (∀ q y z, ‖((C q y).symm.trans (C q z) : E →L[ℝ] E) - (L q y z : E →L[ℝ] E)‖ < ε) ∧
      (∀ q x y z, L q y z * L q x y = L q x z) ∧ (∀ q x, L q x x = 1) ∧
      (∀ q x z z', (C q x).trans (L q x z' : E ≃ₗᵢ[ℝ] E) =
        ((C q x).trans (L q x z : E ≃ₗᵢ[ℝ] E)).trans (L q z z' : E ≃ₗᵢ[ℝ] E)) ∧
      ∀ q x z, ‖((C q z).symm.trans ((C q x).trans (L q x z : E ≃ₗᵢ[ℝ] E)) : E →L[ℝ] E) -
        ContinuousLinearMap.id ℝ E‖ < ε := by
  classical
  let B (q : M) := {y : Metric.ball (0 : E) R //
    ‖(y : E)‖ < r ∧ intrinsicFramedExp g hEnorm p y = q}
  let C (q : M) (y : B q) :=
    intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric y.val q y.property.2
  have hnear (q : M) (y z : B q) :
      ∃ a : J, ‖((C q y).symm.trans (C q z) : E →L[ℝ] E) - (a : E →L[ℝ] E)‖ < ε := by
    obtain ⟨a, ha⟩ := horbit y.val z.val y.property.1 z.property.1
      (y.property.2.trans z.property.2.symm)
    refine ⟨a, ?_⟩
    dsimp only [C]
    rw [intrinsicProjectedCoframe_transition]
    exact ha
  choose L hL hprod hid hchange hcluster using fun q =>
    LinearIsometryEquiv.exists_coherent_coframe_labels (C q) J hsep hsmall (hnear q)
  exact ⟨L, hL, hprod, hid, hchange, hcluster⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
