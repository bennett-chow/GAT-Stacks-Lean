/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelDerivativeBounds
import RicciFlow.Geometry.Exponential.ShortGeodesicKernelSymmetry

/-! # Positive kernel majorants for both derivative orders -/
set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Cutoff
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The larger-radius profile is one on every vector in the smaller kernel's
support ball, so its actual mass of branches dominates their number. -/
theorem compact_fiber_card_le_larger_shortGeodesicKernel
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (p : M) (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) (2 * r))) (y : M) :
    (Nat.card ↥(Metric.closedBall (0 : E) (r / 2) ∩
      (intrinsicFramedExp g hg p) ⁻¹' {y}) : ℝ) ≤ shortGeodesicKernel g hg (2 * r) p y := by
  classical
  let S := Metric.closedBall (0 : E) (r / 2) ∩ (intrinsicFramedExp g hg p) ⁻¹' {y}
  have hfinite : S.Finite := RicciFlow.Topology.finite_compact_fiber
    (intrinsicFrame_smooth g hg p).continuous (isCompact_closedBall _ _)
    (fun z hz => hloc.isLocalHomeomorphOn z (Metric.closedBall_subset_ball (by linarith) hz)) y
  let : Fintype S := hfinite.fintype
  have h := (shortGeodesicKernel_count_bounds g hg (by positivity : 0 < 2 * r) p hloc y).1
  rw [show 2 * r / 4 = r / 2 by ring] at h
  have hn := (shortGeodesicKernel_target_properties g hg (by positivity : 0 < 2 * r)
    p hloc).2.2.1 y
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [Set.encard, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hn, Nat.card_eq_fintype_card] using ht

/-- The actual target derivatives are dominated by another member of the same
positive kernel family, at twice the radius. -/
theorem shortGeodesicKernel_target_derivative_majorant
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r H₀ : ℝ}
    (hr : 0 < r) (hH₀ : 0 ≤ H₀)
    (hloc : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) (2 * r)))
    (hhess : ∀ (p : M) (B : ExponentialInverseBranch g hg p) (u : TangentSpace I p),
      tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source →
      Real.sqrt (g.inner p u u) ≤ r →
      ∀ Y : TangentSpace I (expMapIntrinsic g hg p u),
        |hessFun g (branchEnergy g B) (expMapIntrinsic g hg p u) Y Y| ≤
          H₀ * g.inner (expMapIntrinsic g hg p u) Y Y) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (p y : M) (Y : TangentSpace I y),
      |mvfderiv I (shortGeodesicKernel g hg r p) y Y| ≤
        C₁ * shortGeodesicKernel g hg (2 * r) p y * Real.sqrt (g.inner y Y Y) ∧
      |hessFun g (shortGeodesicKernel g hg r p) y Y Y| ≤
        C₂ * shortGeodesicKernel g hg (2 * r) p y * g.inner y Y Y := by
  have hsmall : ∀ p : M, IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hg p) (Metric.ball (0 : E) r) := fun p z =>
    hloc p ⟨z, Metric.ball_subset_ball (by linarith) z.property⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    shortGeodesicKernel_target_derivative_count_bounds g hg hr hH₀ hsmall hhess
  refine ⟨C₁, C₂, hC₁, hC₂, fun p y Y => ?_⟩
  have hc := compact_fiber_card_le_larger_shortGeodesicKernel g hg hr p (hloc p) y
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg hC₁ (Real.sqrt_nonneg (g.inner y Y Y)))
  have h₂ := mul_le_mul_of_nonneg_right hc
    (mul_nonneg hC₂ (metric_inner_self_nonneg g y Y))
  constructor
  · exact (hbound p y Y).1.trans (by simpa only [← mul_assoc, mul_comm _ C₁] using h₁)
  · exact (hbound p y Y).2.trans (by simpa only [← mul_assoc, mul_comm _ C₂] using h₂)

/-- Exact symmetry transfers both target derivative bounds to the averaging
variable, with the same positive kernel majorant and constants. -/
theorem shortGeodesicKernel_base_bounds_of_target_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (r R C₁ C₂ : ℝ)
    (hbound : ∀ (p y : M) (Y : TangentSpace I y),
      |mvfderiv I (shortGeodesicKernel g hg r p) y Y| ≤
        C₁ * shortGeodesicKernel g hg R p y * Real.sqrt (g.inner y Y Y) ∧
      |hessFun g (shortGeodesicKernel g hg r p) y Y Y| ≤
        C₂ * shortGeodesicKernel g hg R p y * g.inner y Y Y) :
    ∀ (p y : M) (Y : TangentSpace I p),
      |mvfderiv I (fun x => shortGeodesicKernel g hg r x y) p Y| ≤
        C₁ * shortGeodesicKernel g hg R p y * Real.sqrt (g.inner p Y Y) ∧
      |hessFun g (fun x => shortGeodesicKernel g hg r x y) p Y Y| ≤
        C₂ * shortGeodesicKernel g hg R p y * g.inner p Y Y := by
  intro p y Y
  have he : (fun x => shortGeodesicKernel g hg r x y) = shortGeodesicKernel g hg r y :=
    funext (fun x => shortGeodesicKernel_symm g hg r x y)
  rw [he]
  have h := hbound y p Y
  rw [shortGeodesicKernel_symm g hg R y p] at h
  exact h

end RicciFlow.Geometry.Exponential
