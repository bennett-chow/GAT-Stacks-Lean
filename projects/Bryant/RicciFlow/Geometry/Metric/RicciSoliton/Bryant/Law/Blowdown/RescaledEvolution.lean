/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.FlowPullback
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ScaledOperator

/-! # Lichnerowicz evolution of a normalized parabolic blow-down

For a positive height `r` the flow is pulled back for time `r t` and its metric
is divided by `r`. Any constant normalization of the stable tensor is allowed.
No time derivative or heat equation for the pullback is assumed.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open BryantBlueprint
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M]
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

/-- The metric of the canonical flow after parabolic blow-down by height `r`. -/
def steadyBlowdownMetric (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g p 0)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SmoothRiemannianMetric I M :=
  scaleMetric r⁻¹ (inv_pos.mpr hr)
    (Diffeomorph.pullbackMetricCross g (canonicalFlowDiffeomorph g p 0 hc hs (r * t)))

/-- Normalized stable tensor along the parabolic blow-down. For the contradiction
argument the normalization is the reciprocal of the height times the level error. -/
def steadyBlowdownTensor (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g p 0)
    (A : Two) (r m t : ℝ) : Two := m • canonicalTensorPullback g p hc hs A (r*t)

/-- Actual Lichnerowicz heat equation in the metric of the normalized canonical
flow. The tensor is produced directly from the steady stability equation. -/
theorem steadyBlowdownTensor_evolution (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g p 0)
    (A : Two) (hA : BryantBlueprint.SteadyStabilityEquation g p A) {r : ℝ} (hr : 0 < r)
    (m t : ℝ) (ht : 0 < t) (x : M) {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i j, (steadyBlowdownMetric g p hc hs r hr t).inner x (b i) (b j) =
      if i = j then 1 else 0) (v w : TangentSpace I x) :
    HasDerivAt (fun s => steadyBlowdownTensor g p hc hs A r m s x (vec2 (I := I) v w))
      (frameLichnerowicz (steadyBlowdownMetric g p hc hs r hr t)
        (steadyBlowdownTensor g p hc hs A r m t) b v w) t := by
  let F := canonicalFlowDiffeomorph g p 0 hc hs (r*t)
  let G := Diffeomorph.pullbackMetricCross g F
  let b₀ := unscaledFrame b r⁻¹ (inv_pos.mpr hr)
  have hb₀ : ∀ i j, G.inner x (b₀ i) (b₀ j) = if i = j then 1 else 0 :=
    orthonormal_unscaledFrame G (inv_pos.mpr hr) b hb
  let b' := imageFrame F b₀
  have hb' : ∀ i j, g.inner (F x) (b' i) (b' j) = if i = j then 1 else 0 :=
    orthonormal_imageFrame g F b₀ hb₀
  have hd := canonicalTensorPullback_evolution g p hc hs A hA (r*t) (mul_pos hr ht) x b' hb' v w
  have h := ((hd.comp t ((hasDerivAt_id t).const_mul r)).const_mul m)
  apply h.congr_deriv
  let U := canonicalTensorPullback g p hc hs A (r*t)
  have hU (y u) : U y u = A (F y) (fun i => mfderiv I I F y (u i)) :=
    pullbackTensor02FieldCross_apply F A y u
  rw [steadyBlowdownMetric, steadyBlowdownTensor, scaled_frameLichnerowicz,
    pullback_frameLichnerowicz g F U A hU]
  change m * (_ * (r * 1)) = (r⁻¹)⁻¹ * m * _
  rw [inv_inv, mul_one]
  ring

end BryantLaw
