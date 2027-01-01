/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.LocalGradientField
import RicciFlow.Geometry.Measure.LocalFlowVolume
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! A bounded local harmonic gradient constructs an actual complete flow.
The speed buffer yields original-gradient trajectories and local volume conservation. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded local harmonic gradient constructs one actual complete flow.
On the buffered time interval it follows the original gradient, stays in
the middle ball, and preserves volume when tested on the inner ball. -/
theorem exists_buffered_harmonic_flow
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r R S L T : ℝ} (hr : 0 < r) (hrR : r < R) (hRS : R < S)
    (hL : 0 ≤ L) (hT : 0 < T) (hbuffer : L * T ≤ R - r)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o S))
    (hharm : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g f x = 0)
    (hbound : ∀ x ∈ riemannianBallOf g o S,
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L) :
    ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∃ hX : HasCompactSupport X,
      tsupport (fun x => X x) ⊆ riemannianBallOf g o S ∧
      ((fun x => X x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o R)] (fun x => gradFun g f x)) ∧
      (∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L) ∧
      let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
      (∀ x ∈ riemannianBallOf g o r, ∀ t, |t| < T →
        curveAt (fun y => X y) hc x t ∈ riemannianBallOf g o R ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => curveAt (fun y => X y) hc x s) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (gradFun g f (curveAt (fun y => X y) hc x t)))) ∧
      (∀ t, |t| < T →
        (Measure.map (fun x => curveAt (fun y => X y) hc x t)
          (riemannianVolumeMeasure I M g)).restrict (riemannianBallOf g o r) =
        (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o r)) := by
  have hR : 0 < R := hr.trans hrR
  have hS : 0 < S := hR.trans hRS
  have hU : IsOpen (riemannianBallOf g o S) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : riemannianClosedBallOf g o R ⊆ riemannianBallOf g o S := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hS).mpr hRS)
  obtain ⟨X, hX, hsupp, hXe, hspeed, hdiv⟩ :=
    Operator.exists_compactly_supported_gradient_field g (hg.closedEBall_isCompact o R)
      hU hKU hf hL hbound
  refine ⟨X, hX, hsupp, hXe, hspeed, ?_, ?_⟩
  · intro x hx t ht
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    have hmem := curveAt_mem_riemannianBallOf g X hc hL hspeed hx
      ((mul_le_mul_of_nonneg_left ht.le hL).trans hbuffer)
    refine ⟨hmem, ?_⟩
    have heq : X (curveAt (fun y => X y) hc x t) =
        gradFun g f (curveAt (fun y => X y) hc x t) := hXe.self_of_nhdsSet
          (show riemannianEDistOf g o _ ≤ ENNReal.ofReal R from le_of_lt hmem)
    have hv := curveAt_integralCurve (fun y => X y) hc x t
    change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => curveAt (fun y => X y) hc x s) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (curveAt (fun y => X y) hc x t))) at hv
    rwa [heq] at hv
  · intro t ht
    apply map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
      g X hX o hL hT hbuffer hspeed
    · intro x hx
      exact (hdiv x (show riemannianEDistOf g o x ≤ ENNReal.ofReal R from le_of_lt hx)).trans
        (hharm x hx)
    · exact ht
end RicciFlow.Geometry
