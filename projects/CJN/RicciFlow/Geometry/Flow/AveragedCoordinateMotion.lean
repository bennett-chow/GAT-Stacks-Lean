/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Flow.GradientCoordinateMotion
import RicciFlow.Geometry.Measure.LocalFlowVolume
import RicciFlow.MeasureTheory.Integral.LocalTransport
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Actual compact harmonic-gradient flow has averaged affine coordinate
motion controlled by the original Gram row. Separate forward and backward
speed buffers supply trajectory containment and local volume conservation. -/

noncomputable section
namespace RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For the actual compact flow agreeing with a local gradient, averaged
coordinate motion is bounded by elapsed time times the actual Gram-row
error on the middle ball. The two speed buffers prove forward containment
and local volume conservation separately. -/
theorem lintegral_tuple_comp_compactFlow_sub_linear_le
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X)
    (o : M) {r R D S L T : ℝ} (hRS : R ≤ S) (hL : 0 ≤ L) (hT : 0 < T)
    (hforward : L * T ≤ R - r) (hbackward : L * T ≤ D - R)
    (hbound : ∀ x, Real.sqrt (g.inner x (X x) (X x)) ≤ L)
    (hdiv : ∀ x ∈ riemannianBallOf g o D, divergenceG g X x = 0)
    {k : ℕ} {u : Fin k → M → ℝ} {f : M → ℝ}
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u j) (riemannianBallOf g o S))
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o S))
    (hgrad : ∀ x ∈ riemannianBallOf g o R, X x = gradFun g f x)
    (v : EuclideanSpace ℝ (Fin k)) {a b : ℝ} (hab : a ≤ b)
    (ha : |a| < T) (hb : |b| < T) :
    let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
    (∫⁻ x in riemannianBallOf g o r,
      ‖CheegerJiangNaber.coordinateValue u (curveAt (fun y => X y) hc x b) -
        CheegerJiangNaber.coordinateValue u (curveAt (fun y => X y) hc x a) - (b - a) • v‖ₑ
          ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (b - a) * ∫⁻ x in riemannianBallOf g o R,
        ‖toLp 2 (fun j => g.inner x (gradFun g (u j) x) (gradFun g f x)) - v‖ₑ
          ∂riemannianVolumeMeasure I M g := by
  classical
  dsimp only
  let hc := exists_globalIntegralCurve_of_compactSupport (fun y => X y) X.contMDiff hX
  let Φ := fun s x => curveAt (fun y => X y) hc x s
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o r
  let B := riemannianBallOf g o R
  let U := riemannianBallOf g o S
  let F := fun x => ‖toLp 2 (fun j =>
    g.inner x (gradFun g (u j) x) (gradFun g f x)) - v‖ₑ
  let G := B.indicator F
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hBU : B ⊆ U := riemannianBallOf_mono g o hRS
  have hF : ContinuousOn F B := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
    have hrow : ContinuousOn (fun x => toLp 2 (fun j =>
        g.inner x (gradFun g (u j) x) (gradFun g f x))) U :=
      e.continuous.comp_continuousOn (continuousOn_pi.mpr (fun j =>
        (contMDiffOn_inner_gradFun g hU (hu j) hf).continuousOn))
    exact ((hrow.sub continuousOn_const).enorm).mono hBU
  have hG : Measurable G := hF.measurable_piecewise continuous_const.continuousOn hB.measurableSet
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun tx : ℝ × M => Φ tx.1 tx.2) :=
    contMDiff_curveAt (fun y => X y) X.contMDiff hc
  have htime (s : ℝ) (hs : s ∈ Icc a b) : |s| < T := by
    exact abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le hs.1, hs.2.trans_lt (abs_lt.mp hb).2⟩
  have hpath (s : ℝ) (hs : s ∈ Icc a b) : MapsTo (Φ s) A B := by
    intro x hx
    exact curveAt_mem_riemannianBallOf g X hc hL hbound hx
      ((mul_le_mul_of_nonneg_left (htime s hs).le hL).trans hforward)
  have hp (x : M) (hx : x ∈ A) :
      ‖CheegerJiangNaber.coordinateValue u (Φ b x) -
        CheegerJiangNaber.coordinateValue u (Φ a x) - (b - a) • v‖ₑ ≤
        ∫⁻ s in Icc a b, G (Φ s x) := by
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun s => Φ s x) :=
      (hΦ.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)
    have hv (s : ℝ) (hs : s ∈ Icc a b) :
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun z => Φ z x) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (gradFun g f (Φ s x))) := by
      have hd := curveAt_integralCurve (fun y => X y) hc x s
      change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun z => Φ z x) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ s x))) at hd
      rwa [hgrad _ (hpath s hs hx)] at hd
    have hh := Operator.enorm_tuple_sub_linear_along_gradient_le g hU
      (fun j => (hu j).of_le (by simp)) hab hγ
      (fun s hs => hBU (hpath s hs hx)) hv v
    apply hh.trans_eq
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact (indicator_of_mem (hpath s hs hx) F).symm
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ s in Icc a b, G (Φ s x) ∂volume ∂μ :=
      setLIntegral_mono' hA.measurableSet hp
    _ ≤ ENNReal.ofReal (b - a) * ∫⁻ x in B, G x ∂μ :=
      RicciFlow.MeasureTheory.setLIntegral_occupation_le_of_map_restrict_eq hΦ.continuous.measurable
        (fun s _ =>
          (curveAtDiffeomorph (fun y => X y) X.contMDiff hc s).toHomeomorph.measurableEmbedding)
        (fun s hs => map_compactFlow_restrict_ball_of_divergence_eq_zero_on_ball
          g X hX o hL hT hbackward hbound hdiv (htime s hs)) hpath hG
    _ = _ := by
      congr 1
      apply setLIntegral_congr_fun hB.measurableSet
      intro x hx
      exact indicator_of_mem hx F
end RicciFlow.Geometry
