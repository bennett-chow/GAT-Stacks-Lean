/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedInnerCylinderGain
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual damped-power energy in the fixed reference geometry -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual inner-ball higher moments follow from the damped subsolution,
local geometric Sobolev input and metric comparisons. The intrinsic spatial
cutoff and smooth temporal cutoff are constructed, and their radius/time-gap
costs are explicit. No cutoff, energy bound or gained integrability is assumed. -/
theorem damped_ball_cylinder_gain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L p θ ν S κ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hp : 1 ≤ p) (hθ : 0 ≤ θ)
    (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ (p * (2 + 4 / ν)))
      (Icc c b ×ˢ riemannianClosedBallOf q o r)
      (volume.prod (riemannianVolumeMeasure I M q)) ∧
    (∫ z in Icc c b ×ˢ riemannianClosedBallOf q o r, u z.1 z.2 ^ (p * (2 + 4 / ν))
      ∂volume.prod (riemannianVolumeMeasure I M q)) ≤
      S * (1 / 2 + κ * (b - a)) *
        ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
          (2 * (C * (R - r)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a))) *
          Real.sqrt (L ^ Module.finrank ℝ E) *
            (∫ t in a..b, ∫ x in riemannianClosedBallOf q o R, (u t x ^ p) ^ 2
              ∂riemannianVolumeMeasure I M q)) ^ (1 + 2 / ν) := by
  obtain ⟨w, hw01, hwone, hwK, _, hw, _, hwgrad⟩ :=
    RicciFlow.Geometry.Metric.exists_compact_ball_distance_cutoff q o hr hrR hK
  have hB : 0 ≤ C * (R - r)⁻¹ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hD : 0 ≤ timeCutoffDerivConstant / (c - a) :=
    div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hac.le)
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ tsupport w) :
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ C * (R - r)⁻¹ ^ 2 :=
    (inner_gradFun_le_of_metric_lower_bound q (g t) w x C (hlower t ht x (hwK hx))).trans
      (mul_le_mul_of_nonneg_left (hwgrad x) hC.le)
  have hinner : MeasurableSet (riemannianClosedBallOf q o r) :=
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r).measurableSet
  apply damped_power_inner_cylinder_gain q g (hac.le.trans hcb) hg hC hL hp hθ hB hD hν hS hκ
    hU hsob w hw (fun x => (hw01 x).1) (fun x => (hw01 x).2) (hwK.trans hKU)
    hK hwK u du hu hdu hd hpos hlower hupper
    (fun t ht x hx => hheat t ht x (hwK hx)) (fun t ht x hx => hvol t ht x (hwK hx)) hgrad
    (contDiff_timeCutoff a c).continuous.continuousOn
    (contDiff_timeCutoffDeriv a c).continuous.continuousOn
    (fun t _ => hasDerivAt_timeCutoff a c t) (timeCutoff_eq_zero a hac)
    (fun t _ => timeCutoff_mem_Icc a c t) (fun t _ => timeCutoffDeriv_le hac t)
    ⟨hac.le, hcb⟩ hinner (fun _ ht => timeCutoff_eq_one_of_le hac ht.1)
  intro x hx
  apply hwone x
  have hd : (riemannianEDistOf q o x).toReal ≤ (ENNReal.ofReal r).toReal :=
    ENNReal.toReal_mono (by simp) hx
  simpa only [ENNReal.toReal_ofReal hr] using hd

end RicciFlow.Analysis.Parabolic
