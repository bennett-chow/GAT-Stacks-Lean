/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.InnerGradientEnergy
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff

/-! # Local gradient energy on actual nested metric balls -/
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

/-- The actual gradient energy on the inner ball and later slab is
controlled by the outer square mass. Both cutoffs are constructed from actual
distance and time; no injectivity or curvature derivatives enter the cost. -/
theorem damped_ball_gradient_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L θ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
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
    (∫ t in c..b, ∫ x in riemannianClosedBallOf q o r, (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      (C * (R - ρ)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a)) *
        (∫ t in a..b, ∫ x in riemannianClosedBallOf q o R, u t x ^ 2
          ∂riemannianVolumeMeasure I M (g t)) := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  obtain ⟨w, hw01, hwone, hwK, _, hw, _, hwgrad⟩ :=
    RicciFlow.Geometry.Metric.exists_compact_ball_distance_cutoff q o hρ.le hρR hK
  have hB : 0 ≤ C * (R - ρ)⁻¹ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hD : 0 ≤ timeCutoffDerivConstant / (c - a) :=
    div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hac.le)
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ tsupport w) :
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ C * (R - ρ)⁻¹ ^ 2 :=
    (inner_gradFun_le_of_metric_lower_bound q (g t) w x C (hlower t ht x (hwK hx))).trans
      (mul_le_mul_of_nonneg_left (hwgrad x) hC.le)
  have hVK : riemannianClosedBallOf q o r ⊆ riemannianClosedBallOf q o R :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hrρ.trans hρR).le)
  have hV := hK.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r) hVK
  have hU : IsOpen (riemannianBallOf q o ρ) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  apply damped_inner_gradient_energy_le q g hg (zero_lt_one.trans_le hL) hθ hB hD
    w hw (fun x => (hw01 x).1) (fun x => (hw01 x).2) hK hwK u du hu hdu hd hpos
    (fun t ht x hx => hlower t ht x (hwK hx))
    (fun t ht x hx => hupper t ht x (hwK hx))
    (fun t ht x hx => hheat t ht x (hwK hx))
    (fun t ht x hx => hvol t ht x (hwK hx)) hgrad
    (contDiff_timeCutoff a c).continuous.continuousOn
    (contDiff_timeCutoffDeriv a c).continuous.continuousOn
    (fun t _ => hasDerivAt_timeCutoff a c t) (timeCutoff_eq_zero a hac)
    (fun t _ => timeCutoff_mem_Icc a c t) (fun t _ => timeCutoffDeriv_le hac t)
    ⟨hac.le, hcb⟩ hU hV
    (fun _ hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hrρ)) ?_
    (fun _ ht => timeCutoff_eq_one_of_le hac ht.1)
  intro x hx
  apply hwone x
  have hd' : (riemannianEDistOf q o x).toReal ≤ (ENNReal.ofReal ρ).toReal :=
    ENNReal.toReal_mono (by simp) hx.le
  simpa only [ENNReal.toReal_ofReal hρ.le] using hd'

end RicciFlow.Analysis.Parabolic
