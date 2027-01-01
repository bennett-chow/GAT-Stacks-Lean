/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedChartLocalTranslations
import RicciFlow.Geometry.Operator.GradientLipschitz
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.Manifold
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

/-! # Metric length of a translated signed height

On a possibly incomplete regular chart the integral curves of a smooth
unit gradient minimize distance between their points for as long as
the curve and its signed translation law stay in the chart.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The given integral curve agrees near each time with the smooth local flow.
This keeps the prescribed trajectory when computing its length. -/
private theorem smooth_on_curve_interval
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J) (curve : IsMIntegralCurveOn γ v J) :
    ContMDiffOn 𝓘(ℝ) I ∞ γ J := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro t ht
  obtain ⟨U, hU, hit, T, pos, Φ, init, smooth, field⟩ :=
    local_flow_jointSmooth_and_integralCurve (fun _ : ℝ => v) (hv.comp contMDiff_snd) t (γ t)
  have near : Ioo (t - T) (t + T) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have other : IsMIntegralCurveAt (Φ (γ t)) v t :=
    Filter.mem_of_superset near (field (γ t) hit)
  have eq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    ((hv (γ t)).of_le (by simp)) (curve.isMIntegralCurveAt (oJ.mem_nhds ht)) other
    (init (γ t) hit).symm
  have pair : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun y : ℝ => (y, γ t)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have localFlow := (smooth.contMDiffAt (prod_mem_nhds near (hU.mem_nhds hit))).comp t pair
  exact (localFlow.congr_of_eventuallyEq eq).contMDiffWithinAt

omit [I.Boundaryless] in
/-- A unit height controls the intrinsic Riemannian distance of any chart,
with no completeness or connectedness hypothesis. -/
theorem closedLine_signed_height_edist_le (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (unit : ∀ x, normGradSqFun g f x = 1) (p q : M) :
    edist (f p) (f q) ≤ riemannianEDistOf g p q := by
  have bound := edist_map_le_of_metric_mfderiv_bound g (C := 1) zero_lt_one
    (hf.of_le (by simp)) (fun x v => norm_mfderiv_le_of_gradient_sq_le g f x (C := 1)
      (by simpa only [gradient_eq_gradFun, normGradSqFun_def, NNReal.coe_one, one_pow]
        using (unit x).le) v) p q
  simpa only [ENNReal.coe_one, one_mul] using bound

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The calibrated curve has intrinsic distance exactly equal to elapsed
parameter on its given interval. -/
theorem closedLine_signed_translation_distance (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (unit : ∀ x, normGradSqFun g f x = 1)
    {γ : ℝ → M} {a b c : ℝ} (curve : IsMIntegralCurveOn γ (gradientFun g f) (Ioo a b))
    (height : ∀ t ∈ Ioo a b, f (γ t) = c + t) (s t : Ioo a b) :
    riemannianEDistOf g (γ s) (γ t) = edist s.val t.val := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  have smooth := smooth_on_curve_interval (fun x => gradientFun_contMDiffAt g (hf x))
    isOpen_Ioo curve
  have ordered (u v : Ioo a b) (huv : u.val ≤ v.val) :
      riemannianEDistOf g (γ u) (γ v) ≤ edist u.val v.val := by
    have band : Icc u.val v.val ⊆ Ioo a b :=
      fun z hz => ⟨u.property.1.trans_le hz.1, hz.2.trans_lt v.property.2⟩
    have length := riemannianEDist_le_pathELength
      ((smooth.of_le (show (1 : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω) by simp)).mono band) rfl rfl huv
    change riemannianEDistOf g (γ u) (γ v) ≤ _ at length
    apply length.trans
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have speed (z : ℝ) (hz : z ∈ Icc u.val v.val) :
        ‖mfderiv 𝓘(ℝ) I γ z (1 : ℝ)‖ₑ = 1 := by
      have der := (curve z (band hz)).hasMFDerivAt (isOpen_Ioo.mem_nhds (band hz))
      rw [der.mfderiv, tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g]
      change ENNReal.ofReal (Real.sqrt (g.inner (γ z) ((1 : ℝ) • gradientFun g f (γ z))
        ((1 : ℝ) • gradientFun g f (γ z)))) = 1
      have hunit : g.inner (γ z) (gradientFun g f (γ z)) (gradientFun g f (γ z)) = 1 := by
        simpa only [gradient_eq_gradFun, normGradSqFun_def] using unit (γ z)
      simp only [one_smul, hunit, Real.sqrt_one, ENNReal.ofReal_one]
    calc
      _ = ∫⁻ _ : ℝ in Icc u.val v.val, (1 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro z hz
        exact speed z hz
      _ ≤ _ := by
        simp only [setLIntegral_const, one_mul, Real.volume_Icc, edist_dist, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, le_refl]
  apply le_antisymm
  · rcases le_total s.val t.val with h | h
    · exact ordered s t h
    · rw [riemannianEDistOf_comm, edist_comm]
      exact ordered t s h
  · have bound := closedLine_signed_height_edist_le g f hf unit (γ s) (γ t)
    simpa only [height s s.property, height t t.property, edist_add_left] using bound

end RicciFlow.VolumeDichotomy
