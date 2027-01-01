import IndexTheory.Geometry.RadialHeatSecondSection
import IndexTheory.Connection.RadialAlternatingWeightedTransport
import Mathlib.Tactic.Module
import IndexTheory.Analysis.RadialIntegralTransport
import IndexTheory.Connection.AlongCurveScalarProduct

/-! # The actual second radial heat transport equation -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def secondSource (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E) :
    TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
  Real.sqrt (normalJacobian g p v) •
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatFirstSection g p a) (expMap g p (show TangentSpace I p from v)) -
      metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from v))
        (radialHeatFirstSection g p a (expMap g p (show TangentSpace I p from v)))).compContinuousLinearMap
        (radialTransportLinearMapAt g p (expMap g p (show TangentSpace I p from v))).toContinuousLinearMap

private theorem radial_pullback (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p
      (b.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) y = b := by
  ext w
  choose u hu using fun i => radialTransportLinearMapAt_surjective g p y hy (w i)
  have hw : (fun i => radialTransportSection g p (u i) y) = w := funext hu
  rw [← hw, radialTransportAlternatingSection_apply_radial g p y _ hy]
  rfl

private theorem radial_norm (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • (v : E)‖ < expMapC2Radius g p :=
  norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem radial_mem (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    expMap g p (t • v) ∈ radialTransportSectionDomain g p := by
  have hn := radial_norm g p hv ht
  have hr : ‖t • (v : E)‖ < radialRadius g p := by
    calc
      ‖t • (v : E)‖ = t * ‖(v : E)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ‖(v : E)‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ < _ := hv
  refine ⟨expMap_mem_normalChartAt_source_of_norm_lt_radialRadius g p hn, ?_⟩
  erw [normalChartAt_expMap_smul g p (v : E) t (ball_subset_normalChartAt_target g p hn)]
  exact hr

private theorem second_radial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialHeatSecondSection g p a (expMap g p (t • v)) =
      (Real.sqrt (normalJacobian g p (t • (v : E))))⁻¹ •
        radialTransportAlternatingSection g p
          (radialIntegral 1 (secondSource g p a) (t • (v : E))) (expMap g p (t • v)) := by
  unfold radialHeatSecondSection
  erw [normalChartAt_expMap_smul g p (v : E) t
    (ball_subset_normalChartAt_target g p (radial_norm g p hv ht))]
  rfl

private theorem secondSource_radial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialTransportAlternatingSection g p (secondSource g p a (t • (v : E)))
        (expMap g p (t • v)) =
      Real.sqrt (normalJacobian g p (t • (v : E))) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatFirstSection g p a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatFirstSection g p a (expMap g p (t • v)))) := by
  unfold secondSource
  rw [radialTransportAlternatingSection_smul, radial_pullback g p _ (radial_mem g p hv ht)]

private theorem weighted_recurrence {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J w t j : ℝ) (U D B B' S : F) (hw : w ≠ 0) (hJ : J = w * w)
    (hU : U = w⁻¹ • B) (hD : J • D + (j / 2) • U = w • B')
    (hS : t • B' + (2 : ℝ) • B = w • S) :
    J • (t • D + (2 : ℝ) • U) + (t * j / 2) • U = J • S := by
  have hJinv : J * w⁻¹ = w := by rw [hJ, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  calc
    _ = t • (J • D + (j / 2) • U) + (2 : ℝ) • (J • U) := by module
    _ = (t * w) • B' + (2 : ℝ) • (J • U) := by rw [hD, smul_smul]
    _ = (t * w) • B' + (2 : ℝ) • (w • B) := by rw [hU, smul_smul J, hJinv]
    _ = w • (t • B' + (2 : ℝ) • B) := by module
    _ = w • (w • S) := by rw [hS]
    _ = J • S := by rw [smul_smul, ← hJ]

private theorem second_transport
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {r : ℝ} (hF : ContDiffOn ℝ ∞ (secondSource g p a) (Metric.ball 0 r))
    (hvr : ‖(v : E)‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normalJacobian g p (t • (v : E)) •
        (t • ((LeviCivita g).alternating 2).derivAlongWithin
            (fun s => expMap g p (s • v))
            (fun s => radialHeatSecondSection g p a (expMap g p (s • v)))
            (Icc (0 : ℝ) 1) t +
          (2 : ℝ) • radialHeatSecondSection g p a (expMap g p (t • v))) +
      (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
        (Icc (0 : ℝ) 1) t / 2) •
        radialHeatSecondSection g p a (expMap g p (t • v)) =
      normalJacobian g p (t • (v : E)) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatFirstSection g p a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatFirstSection g p a (expMap g p (t • v)))) := by
  let A : ℝ → TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => radialIntegral 1 (secondSource g p a) (s • (v : E))
  let J : ℝ → ℝ := fun s => normalJacobian g p (s • (v : E))
  let w : ℝ := Real.sqrt (J t)
  have hpos : 0 < J t := normalJacobian_pos g p
    (mem_expMapDiffeo_source_of_norm_lt_radius g p (radial_norm g p hv ht))
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : J t = w * w := by simpa only [pow_two] using (Real.sq_sqrt hpos.le).symm
  have htv : t • (v : E) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hvr
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hvr
  have hstar := (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have hAd : DifferentiableAt ℝ (radialIntegral 1 (secondSource g p a)) (t • (v : E)) :=
    ((contDiffOn_radialIntegral ⊤ 1 Metric.isOpen_ball hstar hF).contDiffAt
      (Metric.isOpen_ball.mem_nhds htv)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A t := by
    convert hAd.comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • (v : E)) t) using 1
    rfl
  have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
  have hAderiv := hA.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have heuler := smul_deriv_radialIntegral_smul_add 1 Metric.isOpen_ball hstar
    (hF.of_le (by simp)) (v : E) t htv
  have hsource :
      t • radialTransportAlternatingSection g p (derivWithin A (Icc (0 : ℝ) 1) t)
          (expMap g p (t • v)) +
        (2 : ℝ) • radialTransportAlternatingSection g p (A t) (expMap g p (t • v)) =
      w • (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatFirstSection g p a) (expMap g p (t • v)) -
        metricTwoFormCurvaturePotential g (expMap g p (t • v))
          (radialHeatFirstSection g p a (expMap g p (t • v)))) := by
    rw [hAderiv]
    have he := congrArg (fun b => radialTransportAlternatingSection g p b (expMap g p (t • v))) heuler
    simp only [radialTransportAlternatingSection_add, radialTransportAlternatingSection_smul] at he
    norm_num only [Nat.cast_one] at he
    convert he.trans (secondSource_radial g p hv a ht) using 1
    rfl
  have hweighted := radialTransportAlternatingSection_derivAlongWithin_jacobianWeight
    g p hv ht hA.differentiableWithinAt
  rw [← ((LeviCivita g).alternating 2).derivAlongWithin_congr
    (fun s hs => second_radial g p hv a hs) (second_radial g p hv a ht),
    ← second_radial g p hv a ht] at hweighted
  exact weighted_recurrence (J t) w t (derivWithin J (Icc (0 : ℝ) 1) t)
    _ _ _ _ _ hw hsq (second_radial g p hv a ht) hweighted hsource

/-- The actual second coefficient solves its radial transport equation, with a
single positive radius for all initial two-forms and both endpoints included. -/
theorem radialHeatSecondSection_transport
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : TangentSpace I p), ‖(v : E)‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      normalJacobian g p (t • (v : E)) •
          (t • ((LeviCivita g).alternating 2).derivAlongWithin
              (fun s => expMap g p (s • v))
              (fun s => radialHeatSecondSection g p a (expMap g p (s • v)))
              (Icc (0 : ℝ) 1) t +
            (2 : ℝ) • radialHeatSecondSection g p a (expMap g p (t • v))) +
        (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
          (Icc (0 : ℝ) 1) t / 2) •
          radialHeatSecondSection g p a (expMap g p (t • v)) =
        normalJacobian g p (t • (v : E)) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatFirstSection g p a) (expMap g p (t • v)) -
            metricTwoFormCurvaturePotential g (expMap g p (t • v))
              (radialHeatFirstSection g p a (expMap g p (t • v)))) := by
  obtain ⟨r, hr, _, hF⟩ := radialHeatFirstSection_weighted_source_contDiffOn g p
  refine ⟨min r (radialRadius g p), lt_min hr (radialRadius_pos g p), ?_⟩
  intro a v hv t ht
  exact second_transport g p a (lt_of_lt_of_le hv (min_le_right _ _))
    (hF a) (lt_of_lt_of_le hv (min_le_left _ _)) ht

end IndexTheory
