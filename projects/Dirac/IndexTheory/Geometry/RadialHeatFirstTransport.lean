import IndexTheory.Geometry.RadialHeatFirstSection
import IndexTheory.Analysis.RadialIntegralTransport
import IndexTheory.Connection.AlongCurveScalarProduct

/-! # The actual first radial heat transport equation -/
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

private def firstSource (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E) :
    TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
  Real.sqrt (normalJacobian g p v) •
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from v)) -
      metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from v))
        (radialHeatLeadingSection g p a (expMap g p (show TangentSpace I p from v)))).compContinuousLinearMap
        (radialTransportLinearMapAt g p (expMap g p (show TangentSpace I p from v))).toContinuousLinearMap

private theorem radial_smul (g : SmoothRiemannianMetric I M) (p y : M)
    (c : ℝ) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p (c • a) y =
      c • radialTransportAlternatingSection g p a y := by
  classical
  unfold radialTransportAlternatingSection
  split
  · ext w
    rfl
  · exact (smul_zero c).symm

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

private theorem first_radial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialHeatFirstSection g p a (expMap g p (t • v)) =
      (Real.sqrt (normalJacobian g p (t • (v : E))))⁻¹ •
        radialTransportAlternatingSection g p
          (radialIntegral 0 (firstSource g p a) (t • (v : E))) (expMap g p (t • v)) := by
  unfold radialHeatFirstSection
  erw [normalChartAt_expMap_smul g p (v : E) t
    (ball_subset_normalChartAt_target g p (radial_norm g p hv ht))]
  rfl

private theorem firstSource_radial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialTransportAlternatingSection g p (firstSource g p a (t • (v : E)))
        (expMap g p (t • v)) =
      Real.sqrt (normalJacobian g p (t • (v : E))) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatLeadingSection g p a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatLeadingSection g p a (expMap g p (t • v)))) := by
  unfold firstSource
  rw [radial_smul, radial_pullback g p _ (radial_mem g p hv ht)]

private theorem first_transport_weighted
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {r : ℝ} (hF : ContDiffOn ℝ ∞ (firstSource g p a) (Metric.ball 0 r))
    (hvr : ‖(v : E)‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((LeviCivita g).alternating 2).derivAlongWithin (fun s => expMap g p (s • v))
      (fun s => s • (Real.sqrt (normalJacobian g p (s • (v : E))) •
        radialHeatFirstSection g p a (expMap g p (s • v)))) (Icc (0 : ℝ) 1) t =
      Real.sqrt (normalJacobian g p (t • (v : E))) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatLeadingSection g p a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatLeadingSection g p a (expMap g p (t • v)))) := by
  let A : ℝ → TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => radialIntegral 0 (firstSource g p a) (s • (v : E))
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hvr
  have hstar := (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have htv : t • (v : E) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hvr
  have hAd : DifferentiableAt ℝ (radialIntegral 0 (firstSource g p a)) (t • (v : E)) :=
    ((contDiffOn_radialIntegral ⊤ 0 Metric.isOpen_ball hstar hF).contDiffAt
      (Metric.isOpen_ball.mem_nhds htv)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A t := by
    convert hAd.comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • (v : E)) t) using 1
    rfl
  have heuler := smul_deriv_radialIntegral_smul_add 0 Metric.isOpen_ball hstar
    (hF.of_le (by simp)) (v : E) t htv
  have hd : HasDerivAt (fun s : ℝ => s • A s) (firstSource g p a (t • (v : E))) t := by
    have hd₀ := (hasDerivAt_id t).smul hA.hasDerivAt
    convert hd₀ using 1
    · rfl
    · simp only [Nat.cast_zero, zero_add, one_smul] at heuler
      convert heuler.symm using 1
      · rfl
      · erw [one_smul]
        rfl
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      s • (Real.sqrt (normalJacobian g p (s • (v : E))) •
        radialHeatFirstSection g p a (expMap g p (s • v))) =
      radialTransportAlternatingSection g p (s • A s) (expMap g p (s • v)) := by
    have hw : Real.sqrt (normalJacobian g p (s • (v : E))) ≠ 0 :=
      (Real.sqrt_pos.mpr (normalJacobian_pos g p
        (mem_expMapDiffeo_source_of_norm_lt_radius g p (radial_norm g p hv hs)))).ne'
    rw [first_radial g p hv a hs]
    simp only [smul_smul, mul_inv_cancel₀ hw, mul_one]
    exact (radial_smul g p _ s (A s)).symm
  rw [((LeviCivita g).alternating 2).derivAlongWithin_congr heq (heq t ht),
    radialTransportAlternatingSection_derivAlongWithin_variable g p hv ht
      hd.differentiableAt.differentiableWithinAt,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)]
  exact firstSource_radial g p hv a ht

private theorem first_transport
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {r : ℝ} (hF : ContDiffOn ℝ ∞ (firstSource g p a) (Metric.ball 0 r))
    (hvr : ‖(v : E)‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normalJacobian g p (t • (v : E)) •
        (t • ((LeviCivita g).alternating 2).derivAlongWithin
            (fun s => expMap g p (s • v))
            (fun s => radialHeatFirstSection g p a (expMap g p (s • v)))
            (Icc (0 : ℝ) 1) t +
          radialHeatFirstSection g p a (expMap g p (t • v))) +
      (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
        (Icc (0 : ℝ) 1) t / 2) •
        radialHeatFirstSection g p a (expMap g p (t • v)) =
      normalJacobian g p (t • (v : E)) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatLeadingSection g p a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatLeadingSection g p a (expMap g p (t • v)))) := by
  let J : ℝ → ℝ := fun s => normalJacobian g p (s • (v : E))
  let w : ℝ := Real.sqrt (J t)
  let A : ℝ → TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => radialIntegral 0 (firstSource g p a) (s • (v : E))
  have hpos : 0 < J t := normalJacobian_pos g p
    (mem_expMapDiffeo_source_of_norm_lt_radius g p (radial_norm g p hv ht))
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : w ^ 2 = J t := Real.sq_sqrt hpos.le
  have hJ : DifferentiableAt ℝ J t := by
    have hn : t • (v : E) ∈ Metric.ball 0 (expMapC2Radius g p) := by
      simpa only [Metric.mem_ball, dist_zero_right] using radial_norm g p hv ht
    have h := (contDiffOn_normalJacobian g p).contDiffAt (Metric.isOpen_ball.mem_nhds hn)
    exact (h.comp t (contDiff_id.smul contDiff_const).contDiffAt).differentiableAt (by simp)
  have htv : t • (v : E) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hvr
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hvr
  have hAd : DifferentiableAt ℝ (radialIntegral 0 (firstSource g p a)) (t • (v : E)) :=
    ((contDiffOn_radialIntegral ⊤ 0 Metric.isOpen_ball
      ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) hF).contDiffAt
      (Metric.isOpen_ball.mem_nhds htv)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A t := by
    convert hAd.comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • (v : E)) t) using 1
    rfl
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hJ.hasDerivAt
  have hinput : DifferentiableWithinAt ℝ (fun s => (Real.sqrt (J s))⁻¹ • A s)
      (Icc (0 : ℝ) 1) t :=
    ((hsqrt.inv hw).differentiableAt.smul hA).differentiableWithinAt
  have hU := radialTransportAlternatingSection_mdifferentiableWithinAt_variable
    g p hv ht hinput
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      radialHeatFirstSection g p a (expMap g p (s • v)) =
        radialTransportAlternatingSection g p ((Real.sqrt (J s))⁻¹ • A s)
          (expMap g p (s • v)) := by
    rw [first_radial g p hv a hs, radial_smul]
  have hU' := hU.congr_of_mem (fun s hs => congrArg
    (fun z => (⟨expMap g p (s • v), z⟩ :
      TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (heq s hs)) ht
  have hd := (hasDerivAt_id t).mul hsqrt
  have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
  have hderiv := hd.hasDerivWithinAt.derivWithin huniq
  change derivWithin (fun s : ℝ => s * Real.sqrt (J s)) (Icc (0 : ℝ) 1) t =
    1 * w + t * (1 / (2 * w) * deriv J t) at hderiv
  have hJderiv := hJ.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have hweighted := first_transport_weighted g p a hv hF hvr ht
  simp only [smul_smul] at hweighted
  erw [CovariantDerivative.derivAlongWithin_smul _
    hd.differentiableAt.differentiableWithinAt hU'] at hweighted
  change (t * w) • _ +
    derivWithin (fun s : ℝ => s * Real.sqrt (J s)) (Icc (0 : ℝ) 1) t • _ = w • _ at hweighted
  rw [hderiv] at hweighted
  simp only [one_mul] at hweighted
  have hm := congrArg (fun z => w • z) hweighted
  simp only [smul_add, smul_smul] at hm
  have hc₁ : w * (t * w) = J t * t := by rw [← hsq]; ring
  have hc₂ : w * (w + t * (1 / (2 * w) * deriv J t)) =
      J t + t * deriv J t / 2 := by rw [← hsq]; field_simp [hw]
  have hc₃ : w * w = J t := by nlinarith [hsq]
  rw [hc₁, hc₂, hc₃, add_smul] at hm
  rw [hJderiv, smul_add, smul_smul]
  simpa only [add_assoc] using hm

/-- The actual first coefficient solves its covariant radial transport equation
on a radius chosen before the initial form. The division-free equation includes
the center and both endpoints of every controlled radial segment. -/
theorem radialHeatFirstSection_transport
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : TangentSpace I p), ‖(v : E)‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      normalJacobian g p (t • (v : E)) •
          (t • ((LeviCivita g).alternating 2).derivAlongWithin
              (fun s => expMap g p (s • v))
              (fun s => radialHeatFirstSection g p a (expMap g p (s • v)))
              (Icc (0 : ℝ) 1) t +
            radialHeatFirstSection g p a (expMap g p (t • v))) +
        (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
          (Icc (0 : ℝ) 1) t / 2) •
          radialHeatFirstSection g p a (expMap g p (t • v)) =
        normalJacobian g p (t • (v : E)) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatLeadingSection g p a) (expMap g p (t • v)) -
            metricTwoFormCurvaturePotential g (expMap g p (t • v))
              (radialHeatLeadingSection g p a (expMap g p (t • v)))) := by
  obtain ⟨r, hr, _, hF⟩ := radialHeatLeadingSection_weighted_source_contDiffOn g p
  refine ⟨min r (radialRadius g p), lt_min hr (radialRadius_pos g p), ?_⟩
  intro a v hv t ht
  exact first_transport g p a (lt_of_lt_of_le hv (min_le_right _ _))
    (hF a) (lt_of_lt_of_le hv (min_le_left _ _)) ht

end IndexTheory
