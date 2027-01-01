import Continuation.SignatureSecondCoefficient.All
import Continuation.SignatureNormalDensity.Leading
import Continuation.SignatureRadialRecursion.WeightedAlong
import Continuation.DiracRadialIntegral.RadialEuler
import Mathlib.Tactic.Module

/-! # The radial two-form heat coefficients in every finite order

This is the actual transport recursion for the connection Laplacian plus its
curvature potential. Its regularity is local at a fixed center. The chosen
neighborhood can depend on the order; no joint-center regularity or remainder
estimate is asserted here.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def coefficientSource (g : SmoothRiemannianMetric I M) (p : M)
    (S : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (v : E) :
    TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
  Real.sqrt (normalJacobian g p v) •
    (rawBundleConnLap g ((LeviCivita g).alternating 2) S (expMap g p v) -
      metricTwoFormCurvaturePotential g (expMap g p v) (S (expMap g p v))).compContinuousLinearMap
      (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap

private def nextCoefficient (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    (S : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ := fun y =>
  (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
    radialTransportAlternatingSection g p
      (radialIntegral n (coefficientSource g p S) (normalChartAt g p y)) y

/-- The actual radial transport coefficients for the two-form Hodge operator,
starting from Jacobian-weighted parallel transport. -/
def radialHeatCoefficientSection (g : SmoothRiemannianMetric I M) (p : M) :
    ℕ → (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →
      ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ
  | 0, a => radialHeatLeadingSection g p a
  | n + 1, a => nextCoefficient g p n (radialHeatCoefficientSection g p n a)

/-- The zeroth coefficient is the previously constructed leading section. -/
@[simp] theorem radialHeatCoefficientSection_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatCoefficientSection g p 0 a = radialHeatLeadingSection g p a := rfl

/-- The recursion retains the exact previously constructed first coefficient. -/
@[simp] theorem radialHeatCoefficientSection_one
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatCoefficientSection g p 1 a = radialHeatFirstSection g p a := rfl

/-- The recursion retains the exact second coefficient used in the curvature calculation. -/
@[simp] theorem radialHeatCoefficientSection_two
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatCoefficientSection g p 2 a = radialHeatSecondSection g p a := rfl

/-- The next coefficient at the center is its actual transport source divided
by its positive order. -/
theorem radialHeatCoefficientSection_succ_center
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatCoefficientSection g p (n + 1) a p =
      (1 / ((n : ℝ) + 1)) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g p n a) p -
          metricTwoFormCurvaturePotential g p (radialHeatCoefficientSection g p n a p)) := by
  have hT : (radialTransportLinearMapAt g p p).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    ext v
    exact radialTransportSection_center g p v
  simp only [radialHeatCoefficientSection, nextCoefficient, normalChartAt_centre,
    radialIntegral_zero, normalJacobian_zero, Real.sqrt_one, inv_one, one_smul,
    radialTransportAlternatingSection_center, coefficientSource]
  erw [expMap_zero, hT]
  simp only [one_div, Nat.cast_add, Nat.cast_one]
  rfl

private theorem source_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (S : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →
      ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hS : ∀ a, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, S a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ expMapC2Radius g p ∧
      ∀ a, ContDiffOn ℝ ∞ (coefficientSource g p (S a)) (Metric.ball 0 r) := by
  obtain ⟨r, hr, hle, h⟩ := radialTransportAlternatingPullback_weighted_contDiffOn g p hU hpU
  refine ⟨r, hr, hle, fun a => ?_⟩
  exact h 2 _ ((contMDiffOn_rawBundleConnLap g ((LeviCivita g).alternating 2)
    inferInstance hU (hS a)).sub_section
      ((metricTwoFormCurvaturePotential g).contMDiff.contMDiffOn.clm_bundle_apply (hS a)))

private theorem next_smooth (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    (S : (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →
      ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    {W : Set M} (hW : IsOpen W) (hpW : p ∈ W)
    (hS : ∀ a, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, S a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) W) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ a, ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, nextCoefficient g p n (S a) y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  obtain ⟨r, hr, hle, hF⟩ := source_smooth g p S hW hpW hS
  obtain ⟨U, hU, hpU, hD, hT⟩ := radialTransportAlternatingSection_contMDiffOn_variable g p
  let V := (normalChartAt g p).source ∩ (normalChartAt g p) ⁻¹' Metric.ball (0 : E) r
  have hV : IsOpen V :=
    (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) r
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self hr
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p) V := by
    apply (normal_chart_at_cont_mdiff_on_infty g p).mono
    intro q hq
    refine ⟨normalChartAt g p q, Metric.ball_subset_ball hle hq.2, ?_⟩
    exact (normalChartAt_symm_apply g p ((normalChartAt g p).map_source hq.1)).symm.trans
      ((normalChartAt g p).left_inv hq.1)
  have hj : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹) V :=
    (contMDiffOn_normalJacobian_inv_sqrt g p).mono
      (fun y hy => ⟨hy.1, Metric.ball_subset_ball hle hy.2⟩)
  refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun y hy => hD hy.1, ?_⟩
  intro a
  have hA := contDiffOn_radialIntegral ⊤ n Metric.isOpen_ball
    ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) (hF a)
  have hAc := hA.contMDiffOn.comp hchart (fun y hy => hy.2)
  exact (hj.mono inter_subset_right).smul_section (hT 2 _ V (⊤ : ℕ∞) hAc)

/-- Each finite coefficient is smooth on one open neighborhood of its center,
with the neighborhood independent of the initial two-form. -/
theorem radialHeatCoefficientSection_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialHeatCoefficientSection g p n a y⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction n with
  | zero =>
    obtain ⟨U, hU, hpU, hD, hs⟩ := radialHeatLeadingSection_contMDiffOn g p
    exact ⟨U, hU, hpU, hD, hs 2⟩
  | succ n ih =>
    obtain ⟨U, hU, hpU, _, hs⟩ := ih
    exact next_smooth g p n (radialHeatCoefficientSection g p n) hU hpU hs

private theorem radial_pullback (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p
      (b.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) y = b
        := by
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

private theorem coefficient_radial (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialHeatCoefficientSection g p (n + 1) a (expMap g p (t • v)) =
      (Real.sqrt (normalJacobian g p (t • (v : E))))⁻¹ •
        radialTransportAlternatingSection g p
          (radialIntegral n (coefficientSource g p (radialHeatCoefficientSection g p n a)) (t •
            (v : E))) (expMap g p (t • v)) := by
  change nextCoefficient g p n (radialHeatCoefficientSection g p n a) _ = _
  unfold nextCoefficient
  erw [normalChartAt_expMap_smul g p (v : E) t
    (ball_subset_normalChartAt_target g p (radial_norm g p hv ht))]
  rfl

private theorem coefficientSource_radial (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radialTransportAlternatingSection g p (coefficientSource g p (radialHeatCoefficientSection g
      p n a) (t • (v : E)))
        (expMap g p (t • v)) =
      Real.sqrt (normalJacobian g p (t • (v : E))) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatCoefficientSection g p n a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatCoefficientSection g p n a (expMap g p (t • v)))) := by
  unfold coefficientSource
  rw [radialTransportAlternatingSection_smul, radial_pullback g p _ (radial_mem g p hv ht)]

private theorem weighted_recurrence {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J w t j k : ℝ) (U D B B' S : F) (hw : w ≠ 0) (hJ : J = w * w)
    (hU : U = w⁻¹ • B) (hD : J • D + (j / 2) • U = w • B')
    (hS : t • B' + k • B = w • S) :
    J • (t • D + k • U) + (t * j / 2) • U = J • S := by
  have hJinv : J * w⁻¹ = w := by rw [hJ, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  calc
    _ = t • (J • D + (j / 2) • U) + k • (J • U) := by module
    _ = (t * w) • B' + k • (J • U) := by rw [hD, smul_smul]
    _ = (t * w) • B' + k • (w • B) := by rw [hU, smul_smul J, hJinv]
    _ = w • (t • B' + k • B) := by module
    _ = w • (w • S) := by rw [hS]
    _ = J • S := by rw [smul_smul, ← hJ]

private theorem coefficient_transport
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius g p)
    {r : ℝ} (hF : ContDiffOn ℝ ∞ (coefficientSource g p (radialHeatCoefficientSection g p n a))
      (Metric.ball 0 r))
    (hvr : ‖(v : E)‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normalJacobian g p (t • (v : E)) •
        (t • ((LeviCivita g).alternating 2).derivAlongWithin
            (fun s => expMap g p (s • v))
            (fun s => radialHeatCoefficientSection g p (n + 1) a (expMap g p (s • v)))
            (Icc (0 : ℝ) 1) t +
          ((n : ℝ) + 1) • radialHeatCoefficientSection g p (n + 1) a (expMap g p (t • v))) +
      (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
        (Icc (0 : ℝ) 1) t / 2) •
        radialHeatCoefficientSection g p (n + 1) a (expMap g p (t • v)) =
      normalJacobian g p (t • (v : E)) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatCoefficientSection g p n a) (expMap g p (t • v)) -
          metricTwoFormCurvaturePotential g (expMap g p (t • v))
            (radialHeatCoefficientSection g p n a (expMap g p (t • v)))) := by
  let A : ℝ → TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
    fun s => radialIntegral n (coefficientSource g p (radialHeatCoefficientSection g p n a)) (s •
      (v : E))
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
  have hAd : DifferentiableAt ℝ (radialIntegral n (coefficientSource g p
    (radialHeatCoefficientSection g p n a))) (t • (v : E)) :=
    ((contDiffOn_radialIntegral ⊤ n Metric.isOpen_ball hstar hF).contDiffAt
      (Metric.isOpen_ball.mem_nhds htv)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A t := by
    convert hAd.comp t
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • (v : E)) t) using 1
    rfl
  have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
  have hAderiv := hA.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have heuler := smul_deriv_radialIntegral_smul_add n Metric.isOpen_ball hstar
    hF.continuousOn (v : E) t htv
  have hsource :
      t • radialTransportAlternatingSection g p (derivWithin A (Icc (0 : ℝ) 1) t)
          (expMap g p (t • v)) +
        ((n : ℝ) + 1) • radialTransportAlternatingSection g p (A t) (expMap g p (t • v)) =
      w • (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatCoefficientSection g p n a) (expMap g p (t • v)) -
        metricTwoFormCurvaturePotential g (expMap g p (t • v))
          (radialHeatCoefficientSection g p n a (expMap g p (t • v)))) := by
    rw [hAderiv]
    have he := congrArg (fun b => radialTransportAlternatingSection g p b (expMap g p (t • v)))
      heuler
    simp only [radialTransportAlternatingSection_add, radialTransportAlternatingSection_smul] at he
    convert he.trans (coefficientSource_radial g p n hv a ht) using 1
    rfl
  have hweighted := radialTransportAlternatingSection_derivAlongWithin_jacobianWeight
    g p hv ht hA.differentiableWithinAt
  rw [← ((LeviCivita g).alternating 2).derivAlongWithin_congr
    (fun s hs => coefficient_radial g p n hv a hs) (coefficient_radial g p n hv a ht),
    ← coefficient_radial g p n hv a ht] at hweighted
  exact weighted_recurrence (J t) w t (derivWithin J (Icc (0 : ℝ) 1) t) ((n : ℝ) + 1)
    _ _ _ _ _ hw hsq (coefficient_radial g p n hv a ht) hweighted hsource


/-- Every next coefficient solves the actual radial transport equation on a
positive ball, with both time endpoints included and one radius for all initial
two-forms. The radius may depend on the center and coefficient order. -/
theorem radialHeatCoefficientSection_transport
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
      (v : TangentSpace I p), ‖(v : E)‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      normalJacobian g p (t • (v : E)) •
          (t • ((LeviCivita g).alternating 2).derivAlongWithin
              (fun s => expMap g p (s • v))
              (fun s => radialHeatCoefficientSection g p (n + 1) a (expMap g p (s • v)))
              (Icc (0 : ℝ) 1) t +
            ((n : ℝ) + 1) • radialHeatCoefficientSection g p (n + 1) a (expMap g p (t • v))) +
        (t * derivWithin (fun s : ℝ => normalJacobian g p (s • (v : E)))
          (Icc (0 : ℝ) 1) t / 2) •
          radialHeatCoefficientSection g p (n + 1) a (expMap g p (t • v)) =
        normalJacobian g p (t • (v : E)) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatCoefficientSection g p n a) (expMap g p (t • v)) -
            metricTwoFormCurvaturePotential g (expMap g p (t • v))
              (radialHeatCoefficientSection g p n a (expMap g p (t • v)))) := by
  obtain ⟨U, hU, hpU, _, hS⟩ := radialHeatCoefficientSection_contMDiffOn g p n
  obtain ⟨r, hr, _, hF⟩ := source_smooth g p (radialHeatCoefficientSection g p n) hU hpU hS
  refine ⟨min r (radialRadius g p), lt_min hr (radialRadius_pos g p), ?_⟩
  intro a v hv t ht
  exact coefficient_transport g p n a (lt_of_lt_of_le hv (min_le_right _ _))
    (hF a) (lt_of_lt_of_le hv (min_le_left _ _)) ht

end IndexTheory
