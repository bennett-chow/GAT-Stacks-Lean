/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.IteratedCovariantDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.QuantitativePinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PinchingBootstrap

/-! # Improved gradient and Hessian bounds for scalar curvature

On the normal end, the contracted Bianchi identity bounds the horizontal
gradient by the derivative of the cylindrical deviation. Interpolation with
the higher parabolic curvature bounds then improves the Hessian estimate.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)

/-- Convert the source estimates in all gradient-adapted frames to the true norm
of the covariant scalar differential. -/
theorem NormalSourceDecay.scalar_gradient {a : ℝ} (H : C.NormalSourceDecay a)
    (hs : PositiveSolitonChart g f)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0)) :
    PotentialJetDecay g f (scalarCurvatureTensor g) 1 (1 + a) := by
  obtain ⟨K, hK, hbound⟩ := H
  refine ⟨2 * K, by positivity, ?_⟩
  apply eventually_comap.mpr
  suffices hp : ∀ᶠ x in L∞, covariantJetSize g (scalarCurvatureTensor g) 1 (C.chart x) ≤
      2 * K * (f (C.chart x)) ^ (-(1 + a)) by
    obtain ⟨s, h⟩ := C.tail_to_potential (P := fun y => covariantJetSize g
      (scalarCurvatureTensor g) 1 y ≤ 2 * K * (f y) ^ (-(1 + a))) hp
    exact (eventually_ge_atTop s).mono fun _ hr p he => h p (he ▸ hr)
  filter_upwards [hbound, hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    tendsto_comap.eventually_gt_atTop C.start] with x hx hRx hstart
  let y := C.chart x
  let r := ‖x‖
  have hr : 0 < r := C.start_pos.trans hstart
  have hpot : f y = r := C.potential_eq x ((C.source_iff x).mpr hstart)
  let X := gradFun g f y
  have hham := hs.hamilton y
  have hX : X ≠ 0 := by
    intro hz
    change metricScalarAt g y + g.inner y X X = 1 at hham
    rw [hz, map_zero] at hham
    change metricScalarAt g y + 0 = 1 at hham
    linarith
  obtain ⟨q, e, hq, hq₂, he, hXe⟩ := BryantComparison.exists_gradient_frame (g := g) (f := f) y hX
  have hqhalf : 1/2 ≤ q := by
    by_contra! h
    have hh := mul_self_lt_mul_self hq.le h
    nlinarith only [hh, hham, hRx, hq₂]
  have hb := (hx q e hqhalf he hXe).1
  let A := iterCov g 0 (scalarCurvatureTensor g) 1 y
  let B := K * r ^ (-(1 + a))
  have hB : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg hr.le _)
  have hnorm := normSq0S_le_card_of_component_bound g y 1 e
    (metricInverseInBasis_of_orthonormal g e he) A B hB fun slots => ?_
  · have hcard : Fintype.card (Fin 1 → Fin 4) = 4 := by norm_num [Fintype.card_fun]
    rw [hcard] at hnorm
    change √(normSq0S g y 1 A) ≤ 2 * K * (f y) ^ (-(1 + a))
    rw [hpot, mul_assoc]
    apply (Real.sqrt_le_sqrt hnorm).trans_eq
    norm_num only [Nat.cast_ofNat]
    rw [show 4 * B ^ 2 = (2 * B)^2 by ring, Real.sqrt_sq (by positivity)]
  · rw [component0S_apply]
    have same : (fun i : Fin 1 => e (slots i)) = fun _ => e (slots 0) := by
      funext i; exact congrArg (fun j => e (slots j)) (Subsingleton.elim i 0)
    rw [same]
    change |iterCov g 0 (scalarCurvatureTensor g) 1 y (fun _ => e (slots 0))| ≤ B
    rw [scalarCurvatureTensor_covStep_apply]
    apply (mul_le_mul_iff_right₀ hr).mp
    apply (hb (slots 0)).trans_eq
    change K * r ^ (-a) = r * (K * r ^ (-(1 + a)))
    rw [mul_left_comm, mul_comm r, ← Real.rpow_add_one hr.ne']
    congr 2
    ring

/-- The scalar Hessian gains one eighth of a power over its parabolic bound. -/
theorem scalar_hessian_decay_of_cylindrical_curvature (hs : PositiveSolitonChart g f)
    (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    PotentialJetDecay g f (scalarCurvatureTensor g) 2 (17 / 8) := by
  have hdev := C.brendleDeviation_gradient_of_half_power hs hc
    (C.brendleDeviation_half_power_of_cylindrical_curvature hs hf hc hR hlap hric)
  have hsrc := C.normalSourceDecay_three_quarters_of_deviation_gradient hs hc hR hdev
  have h₁ := hsrc.scalar_gradient C hs hR
  have hscale := endScaleJets_of_normSq C (hc.scalar_covariant_decay C)
  have h₃ : PotentialJetDecay g f (scalarCurvatureTensor g) 3 (5 / 2) := by
    convert hscale.potentialJetDecay 3 using 1; norm_num
  have h₄ : PotentialJetDecay g f (scalarCurvatureTensor g) 4 3 := by
    convert hscale.potentialJetDecay 4 using 1; norm_num
  have h := C.interpolate_potentialJetDecay hs _ 1 (p := 1 + 3/4) (q := 5/2) (z := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h₁ h₃ h₄
  convert h using 1; norm_num

/-- The four-dimensional trace inequality for the scalar Laplacian in the
intrinsic covariant tensor norm. -/
theorem abs_scalar_laplacian_le_hessian (g : SmoothRiemannianMetric I₄ M) (x : M) :
    |ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ x| ≤
      2 * covariantJetSize g (scalarCurvatureTensor g) 2 x := by
  let R := metricScalarAt g
  let A := scalarCurvatureTensor g
  let H := hessianSec (LeviCivita g) (metricCov_smooth g) R (metricScalar_smooth g)
  have hH : iterCov g 0 A 2 = H :=
    Perelman.CanonicalNeighborhood.iterCov_zeroTensor_two_eq_hessianSec g A R
      (metricScalar_smooth g) (fun p => scalarCurvatureTensor_apply p _)
  have ht : ΔG g ⟨R, metricScalar_smooth g⟩ x = metricTracePair0SAt g (H x) := by
    rw [← laplacian_levi_eq g (metricScalar_smooth g) x]
    simpa only [ScalarLaplacianRealizesTraceAt, traceFirstTwo_elim0] using
      (scalarLap_smooth (LeviCivita g) (metricCov_smooth g) g
        (leviCivitaConnectionOfMetric_isMetricCompatible g) R (metricScalar_smooth g) (x := x))
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hb := metricTracePair0SAt_sq_le_card_mul_normSq0S g e _
    (metricInverseInBasis_of_orthonormal g e he) (H x)
  rw [← ht] at hb
  have hdim : Module.finrank ℝ (TangentSpace I₄ x) = 4 := by
    change Module.finrank ℝ (Euc 4) = 4
    simp
  simp only [Fintype.card_fin, hdim, Nat.cast_ofNat] at hb
  change |ΔG g ⟨R, metricScalar_smooth g⟩ x| ≤ 2 * √(normSq0S g x 2 (iterCov g 0 A 2 x))
  rw [hH]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (normSq0S_nonneg ..)]
  norm_num only at *
  exact hb

end BryantBlueprint.NormalEndChart
