/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PinchingBootstrap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ScalarOscillation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.SixRotations

/-! # Angular variation of scalar curvature at the strict power -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The strict bound holds on every horizontal vector, with its intrinsic length. -/
theorem horizontal_scalar_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ V : TangentSpace I₄ (C.chart x),
      g.inner _ (gradFun g f (C.chart x)) V = 0 →
      |mvfderiv I₄ (metricScalarAt g) (C.chart x) V| ≤
        K * ‖x‖ ^ (-(129 / 64 : ℝ)) * √(g.inner (C.chart x) V V) := by
  obtain ⟨K,hK,hK'⟩ := C.horizontal_scalar_frame_decay hs he
    (C.brendleDeviation_gradient_strict hs he hf)
  refine ⟨4*K,by positivity,?_⟩
  have hzero := C.scalar_zero_of_leading he.scalar_leading
  filter_upwards [hK',hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with x hx hR V hV
  let y := C.chart x
  let d := mvfderiv I₄ (metricScalarAt g) y
  let X := gradFun g f y
  have hnorm : 1/2 ≤ g.inner y X X := by linarith only [hs.hamilton y,hR]
  have hX : X ≠ 0 := by
    intro hz; rw [hz,map_zero] at hnorm; norm_num at hnorm
  obtain ⟨q,e,hq,_,hON,hXe⟩ := BryantComparison.exists_gradient_frame (g := g) (f := f) y hX
  have h₀ : g.inner y V (e 0) = 0 := by
    rw [hXe,(g.inner y).map_smul,smul_apply,smul_eq_mul] at hV
    rw [g.symm y V (e 0)]
    exact (mul_eq_zero.mp hV).resolve_left hq.ne'
  let N := √(g.inner y V V)
  let S := K*‖x‖^(-(129/64 : ℝ))
  have hS : 0 ≤ S := mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
  have hcomp (i) : |g.inner y V (e i)| ≤ N := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (metric_inner_self_nonneg ..)]
    have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g y V (e i)
    simpa only [hON i i,ite_true,mul_one] using hcs
  have hsum : d V = ∑ i, g.inner y V (e i)*d (e i) := by
    conv_lhs => rw [tangent_eq_sum_orthonormal g y e hON V]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
  change |d V| ≤ 4*K*‖x‖^(-(129/64 : ℝ))*N
  rw [hsum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin 4, N*S := Finset.sum_le_sum fun i _ => by
      by_cases hi : i=0
      · subst i; rw [h₀,zero_mul,abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) hS
      · rw [abs_mul]
        exact mul_le_mul (hcomp i) (hx q e hON hXe i hi) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp [S]; ring

/-- Differentiation by a round rotation introduces only one square root of height. -/
theorem rotation_scalar_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C)
    (hf : C.CompactTailBands) (A : E₄ →L[ℝ] E₄)
    (hA : ∀ v, ⟪v, A v⟫_ℝ = 0) :
    ∃ B ≥ 0, ∀ᶠ x in L∞, |fderiv ℝ C.chartScalar x (A x)| ≤ B * ‖x‖ ^ (-(97 / 64 : ℝ)) := by
  obtain ⟨K,hK,hK'⟩ := C.horizontal_scalar_strict hs he hf
  let L := √(8*‖A‖^2)
  refine ⟨K*L,mul_nonneg hK (Real.sqrt_nonneg _),?_⟩
  filter_upwards [hK',he.uniform_round.rotation_length_sq A hA,
    tendsto_comap.eventually_gt_atTop C.start]
    with x hx hA' hr
  have hx' := (C.source_iff x).mpr hr
  let y := C.chart x
  let V := mfderiv I₄ I₄ C.chart x (A x)
  have ho : g.inner y (gradFun g f y) V = 0 := by
    rw [C.gradient_chart hx',real_inner_smul_left,hA,mul_zero]
  have hN : √(g.inner y V V) ≤ L*√‖x‖ :=
    (Real.sqrt_le_sqrt hA').trans_eq (Real.sqrt_mul (by positivity) _)
  rw [C.fderiv_chartScalar_apply hx']
  apply (hx V ho).trans
  apply (mul_le_mul_of_nonneg_left hN (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq
  rw [Real.sqrt_eq_rpow]
  have hp : ‖x‖^(-(129/64 : ℝ))*‖x‖^(1/2 : ℝ) = ‖x‖^(-(97/64 : ℝ)) := by
    rw [← Real.rpow_add (C.start_pos.trans hr)]; norm_num
  linear_combination K*L*hp

/-- Scalar curvature on a level has a common radial leading term, uniformly to order
`97/64` in the angular variable. -/
theorem scalar_angular_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C)
    (hf : C.CompactTailBands) :
    ∃ J ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 →
      |C.chartScalar (s • θ) - C.rayScalar s| ≤ J * s ^ (-(97 / 64 : ℝ)) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A (p : Fin 4 × Fin 4) := planeGenerator (e p.1) (e p.2)
  have h (p) := C.rotation_scalar_strict hs he hf (A p) (inner_planeGenerator_self _ _)
  choose B hB htail using h
  let H := ∑ p, B p
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => hB i
  have hb (p) : B p ≤ H := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ p)
  refine ⟨Real.pi*(16*H),by positivity,?_⟩
  have hu := eventually_comap.mp (Filter.eventually_all.mpr htail)
  filter_upwards [hu,eventually_gt_atTop C.start] with s hh hs' θ hθ
  have hs₀ := C.start_pos.trans hs'
  have hδ := mul_nonneg hH (Real.rpow_nonneg hs₀.le (-(97/64 : ℝ)))
  apply (C.scalar_oscillation_on_level hs' hδ (fun i j _ x hx => ?_) θ hθ).trans_eq
  · ring
  · have hk := hh x hx (i,j)
    rw [hx] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (hb (i,j)) (Real.rpow_nonneg hs₀.le _))

end BryantBlueprint.NormalEndChart
