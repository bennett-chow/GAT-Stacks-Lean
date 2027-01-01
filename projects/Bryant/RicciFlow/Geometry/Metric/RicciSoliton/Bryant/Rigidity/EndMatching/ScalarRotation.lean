/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.RotationEnvelope
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ScalarOscillation

/-! # Angular scalar oscillation directly from the rotation strain

Differentiate the exact normal-gauge identity
`G(x)(x,x) (1 - R(x)) = ‖x‖²` in a rotation direction. A rotation preserves
`‖x‖²`, and the two differentiated factors of `x` are precisely its two
covariant-slot contributions to the Lie derivative of the metric.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The angular derivative of the scalar is determined by the radial-radial rotation strain. -/
theorem scalar_rotation_derivative (A : E →L[ℝ] E) {x : E} (hx : x ∈ C.chart.source)
    (hR : C.chartScalar x < 1) (hA : ⟪x, A x⟫_ℝ = 0) :
    fderiv ℝ C.chartScalar x (A x) = (1 - C.chartScalar x) ^ 2 *
      rotationStrainForm C.gram x A (radialDirection x) (radialDirection x) := by
  have hG := ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hr := C.chartScalar_smoothAt ((C.source_iff x).mp hx)
  have hg := (hG.clm_apply (hasFDerivAt_id x)).clm_apply (hasFDerivAt_id x)
  have hq := (hasFDerivAt_const (1 : ℝ) x).sub (hr.differentiableAt (by simp)).hasFDerivAt
  have hsq := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have he : (fun y => C.gram y y y * (1 - C.chartScalar y)) =ᶠ[𝓝 x] fun y => ⟪y, y⟫_ℝ := by
    filter_upwards [C.chart.open_source.mem_nhds hx, hr.continuousAt (gt_mem_nhds hR)]
      with y hy hyR
    change C.chartScalar y < 1 at hyR
    rw [C.radial_gram hy]
    change (1 - C.chartScalar y)⁻¹ * _ * (1 - C.chartScalar y) = _
    field_simp [(sub_pos.mpr hyR).ne']
  have hder := (hg.fun_mul hq).congr_of_eventuallyEq he.symm
  have ht := congrArg (fun L : E →L[ℝ] ℝ => L (A x)) (hder.unique hsq)
  let s := ‖x‖
  let q := 1 - C.chartScalar x
  let Z := fderiv ℝ C.chartScalar x (A x)
  let T := rotationStrainForm C.gram x A
  have hprod : q * T x x - C.gram x x x * Z = 0 := by
    have hA' : ⟪A x, x⟫_ℝ = 0 := (real_inner_comm ..).trans hA
    simp [hA, hA'] at ht
    simp only [q, T, Z, rotationStrainForm_apply, gram_apply]
    linarith only [ht]
  have hq₀ : q ≠ 0 := (sub_pos.mpr hR).ne'
  have hGram : C.gram x x x = q⁻¹ * s ^ 2 := by
    simpa only [q, s, chartScalar, real_inner_self_eq_norm_sq] using C.radial_gram hx x
  have hθ := norm_smul_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
  have hslots : T x x = s ^ 2 * T (radialDirection x) (radialDirection x) := by
    calc
      _ = T (s • radialDirection x) (s • radialDirection x) := congrArg₂ (fun v w => T v w)
        hθ.symm hθ.symm
      _ = _ := by simp [sq, mul_assoc]
  rw [hslots, hGram] at hprod
  have hs : s ≠ 0 := (C.start_pos.trans ((C.source_iff x).mp hx)).ne'
  change Z = q ^ 2 * T (radialDirection x) (radialDirection x)
  field_simp [hq₀] at hprod
  apply (mul_left_cancel₀ (pow_ne_zero 2 hs))
  linarith only [hprod]

/-- The angular scalar error has polynomial Cartesian jets once the full scalar does. -/
theorem polynomial_angularScalar (hg : PolynomialJetGrowth C.chartScalar) :
    PolynomialJetGrowth (fun x => C.chartScalar x - C.rayScalar ‖x‖) := by
  have hU := C.chart.open_source
  have hUt : C.chart.source ∈ ∞₄ := by
    rw [C.source_eq]
    exact tendsto_comap.eventually (eventually_gt_atTop _)
  have hrs := C.scalarProfile_smooth
  have hF := C.polynomial_scalarProfile hg
  have hR : ContDiffOn ℝ ∞ C.chartScalar C.chart.source := fun x hx =>
    (C.chartScalar_smoothAt ((C.source_iff x).mp hx)).contDiffWithinAt
  have hc : ContDiffOn ℝ ∞ (fun x : E => C.scalarProfile ‖x‖) C.chart.source := by
    intro x hx
    exact (hrs.contDiffAt.comp x (contDiffAt_norm ℝ
      (norm_pos_iff.mp (C.start_pos.trans ((C.source_iff x).mp hx))))).contDiffWithinAt
  have hpc := polynomialJetGrowth_radial (a := 0) hrs.contDiffOn hF (H := E)
  apply (PolynomialJetGrowth.sub_on hU hUt hR hc hg hpc).congr
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (C.start + 3))] with x hx
  rw [C.scalarProfile_eq hx]

/-- Cartesian Lie-strain jets of the six generator fields imply full scalar oscillation jets
relative to the fixed reference ray. -/
theorem scalar_oscillation_of_sixRotationStrains (hg : PolynomialJetGrowth C.gram)
    (hR : Tendsto C.chartScalar ∞₄ (𝓝 0)) (hr : SixRotationStrainJets C.gram) :
    ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖) := by
  have hN : Tendsto (norm : E → ℝ) ∞₄ atTop := tendsto_comap
  have hsrc : ∀ᶠ x in ∞₄, x ∈ C.chart.source := by
    rw [C.source_eq]
    exact hN.eventually (eventually_gt_atTop _)
  have hG := hsrc.mono (fun x hx => C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx))
  obtain ⟨D, hD, a, ha, hrot⟩ := hr.uniform_first hG
  have htail := hrot.and (hsrc.and (hR.abs.eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp htail)
  apply C.shellJetDecay_rayScalar_of_generator_bounds (D := 4 * D) (b := a) (S := S)
    (by positivity) ha _ (C.polynomial_angularScalar (C.polynomial_chartScalar hg hR))
  intro i j _ x hx
  obtain ⟨hrot', hxs, hR'⟩ := hS ‖x‖ hx.le x rfl
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let A := planeGenerator (e i) (e j)
  let θ := radialDirection x
  have hθ := norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hxs))
  have hA : ⟪x, A x⟫_ℝ = 0 := by
    simp only [A, planeGenerator_apply, inner_sub_right, real_inner_smul_right,
      real_inner_comm x (e j), real_inner_comm x (e i), mul_comm, sub_self]
  have hrotA := (hrot' (e i) (e j) θ θ (e.orthonormal.norm_eq_one i)
    (e.orthonormal.norm_eq_one j) hθ hθ).1
  have hR'' := abs_lt.mp hR'
  rw [C.scalar_rotation_derivative A hxs (by linarith only [hR''.2]) hA, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : (1 - C.chartScalar x) ^ 2 ≤ 4 := by
    calc
      (1 - C.chartScalar x) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        (sq_le_sq₀ (by linarith only [hR''.2]) (by norm_num)).mpr (by linarith only [hR''.1])
      _ = 4 := by norm_num
  exact (mul_le_mul hsq hrotA (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end BryantBlueprint.NormalEndChart
