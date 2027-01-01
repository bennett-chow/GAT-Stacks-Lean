/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialTransport

/-! # Intrinsic bound for radial transport

On high levels, `r` times the Ricci norm and `r` times the norm of the scalar
gradient are bounded. Consequently the covariant derivative of each transported
angular slot along the Euler radial field is bounded by a multiple of its length.
-/

noncomputable section
open Filter Set Manifold
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniform intrinsic matrix bound for the radial transport operator on the
tangent space of a high level surface. -/
theorem ScaledCurvatureEstimates.radial_transport_bound (hc : C.ScaledCurvatureEstimates)
    (hs : PositiveSolitonChart g f)
    (hl : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ))) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v : E₄, ⟪x, v⟫_ℝ = 0 →
      let H := coordinateConnection C.gram x v x + v
      √(C.gram x H H) ≤ K * √(C.gram x v v) := by
  obtain ⟨A, hA, hRc⟩ := hc.ricci_decay C
  obtain ⟨B, hB, hR⟩ := hc.scalar_differential_sq C
  have hzero : Tendsto C.chartScalar L∞ (𝓝 0) := C.scalar_zero_of_leading hl
  refine ⟨2 * √A + 4 * √B, by positivity, ?_⟩
  filter_upwards [hRc, hR, tendsto_comap.eventually_gt_atTop C.start,
    tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ)),
    hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with x hRc hR hxs hr1 hRx
  intro v hv
  dsimp only
  let y := C.chart x
  let r := ‖x‖
  let a := (1 - C.chartScalar x)⁻¹
  let π : E₄ →L[ℝ] TangentSpace I₄ y := mfderiv I₄ I₄ C.chart x
  let H := coordinateConnection C.gram x v x + v
  let S := fderiv ℝ C.chartScalar x v
  let m := √(C.gram x v v)
  let n := √(C.gram x H H)
  let t := √(normSq0S g y 2 (metricRicciAt g y))
  have hr : 0 < r := C.start_pos.trans hxs
  have hxs' := (C.source_iff x).mpr hxs
  have ha : 0 < a := inv_pos.mpr (by linarith only [hRx])
  have ha₂ : a ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-C.chartScalar x)).mpr
    (by linarith)
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hn₀ : 0 ≤ n := Real.sqrt_nonneg _
  have hm : m^2 = C.gram x v v := Real.sq_sqrt (metric_inner_self_nonneg g y (π v))
  have hn : n^2 = C.gram x H H := Real.sq_sqrt (metric_inner_self_nonneg g y (π H))
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht : r*t ≤ √A := by
    apply (Real.le_sqrt (by positivity) hA).mpr
    rw [mul_pow, show t^2 = _ from Real.sq_sqrt (normSq0S_nonneg g y 2 (metricRicciAt g y)),
      mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp hRc
  have hS : r * |S| ≤ √B * m := by
    have h₁ := hR (π v)
    change (mvfderiv I₄ (metricScalarAt g) y (π v))^2 ≤ B/r^3 * C.gram x v v at h₁
    have he : S = mvfderiv I₄ (metricScalarAt g) y (π v) := C.fderiv_chartScalar_apply hxs' v
    rw [← he] at h₁
    have h₂ : r^2 ≤ r^3 := by nlinarith only [mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)]
    have h₃ : r^2 * S^2 ≤ B * (m^2) := by
      rw [hm]
      apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg S)).trans
      have hmul := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hr.le 3)
      have heq : r^3 * (B/r^3 * C.gram x v v) = B * C.gram x v v := by field_simp [hr.ne']
      exact hmul.trans_eq heq
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hm₀)
    simpa only [mul_pow, sq_abs, Real.sq_sqrt hB] using h₃
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g y
  have hRc' : |ricciTensor g y (π v) (π H)| ≤ t * (m*n) := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    change _ ≤ t * (√(g.inner y (π v) (π v)) * √(g.inner y (π H) (π H)))
    simpa [vec2, Fin.prod_univ_two, t] using
      abs_apply_le_sqrt_normSq0S g y 2 e he (metricRicciAt g y)
        (vec2 (I := I₄) (π v) (π H))
  have hθ : |⟪radialDirection x, H⟫_ℝ| ≤ n := by
    rw [← show g.inner y (gradFun g f y) (π H) = ⟪radialDirection x, H⟫_ℝ from
      C.gradient_chart hxs' H]
    have hcs := Riemannian.abs_inner_le_sqrt_mul_sqrt g y (gradFun g f y) (π H)
    change _ ≤ √(g.inner y (gradFun g f y) (gradFun g f y)) * n at hcs
    apply hcs.trans (mul_le_of_le_one_left hn₀ _)
    exact (Real.sqrt_le_one).mpr (by linarith only [hs.hamilton y, hs.scalar_pos y])
  have hid := C.gram_radial_connection hs hxs' (by linarith only [hRx]) v H hv
  change C.gram x H H = r*a*ricciTensor g y (π v) (π H) + r*a^2*S*⟪radialDirection x,H⟫_ℝ at hid
  let b := r*a*ricciTensor g y (π v) (π H)
  let c := r*a^2*S*⟪radialDirection x,H⟫_ℝ
  have h₁ : b ≤ 2 * √A * m * n := by
    calc
      _ ≤ r*a*|ricciTensor g y (π v) (π H)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ r*a*(t*(m*n)) := mul_le_mul_of_nonneg_left hRc' (by positivity)
      _ = (r*t)*a*m*n := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hn₀
        apply mul_le_mul_of_nonneg_right _ hm₀
        exact (mul_le_mul ht ha₂ ha.le (Real.sqrt_nonneg _)).trans_eq (mul_comm ..)
  have h₂ : c ≤ 4 * √B * m * n := by
    have hsabs := le_abs_self c
    dsimp only [c] at hsabs
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (sq_nonneg a)] at hsabs
    apply hsabs.trans
    have h : a^2 ≤ 4 := by nlinarith only [mul_le_mul ha₂ ha₂ ha.le (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ = a^2*(r*|S|)*|⟪radialDirection x,H⟫_ℝ| := by ring
      _ ≤ 4*(√B*m)*n := mul_le_mul (mul_le_mul h hS (by positivity) (by norm_num))
        hθ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change n ≤ (2 * √A + 4 * √B) * m
  rcases eq_or_lt_of_le hn₀ with hz | hn'
  · rw [← hz]; positivity
  · apply (mul_le_mul_iff_left₀ hn').mp
    nlinarith only [hn.trans hid, h₁, h₂]

end BryantBlueprint.NormalEndChart
