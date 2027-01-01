/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Ricci

/-! # Improved first radial derivative of Ricci

The steady Ricci equation estimates the normal derivative by second derivatives
and curvature products, giving order inverse potential squared before improving
any of the spherical-end decay estimates.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The actual directional derivative in the potential gradient direction. -/
theorem SteadySolitonEquations.gradRicci_radial (hs : SteadySolitonEquations g f)
    (x : M) {n : ℕ} (e : Module.Basis (Fin n) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace I₄ x) :
    let Rc := metricRicci g
    metricNabla0S g Rc x (Fin.cons (gradFun g f x) (vec2 (I := I₄) v w)) =
      -(∑ i, metricNabla0S g (metricNabla0S g Rc) x
        (metricTraceInput (I := I₄) (e i) (e i) (vec2 (I := I₄) v w))) -
      2 * ∑ i, ∑ j, metricRm04StandardAt g x v (e i) (e j) w * ricciTensor g x (e i) (e j) := by
  dsimp only
  let Rc := metricRicci g
  have h := steadyStabilityEquation_metricRicci hs.soliton x e he v w
  rw [weightedRoughLaplacian0S_frame g (-f) (metricRicci g) x e he] at h
  simp_rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor] at h
  let p := gradFun g f x
  let t := vec2 (I := I₄) v w
  have hp : gradFun g (⇑(-f)) x = -p :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)
  rw [hp, ← tensor0S_curry_apply_cons, map_neg] at h
  rw [Tensor0SSpace.neg_apply, tensor0S_curry_apply_cons] at h
  linarith only [h]

private theorem abs_sum_four_le {A : Fin 4 → ℝ} {J : ℝ} (h : ∀ i, |A i| ≤ J) :
    |∑ i, A i| ≤ 4 * J := by
  calc
    _ ≤ ∑ i, |A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, J := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

namespace NormalEndChart
variable (C : NormalEndChart g f)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop

/-- The curvature bounds and the steady equation gain a half-power over the
ordinary scaled first-derivative bound whenever the differentiation slot is radial. -/
theorem ScaledCurvatureEstimates.gradRicci_radial_decay (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v w : TangentSpace I₄ (C.chart x),
      g.inner (C.chart x) v v = 1 → g.inner (C.chart x) w w = 1 →
      ‖x‖ ^ 2 * |metricNabla0S g (metricRicci g) (C.chart x)
        (Fin.cons (gradFun g f (C.chart x)) (vec2 (I := I₄) v w))| ≤ K := by
  obtain ⟨K, hK, hD⟩ := hc.ricci_covariant_decay C 2
  obtain ⟨A, hA, hRm⟩ := hc 0
  obtain ⟨B, hB, hRc⟩ := hc.ricci_decay C
  refine ⟨4 * √K + 32 * (√A * √B), by positivity, ?_⟩
  filter_upwards [hD, hRm, hRc, tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hd hA' hB' hr
  intro v w hv hw
  let y := C.chart x
  change g.inner y v v = 1 at hv
  change g.inner y w w = 1 at hw
  let r := ‖x‖
  let D := metricNabla0S g (metricNabla0S g (metricRicci g)) y
  have rpos : 0 < r := hr
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g y finrank_euclideanSpace_fin
  have hu (i : Fin 4) : g.inner y (e i) (e i) = 1 := by simp [he i i]
  let P := √(normSq0S g y 4 D)
  let Q := √(normSq0S g y 4 (metricRm04At g y))
  let L := √(normSq0S g y 2 (metricRicciAt g y))
  have hscalar {u J : ℝ} (hu : 0 ≤ u) (p : ℕ) (h : u ≤ J / r ^ (2 * p)) :
      r^p * √u ≤ √J := by
    have hJ : 0 ≤ J := (mul_nonneg hu (pow_nonneg rpos.le _)).trans
      ((le_div_iff₀ (by positivity)).mp h)
    apply (Real.le_sqrt (by positivity) hJ).mpr
    rw [mul_pow, Real.sq_sqrt hu, ← pow_mul, mul_comm p 2, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < r ^ (2*p))).mp h
  have hP : r ^ 2 * P ≤ √K := hscalar (normSq0S_nonneg ..) 2 hd
  change normSq0S g y 4 (metricRm04 g y) ≤ A/r^2 at hA'
  rw [metricRm04_apply] at hA'
  have hQ : r * Q ≤ √A := by simpa only [pow_one] using hscalar (normSq0S_nonneg ..) 1 hA'
  have hL : r * L ≤ √B := by simpa only [pow_one] using hscalar (normSq0S_nonneg ..) 1 hB'
  have htrace (i) : |D (metricTraceInput (I := I₄) (e i) (e i) (vec2 (I := I₄) v w))| ≤ P := by
    have h := abs_apply_le_sqrt_normSq0S g y 4 e he D (vec4 (I := I₄) (e i) (e i) v w)
    have heq : metricTraceInput (I := I₄) (e i) (e i) (vec2 (I := I₄) v w) =
        vec4 (I := I₄) (e i) (e i) v w := by funext k; fin_cases k <;> rfl
    rw [heq]
    simpa [vec4, Fin.prod_univ_succ, hu, hv, hw, P] using h
  have hRm' (i j) : |metricRm04StandardAt g y v (e i) (e j) w| ≤ Q := by
    simpa [metricRm04StandardAt_apply, vec4, Fin.prod_univ_succ, hu, hv, hw, Q] using
      abs_apply_le_sqrt_normSq0S g y 4 e he (metricRm04At g y) (vec4 (I := I₄) v (e i) (e j) w)
  have hRc' (i j) : |ricciTensor g y (e i) (e j)| ≤ L := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    simpa [vec2, Fin.prod_univ_two, hu, L] using
      abs_apply_le_sqrt_normSq0S g y 2 e he (metricRicciAt g y) (vec2 (I := I₄) (e i) (e j))
  have hsum := abs_sum_four_le fun i => abs_sum_four_le fun j =>
    (abs_mul _ _).le.trans (mul_le_mul (hRm' i j) (hRc' i j) (abs_nonneg _) (Real.sqrt_nonneg _))
  rw [hs.gradRicci_radial y e he]
  let H := ∑ i, D (metricTraceInput (I := I₄) (e i) (e i) (vec2 (I := I₄) v w))
  let J := ∑ i, ∑ j, metricRm04StandardAt g y v (e i) (e j) w * ricciTensor g y (e i) (e j)
  have hj : |J| ≤ 4*(4*(Q*L)) := hsum
  have hh : |H| ≤ 4*P := abs_sum_four_le htrace
  have htot : |-H - 2*J| ≤ 4*P+32*(Q*L) := by
    have h := abs_sub (-H) (2*J)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at h
    linarith only [h, hh, hj]
  change r^2 * |-H - 2*J| ≤ _
  have hz := mul_le_mul hQ hL (mul_nonneg hr.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left htot (sq_nonneg r), hP, hz]

end NormalEndChart
end BryantBlueprint
