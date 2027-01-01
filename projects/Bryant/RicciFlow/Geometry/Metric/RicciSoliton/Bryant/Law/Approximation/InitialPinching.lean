/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.HorizontalPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Annular

/-! # Initial full cylindrical pinching

The intrinsic pinching is proved directly from the normal-gauge metric and curvature estimates.
This supplies the limit at infinity in the Brendle tensor maximum principle.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The squared Brendle deviation times the squared potential tends to zero on
all sufficiently high levels of the potential. -/
theorem brendleDeviation_initial_pinching (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    Tendsto (fun y => (f y)^2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0) := by
  apply C.tendsto_of_chart
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := √ε/8
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
  have hR := C.scalar_zero_of_leading he.scalar_leading
  filter_upwards [C.brendleDeviation_horizontal_small hs he δ hδ,
    C.brendleDeviation_gradient_small hs he (δ/2) (by positivity),
    hR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    tendsto_comap.eventually_gt_atTop C.start] with x htan hrad hRx hxs
  let y := C.chart x
  let r := ‖x‖
  let X := gradFun g f y
  let T := brendleDeviation g f y
  let t := fun V W => T (vec2 (I := I₄) V W)
  have hH : 1/2 ≤ g.inner y X X := by linarith only [hs.hamilton y, hRx]
  have hX : X ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hH
    norm_num at hH
  obtain ⟨q, e, hq, hq₂, hep, hXe⟩ := BryantComparison.exists_gradient_frame (g := g) (f := f) y hX
  have hqhalf : 1/2 ≤ q := by
    by_contra! hcontra
    have hlt := mul_self_lt_mul_self hq.le hcontra
    nlinarith only [hlt, hq₂, hH]
  have hu (i) : g.inner y (e i) (e i) = 1 := by simp [hep i i]
  have horth (i : Fin 4) (hi : i ≠ 0) : g.inner y X (e i) = 0 := by
    change X = q • e 0 at hXe
    rw [hXe, (g.inner y).map_smul, smul_apply, smul_eq_mul, hep 0 i,
      ite_eq_right (Ne.symm hi), mul_zero]
  have hn (j : Fin 4) : |r*t (e 0) (e j)| ≤ δ := by
    have hscale : t X (e j) = q*t (e 0) (e j) := by
      change X = q • e 0 at hXe
      change brendleDeviation g f y (vec2 (I := I₄) X (e j)) =
        q * brendleDeviation g f y (vec2 (I := I₄) (e 0) (e j))
      rw [hXe, brendleDeviation_apply, brendleDeviation_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have h := hrad (e j) (hu j)
    change |r*t X (e j)| ≤ δ/2 at h
    rw [hscale, show r*(q*t (e 0) (e j)) = q*(r*t (e 0) (e j)) by ring,
      abs_mul, abs_of_pos hq] at h
    linarith only [h, mul_le_mul_of_nonneg_right hqhalf (abs_nonneg (r*t (e 0) (e j)))]
  have he (i j : Fin 4) : |r*t (e i) (e j)| ≤ δ := by
    by_cases hi : i = 0
    · simpa only [hi] using hn j
    by_cases hj : j = 0
    · subst j
      have hsym : t (e i) (e 0) = t (e 0) (e i) := by
        unfold t T
        rw [brendleDeviation_apply, brendleDeviation_apply, ricciTensor_symm g y (e i) (e 0),
          g.symm y (e i) (e 0)]
        ring
      rw [hsym]
      exact hn i
    · exact htan _ _ (hu i) (hu j) (horth i hi) (horth j hj)
  have hsq := normSq0S_le_card_of_component_bound g y 2 e
    (metricInverseInBasis_of_orthonormal g e hep) (r • T) δ hδ.le fun slots => ?_
  · rw [Tensor0SBundle.normSq0S_smul] at hsq
    have hcard : Fintype.card (Fin 2 → Fin 4) = 16 := by norm_num [Fintype.card_fun]
    rw [hcard] at hsq
    have hpot : f (C.chart x) = r := C.potential_eq x ((C.source_iff x).mpr hxs)
    rw [Real.dist_eq, sub_zero]
    change |(f (C.chart x))^2 * normSq0S g y 2 T| < ε
    rw [hpot, abs_of_nonneg (mul_nonneg (sq_nonneg r) (normSq0S_nonneg ..))]
    apply hsq.trans_lt
    dsimp only [δ]
    norm_num
    nlinarith only [Real.sq_sqrt hε.le, hε]
  · rw [component0S_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
    have hslots : (fun i : Fin 2 => e (slots i)) = vec2 (I := I₄) (e (slots 0)) (e (slots 1)) :=
      funext fun i => by fin_cases i <;> rfl
    rw [hslots]
    exact he _ _

end BryantBlueprint.NormalEndChart
