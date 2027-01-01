/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PotentialLevels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Linearity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.Orbifold

/-! # Reduction of rapid decay modulo Ricci to the cylinder comparison

This is the maximum principle and coefficient extraction in
Zhao–Zhu, Theorem 4.3, in the four-dimensional fixed normal chart.
The outstanding parabolic input compares the optimal error on two levels
when the normalized annular maximum occurs at the outer one. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞ 2

omit [T3Space M] in
private theorem weighted_onLevel_le_iff (C : NormalEndChart g f) (A : Two) {r : ℝ}
    (hr : C.start < r) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    r ^ n * ‖onLevel C A r‖ ≤ L ↔
      ∀ x, f x = r → r ^ n * Real.sqrt (normSq0S g x 2 (A x)) ≤ L := by
  have hp := pow_pos (C.start_pos.trans hr) n
  constructor
  · intro h x hx
    exact (mul_le_mul_of_nonneg_left (point_norm_le_onLevel C A hr hx) hp.le).trans h
  · intro h
    rw [mul_comm, ← le_div_iff₀ hp]
    apply (levelSection_norm_le_iff g _ _ A (div_nonneg hL hp.le)).mpr
    intro x hx
    apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using h x hx.2

/-- The geometric maximum principle on levels, simultaneously for all constant
Ricci corrections. The endpoints and norms all belong to the original end. -/
theorem eventually_level_annular_max (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (A : Two) (hA : SteadyStabilityEquation g (-f) A) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ a : ℝ in atTop, ∀ s ≥ a, ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C A r - c • onLevel C (metricRicci g) r‖ ≤
      max (a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖)
        (s ^ n * ‖onLevel C A s - c • onLevel C (metricRicci g) s‖) := by
  obtain ⟨N, hN⟩ := C.stable_tensor_annular_bound hs hc
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨ρ, hρ, he⟩ := hN n hn
  filter_upwards [eventually_ge_atTop ρ] with a ha
  intro s has c r hr
  let F := correctedStrain g A c
  let L := max (a ^ n * ‖onLevel C F a‖) (s ^ n * ‖onLevel C F s‖)
  have hza := hρ.trans_le ha
  have hL : 0 ≤ L := (mul_nonneg (pow_nonneg (C.start_pos.trans hza).le n)
    (norm_nonneg _)).trans (le_max_left _ _)
  simp only [← onLevel_corrected]
  apply (weighted_onLevel_le_iff C F (hza.trans_le hr.1) n hL).mpr
  intro x hx
  have hb : ∀ y, f y = a ∨ f y = s → f y ^ n * Real.sqrt (normSq0S g y 2 (F y)) ≤ L := by
    intro y hy
    rcases hy with hy | hy
    · rw [hy]
      exact (weighted_onLevel_le_iff C F hza n hL).mp (le_max_left _ _) y hy
    · rw [hy]
      exact (weighted_onLevel_le_iff C F (hza.trans_le has) n hL).mp (le_max_right _ _) y hy
  simpa only [hx] using he a s L ha hL F (steadyStabilityEquation_correctedStrain hs.soliton hA c)
    hb x (hx ▸ hr.1) (hx ▸ hr.2)

/-- The two-level comparison needed from parabolic convergence on outer-dominant
annuli. The scale and the comparison constant may depend on the weight and inner
level and must be chosen before the sequence of outer radii. -/
def HasOuterCylinderComparison (C : NormalEndChart g f) (A : Two) (n : ℕ) (a : ℝ) : Prop :=
  let H := onLevel C A
  let V := onLevel C (metricRicci g)
  ∃ τ D : ℝ, 0 < τ ∧ τ < 1 ∧ τ ^ (3 / 8 : ℝ) * D < 1 ∧
    ∀ᶠ s in atTop, let c := bestCoefficient (H s) (V s)
      a ^ n * ‖H a - c • V a‖ < s ^ n * modeError (H s) (V s) →
        modeError (H (τ*s)) (V (τ*s)) ≤ D * modeError (H s) (V s)

/-- One Ricci coefficient gives all polynomial decay rates on the geometric end
once the outer-annulus cylinder comparison is available. The initial tensor
itself need only have inverse-square-root decay. -/
theorem exists_rapid_correction_of_cylinder_comparison (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (A : Two) (hA : SteadyStabilityEquation g (-f) A) {B : ℝ} (hB : 0 ≤ B)
    (hdec : ∀ᶠ x in L∞, Real.sqrt (normSq0S g (C.chart x) 2 (A (C.chart x))) ≤
      B * ‖x‖ ^ (-(1 / 2 : ℝ)))
    (hcmp : ∀ᶠ n : ℕ in atTop, ∀ᶠ a : ℝ in atTop, HasOuterCylinderComparison C A n a) :
    ∃ c : ℝ, ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k *
      normSq0S g (C.chart x) 2 ((correctedStrain g A c) (C.chart x))) L∞ (𝓝 0) := by
  let H := onLevel C A
  let V := onLevel C (metricRicci g)
  have hD := eventually_onLevel_le C A (b := fun r => B * r ^ (-(1 / 2 : ℝ))) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg hB (Real.rpow_nonneg hr _)) hdec
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_level_annular_max C hs hc A hA).and
      (hcmp.and (eventually_ge_atTop (2 : ℕ))))
  obtain ⟨c, hrate⟩ := exists_common_rapid_coefficient H V (N := N)
    (show (0 : ℝ) < 1 / 4 by norm_num) (eventually_ricci_level_lower C hscalar) (by
      intro n hn
      obtain ⟨hann, hcomparison, htwo⟩ := hN n hn
      obtain ⟨a, hba, hca, ha⟩ := (hann.and (hcomparison.and
        (eventually_gt_atTop (0 : ℝ)))).exists
      obtain ⟨τ, D, hτ, hτ', hg, houter⟩ := hca
      obtain ⟨d, hd⟩ := exists_coefficient_of_outer_comparison H V (fun r : ℝ => r ^ n)
        (show (3 / 8 : ℝ) < 1 / 2 by norm_num) hτ hτ' hg hD (fun r hr => pow_nonneg
          (ha.le.trans hr) n) (exists_larger_weighted_ricci C hscalar htwo a) hba houter
      refine ⟨d, a ^ n * ‖H a - d • V a‖, ?_⟩
      filter_upwards [eventually_ge_atTop a] with r hr
      rw [Real.rpow_neg (ha.le.trans hr), Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos (ha.trans_le hr) n)).mpr (by simpa [mul_comm] using hd r hr))
  refine ⟨c, fun k => rapid_chart_of_level_decay C (correctedStrain g A c) ?_⟩
  simpa only [onLevel_corrected, H, V] using hrate k

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The resulting global weighted estimate on a normalized smooth soliton.
The unproved input here is precisely the two-level cylinder comparison. -/
theorem exists_integrable_correction_of_cylinder_comparison [SigmaCompactSpace M]
    (C : NormalEndChart g f) (hs : NormalizedSmoothSoliton g f) (hc : C.ScaledCurvatureEstimates)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (A : Two) (hA : SteadyStabilityEquation g (-f) A) {B : ℝ} (hB : 0 ≤ B)
    (hdec : ∀ᶠ x in L∞, Real.sqrt (normSq0S g (C.chart x) 2 (A (C.chart x))) ≤
      B * ‖x‖ ^ (-(1 / 2 : ℝ)))
    {d : ℕ} {V : ℝ} (hV : 0 ≤ V) (hvol : ∀ᶠ n : ℕ in atTop,
      (riemannianVolumeMeasure I₄ M g).real {x | f x ≤ n + 1} ≤ V * (n + 1 : ℝ) ^ d)
    (hcmp : ∀ᶠ n : ℕ in atTop, ∀ᶠ a : ℝ in atTop, HasOuterCylinderComparison C A n a) :
    ∃ c : ℝ, Integrable (fun x => Real.exp (f x) *
      normSq0S g x 2 ((correctedStrain g A c) x)) (riemannianVolumeMeasure I₄ M g) := by
  obtain ⟨c, hc'⟩ := exists_rapid_correction_of_cylinder_comparison C hs.toChart hc hscalar
    A hA hB hdec hcmp
  exact ⟨c, C.integrable_stable_tensor_of_rapid_decay hs hc _
    (steadyStabilityEquation_correctedStrain hs.toChart.soliton hA c) hV hvol hc'⟩

end BryantLaw
