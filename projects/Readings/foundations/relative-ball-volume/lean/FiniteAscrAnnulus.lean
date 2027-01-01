/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticScalarDecay
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Curvature-normalized annuli at finite positive asymptotic ratio

The ratio is the intrinsic tail supremum used in the pinned geometry project.
Starting from that ratio, we construct escaping points realizing its limit and
bound the scalar curvature throughout each positively buffered rescaled exterior.
-/

noncomputable section

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.FiniteAscrAnnulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance manifoldOne : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private theorem tail_below (g : SmoothRiemannianMetric I M) (p : M) {A C : ℝ}
    (hA : asymptoticScalarCurvatureRatio g p = ENNReal.ofReal A)
    (hA0 : 0 ≤ A) (hC : A < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : M, ρ ≤ (riemannianEDistOf g p y).toReal →
      metricScalarAt (I := I) g y * (riemannianEDistOf g p y).toReal ^ 2 < C := by
  have hlt : asymptoticScalarCurvatureRatio g p < ENNReal.ofReal C := by
    rw [hA]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hA0).2 hC
  obtain ⟨ρ, hρ⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hρpos, htail⟩ := iInf_lt_iff.mp hρ
  refine ⟨ρ, hρpos, fun y hy => ?_⟩
  have hpoint : ENNReal.ofReal (metricScalarAt (I := I) g y *
      (riemannianEDistOf g p y).toReal ^ 2) ≤ scalarCurvatureDistanceTail g p ρ :=
    le_iSup₂ (f := fun (x : M) (_ : ρ ≤ (riemannianEDistOf g p x).toReal) =>
      ENNReal.ofReal (metricScalarAt (I := I) g x * (riemannianEDistOf g p x).toReal ^ 2)) y hy
  exact (ENNReal.ofReal_lt_ofReal_iff (hA0.trans_lt hC)).1 (hpoint.trans_lt htail)

/-- At finite positive asymptotic scalar-curvature ratio, one sequence realizes
that ratio at an unbounded distance and at strictly positive curvature. -/
theorem exists_ratio_realizing_marks (g : SmoothRiemannianMetric I M) (p : M) {A : ℝ}
    (hA0 : 0 < A) (hA : asymptoticScalarCurvatureRatio g p = ENNReal.ofReal A) :
    let D := fun x => (riemannianEDistOf g p x).toReal
    let R := metricScalarAt (I := I) g
    ∃ x : ℕ → M, (∀ j, 0 < R (x j)) ∧ Tendsto (fun j => D (x j)) atTop atTop ∧
      Tendsto (fun j => R (x j) * D (x j) ^ 2) atTop (𝓝 A) := by
  intro D R
  let e := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have hchoose (j : ℕ) : ∃ y : M, (j : ℝ) + 1 ≤ D y ∧
      max (A / 2) (A - e j) < R y * D y ^ 2 ∧ R y * D y ^ 2 < A + e j := by
    obtain ⟨ρ, hρ, htail⟩ := tail_below g p hA hA0.le (lt_add_of_pos_right _ (he j))
    let T := max ρ ((j : ℝ) + 1)
    let l := max (A / 2) (A - e j)
    have hl : l < A := max_lt (by linarith) (sub_lt_self A (he j))
    have hl0 : 0 ≤ l := (by positivity : 0 ≤ A / 2).trans (le_max_left _ _)
    have hlarge := asymptoticScalarCurvatureRatio_le_tail g p (rho := T)
      (hρ.trans_le (le_max_left ..))
    change asymptoticScalarCurvatureRatio g p ≤ scalarCurvatureDistanceTail g p T at hlarge
    rw [hA] at hlarge
    have hlt := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl0).2 hl).trans_le hlarge
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hyT, hyR⟩ := lt_iSup_iff.mp hy
    refine ⟨y, (le_max_right ..).trans hyT,
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl0).1 hyR, ?_⟩
    exact htail y ((le_max_left ..).trans hyT)
  choose x hD hlow hhi using hchoose
  refine ⟨x, fun j => ?_, tendsto_atTop_mono (fun j => (by linarith [hD j] : (j : ℝ) ≤ D (x j)))
    tendsto_natCast_atTop_atTop, ?_⟩
  · have hpos := (by positivity : 0 < A / 2).trans_le (le_max_left (A / 2) (A - e j))
    exact pos_of_mul_pos_left (hpos.trans (hlow j)) (sq_nonneg _)
  · have hzero : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := A)).sub hzero)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := A)).add hzero)
      (fun j => (le_max_right ..).trans (hlow j).le) (fun j => (hhi j).le)

/-- On the metric scaled by the scalar curvature at the mark, the original
base point tends to distance `sqrt A` and the marked curvature scale tends to zero. -/
theorem curvature_scale_and_vertex {D Q : ℕ → ℝ} {A : ℝ}
    (hD : Tendsto D atTop atTop) (hQ : ∀ j, 0 ≤ Q j)
    (hprod : Tendsto (fun j => Q j * D j ^ 2) atTop (𝓝 A)) :
    Tendsto Q atTop (𝓝 0) ∧ Tendsto (fun j => Real.sqrt (Q j) * D j) atTop (𝓝 (Real.sqrt A)) := by
  have hi := tendsto_inv_atTop_zero.comp hD
  constructor
  · have h := hprod.mul (hi.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [hD (eventually_gt_atTop 0)] with j hj
    change 0 < D j at hj
    dsimp only [Function.comp_apply]
    field_simp [hj.ne']
  · apply (Real.continuous_sqrt.continuousAt.tendsto.comp hprod).congr'
    filter_upwards [hD (eventually_ge_atTop 0)] with j hj
    exact (Real.sqrt_mul (hQ j) _).trans (congrArg (Real.sqrt (Q j) * ·) (Real.sqrt_sq hj))

/-- On any scaled exterior which surpasses the tail radius in original units,
the terminal scalar curvature has the actual pointwise inverse-square bound. -/
theorem scalar_on_scaled_exterior (g : SmoothRiemannianMetric I M) (p : M) {A C : ℝ}
    (hA0 : 0 ≤ A) (hA : asymptoticScalarCurvatureRatio g p = ENNReal.ofReal A)
    (hC : A < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (Q : ℝ) (hQ : 0 < Q) (y : M),
      let h := scaleMetric Q hQ g
      let d := (riemannianEDistOf h p y).toReal
      Real.sqrt Q * ρ ≤ d → metricScalarAt (I := I) h y ≤ C / d ^ 2 := by
  obtain ⟨ρ, hρ, htail⟩ := tail_below g p hA hA0 hC
  refine ⟨ρ, hρ, ?_⟩
  intro Q hQ y h d hfar
  have hscale : d = Real.sqrt Q * (riemannianEDistOf g p y).toReal := by
    dsimp only [d,h]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg Q)]
  have hroot := Real.sqrt_pos.2 hQ
  have horig : ρ ≤ (riemannianEDistOf g p y).toReal :=
    (mul_le_mul_iff_right₀ hroot).1 (hscale ▸ hfar)
  have hpos := (mul_pos hroot hρ).trans_le hfar
  exact (le_div_iff₀ (sq_pos_of_pos hpos)).2
    ((scalarCurvature_mul_sq_distance_scaleMetric g Q hQ p y).trans_le (htail y horig).le)

end RicciFlow.FiniteAscrAnnulus
