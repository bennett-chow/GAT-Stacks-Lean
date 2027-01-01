/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import RicciFlow.Geometry.Metric.Distance.BallCenterComparison

/-! # Actual geodesic balls and potential sublevels

The potential-distance estimates give inclusions with additive radius errors.
Both balls and volume below use the supplied metric itself. No nonnegative
Ricci curvature or Bishop-Gromov monotonicity is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- A ball centered at a potential minimizer lies in the upper comparison
sublevel, with its strict boundary preserved. -/
theorem normalizedGradientRicciSoliton_ball_subset_sublevel
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {o : M}
    (ho : IsMinOn (f : M → ℝ) univ o) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf g o r ⊆
      {x | f x < (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4} := by
  intro x hx
  have hd : (riemannianEDistOf g o x).toReal < r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mp hx
  have hf := normalizedGradientRicciSoliton_potential_le_sq_distance_of_isMinOn hsol ho x
  have hn := ENNReal.toReal_nonneg (a := riemannianEDistOf g o x)
  have hc := Real.sqrt_nonneg (2 * (Module.finrank ℝ E : ℝ))
  change f x < _
  nlinarith [sq_nonneg (r - (riemannianEDistOf g o x).toReal)]

/-- The lower comparison sublevel lies in the actual open ball once the
radius exceeds the dimensional additive error. -/
theorem normalizedGradientRicciSoliton_sublevel_subset_ball
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {o : M}
    (ho : IsMinOn (f : M → ℝ) univ o) {r : ℝ}
    (hr : 5 * (Module.finrank ℝ E : ℝ) < r) :
    {x | f x < (r - 5 * (Module.finrank ℝ E : ℝ)) ^ 2 / 4} ⊆
      riemannianBallOf g o r := by
  intro x hx
  apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr
  have hf := normalizedGradientRicciSoliton_sq_distance_le_potential_of_isMinOn hsol ho x
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  have hr0 : 0 < r := by linarith
  by_cases hd : (riemannianEDistOf g o x).toReal ≤ 5 * (Module.finrank ℝ E : ℝ)
  · exact hd.trans_lt hr
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hd))] at hf
    have hx' : f x < (r - 5 * (Module.finrank ℝ E : ℝ)) ^ 2 / 4 := hx
    nlinarith [sq_nonneg
      ((riemannianEDistOf g o x).toReal - r)]

/-- Every intrinsic ball has finite volume. The proof uses a compact
potential sublevel containing a slightly larger ball about a minimizer. -/
theorem normalizedGradientRicciSoliton_volume_ball_ne_top
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) (p : M) (r : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≠ ⊤ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨o, ho⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hsol
  let R := max (r + (riemannianEDistOf g o p).toReal) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hballs : riemannianBallOf g p r ⊆ riemannianBallOf g o R :=
    (riemannianBallOf_subset_add_distance g p o r).trans
      (riemannianBallOf_mono g o (le_max_left _ _))
  have hsub := normalizedGradientRicciSoliton_ball_subset_sublevel hsol ho hR
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol)
    ((R + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4)
  apply measure_ne_top_of_subset _ (hc.measure_lt_top (μ := μ)).ne
  intro x hx
  change f x ≤ (R + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4
  exact le_of_lt (show f x < _ from hsub (hballs hx))

/-- Real volumes satisfy the same two-sided comparison. Finiteness is
proved from proper potential sublevels before taking real parts. -/
theorem normalizedGradientRicciSoliton_ball_volume_sublevel_bounds
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {o : M}
    (ho : IsMinOn (f : M → ℝ) univ o) {r : ℝ}
    (hr : 5 * (Module.finrank ℝ E : ℝ) < r) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    μ.real {x | f x < (r - 5 * (Module.finrank ℝ E : ℝ)) ^ 2 / 4} ≤
        μ.real (riemannianBallOf g o r) ∧
      μ.real (riemannianBallOf g o r) ≤
        μ.real {x | f x < (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4} := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hlo := normalizedGradientRicciSoliton_sublevel_subset_ball hsol ho hr
  have hhi := normalizedGradientRicciSoliton_ball_subset_sublevel hsol ho hr0
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol)
      ((r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4)
  have hsub : {x | f x < (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4} ⊆
      {x | f x ≤ (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4} := by
    intro x hx
    change f x ≤ (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4
    exact le_of_lt hx
  have hfin : μ {x | f x < (r + Real.sqrt (2 * (Module.finrank ℝ E : ℝ))) ^ 2 / 4} ≠ ⊤ :=
    measure_ne_top_of_subset hsub hc.measure_lt_top.ne
  exact ⟨measureReal_mono hlo (measure_ne_top_of_subset hhi hfin), measureReal_mono hhi hfin⟩

end DifferentialGeometry.Geometry
