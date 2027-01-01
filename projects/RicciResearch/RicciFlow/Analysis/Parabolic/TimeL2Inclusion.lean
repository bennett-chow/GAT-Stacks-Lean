/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit

/-! Canonical Sobolev inclusions on time-L² fields: injectivity, composition,
and invertibility when the two written exponents are equal. -/

noncomputable section
open MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b c T : ℝ}

/-- The canonical inclusion of time-L² Sobolev fields is injective. -/
theorem timeL2Inclusion_injective (h : a ≤ b) :
    Function.Injective (timeL2Inclusion (g := g) (r := r) (s := s) (T := T) h) := by
  intro u v huv
  apply Lp.ext
  have hu := (tensorHsInclusion (g := g) (r := r) (s := s) h).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) u
  have hv := (tensorHsInclusion (g := g) (r := r) (s := s) h).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) v
  change timeL2Inclusion h u =ᵐ[timeMeasure T] _ at hu
  rw [huv] at hu
  filter_upwards [hu, hv] with q hqu hqv
  exact tensorHsInclusion_injective h (hqu.symm.trans hqv)

/-- At equal written orders the canonical inclusion is identity. -/
theorem timeL2Inclusion_refl_apply (u : timeL2 (TensorHs g r s a) T) :
    timeL2Inclusion (le_refl a) u = u := by
  apply Lp.ext
  filter_upwards [(tensorHsInclusion (g := g) (r := r) (s := s) (le_refl a)).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) u] with q hq
  exact hq.trans (tensorHsInclusion_refl_apply (u q))

/-- Successive Sobolev inclusions of time-L² fields compose canonically. -/
theorem timeL2Inclusion_trans_apply (hab : a ≤ b) (hbc : b ≤ c)
    (u : timeL2 (TensorHs g r s c) T) :
    timeL2Inclusion hab (timeL2Inclusion hbc u) = timeL2Inclusion (hab.trans hbc) u := by
  apply Lp.ext
  filter_upwards [(tensorHsInclusion (g := g) (r := r) (s := s) hab).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) (timeL2Inclusion hbc u),
    (tensorHsInclusion (g := g) (r := r) (s := s) hbc).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) u,
    (tensorHsInclusion (g := g) (r := r) (s := s) (hab.trans hbc)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) u] with q h1 h2 h3
  dsimp only [timeL2Inclusion] at *
  rw [h1, h2, h3, ← tensorHsInclusion_trans_apply]

/-- Equality of Sobolev exponents makes the canonical time-field inclusion bijective. -/
theorem timeL2Inclusion_bijective_of_eq (h : a = b) :
    Function.Bijective (timeL2Inclusion (g := g) (r := r) (s := s) (T := T) h.le) := by
  subst b
  exact ⟨timeL2Inclusion_injective le_rfl,
    fun u => ⟨u, timeL2Inclusion_refl_apply u⟩⟩

end RicciFlow.Analysis.Parabolic
