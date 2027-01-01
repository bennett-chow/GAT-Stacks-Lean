/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the real frames for the initial current.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.WeightedIntegral

/-! # Real frames and the common Haar factor in a chart

Transporting the degree of a top form reindexes the ordered frame by the
inverse identification. Keeping this frame in every coefficient, we can
replace its Haar measure by the model Haar measure at the cost of the same
positive factor in all three terms of the current identity.
-/

noncomputable section
open Set MeasureTheory ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}

section Forms

variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {k : ℕ}
attribute [local instance] ComplexManifold.realIsManifold

/-- Read a top coefficient in the frame indexed by the original degree. -/
theorem chartTopCoefficient_cast (h : k = N) (c : OpenPartialHomeomorph V E)
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E V k) (z : E) :
    chartTopCoefficient c b (castForm h τ) z =
      chartTopCoefficient c (b.reindex (finCongr h).symm) τ z := by
  subst h
  rw [castForm_rfl, finCongr_refl, Equiv.refl_symm, Module.Basis.reindex_refl]

variable [MeasurableSpace E] [BorelSpace E]

/-- Reindexing the top degree and the frame together preserves the integral. -/
theorem chartTopIntegral_cast (h : k = N) (c : OpenPartialHomeomorph V E)
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E V k) :
    chartTopIntegral c b (castForm h τ) =
      chartTopIntegral c (b.reindex (finCongr h).symm) τ := by
  subst h
  rw [castForm_rfl, finCongr_refl, Equiv.refl_symm, Module.Basis.reindex_refl]

/-- Express the degree as `m + 2` without interchanging the factors in the wedge. -/
theorem chartTopIntegral_cast_wedge {m : ℕ} (hm : m + 2 = N)
    (c : OpenPartialHomeomorph V E) (b : Module.Basis (Fin N) ℝ E)
    (A : Form E V 2) (σ : Form E V m) :
    chartTopIntegral c b (castForm ((Nat.add_comm 2 m).trans hm) (wedge A σ)) =
      chartTopIntegral c (b.reindex (finCongr hm).symm)
        (castForm (Nat.add_comm 2 m) (wedge A σ)) := by
  rw [← castForm_castForm (Nat.add_comm 2 m) hm, chartTopIntegral_cast]

/-- The identical reindexing works for a weighted integral. -/
theorem weightedChartIntegral_cast (h : k = N) (c : OpenPartialHomeomorph V E)
    (b : Module.Basis (Fin N) ℝ E) (u : V → ℝ) (τ : Form E V k) :
    weightedChartIntegral c b u (castForm h τ) =
      weightedChartIntegral c (b.reindex (finCongr h).symm) u τ := by
  subst h
  rw [castForm_rfl, finCongr_refl, Equiv.refl_symm, Module.Basis.reindex_refl]

end Forms

variable [FiniteDimensional ℂ E]

/-- The comparison factor is strictly positive for every ordered basis. -/
theorem chart_frame_factor_pos (b : Module.Basis (Fin N) ℝ E) :
    0 < |b.det (modelBasisFin b)| :=
  abs_pos.mpr (b.isUnit_det (modelBasisFin b)).ne_zero

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem frame_measure (b : Module.Basis (Fin N) ℝ E) :
    b.addHaar = ENNReal.ofReal |b.det (modelBasisFin b)| • (modelHaar : Measure E) := by
  rw [← ofReal_abs_det_smul_addHaar b (modelBasisFin b), Module.Basis.addHaar_reindex]
  rfl

/-- Replace the measure alone, keeping the ordered frame in the integrand. -/
theorem integral_addHaar_model (b : Module.Basis (Fin N) ℝ E) (f : E → ℝ) :
    (∫ z, f z ∂b.addHaar) = |b.det (modelBasisFin b)| * ∫ z, f z ∂modelHaar := by
  rw [frame_measure, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- The same factor applies to the integral restricted to the chart target. -/
theorem setIntegral_addHaar_model (b : Module.Basis (Fin N) ℝ E) (D : Set E) (f : E → ℝ) :
    (∫ z in D, f z ∂b.addHaar) = |b.det (modelBasisFin b)| * ∫ z in D, f z ∂modelHaar := by
  rw [frame_measure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

end MMPCheck
end
