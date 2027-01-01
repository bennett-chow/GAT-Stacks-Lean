import Continuation.DiracHeat.Analysis.SpectralHeatSemigroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A concrete nonzero scalar heat evolution at every nonnegative time. -/
noncomputable section
open scoped NNReal
namespace Smoothability.DiracHeatConsumer

private def scalarBasis : HilbertBasis Unit ℂ ℂ :=
  (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

private theorem scalarBasis_unit : scalarBasis () = 1 := by
  simp [scalarBasis]

/-- The actual spectral constructor evolves the nonzero scalar 1 by exp(-t). -/
theorem scalar_heat_one (t : ℝ≥0) :
    scalarBasis.spectralHeat (fun _ => 1) (fun _ => zero_le_one) t (1 : ℂ) =
      (Real.exp (-(t : ℝ)) : ℂ) := by
  calc
    _ = scalarBasis.spectralHeat (fun _ => 1) (fun _ => zero_le_one) t (scalarBasis ()) :=
      congrArg (scalarBasis.spectralHeat (fun _ => 1) (fun _ => zero_le_one) t)
        scalarBasis_unit.symm
    _ = (Real.exp (-(1 : ℝ) * t) : ℂ) • scalarBasis () :=
      scalarBasis.spectralHeat_apply_basis (fun _ => 1) (fun _ => zero_le_one) t ()
    _ = _ := by simp only [scalarBasis_unit, neg_mul, one_mul, smul_eq_mul, mul_one]

/-- This concrete heat value never vanishes, including at positive times. -/
theorem scalar_heat_one_ne_zero (t : ℝ≥0) :
    scalarBasis.spectralHeat (fun _ => 1) (fun _ => zero_le_one) t (1 : ℂ) ≠ 0 := by
  rw [scalar_heat_one]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
end Smoothability.DiracHeatConsumer
