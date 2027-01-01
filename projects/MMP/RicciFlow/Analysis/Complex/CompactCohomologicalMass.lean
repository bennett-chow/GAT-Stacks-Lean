/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositivityStokes

/-!
# Compact cohomological wedge mass

Native global Stokes removes exact two-form perturbations from every factor of
an actual wedge power on the original compact complex manifold. No positivity
or bound on the potential is needed for this identity.
-/
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace ComplexManifold.CompactCohomologicalMass
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open PotentialCurrent PositivityStokes

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem cast_wedge_assoc {k l m N : ℕ} (h : k + l + m = N)
    (A : Form E M k) (B : Form E M l) (T : Form E M m) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : k + (l + m) = k + l + m)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

private theorem wedge_two_comm {k : ℕ} (A : Form E M 2) (B : Form E M k) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have h := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  rw [hs, one_smul] at h
  exact h

private theorem cast_swap_two {k q N : ℕ} (h : 2 + (k + q) = N)
    (A : Form E M 2) (B : Form E M k) (T : Form E M q) :
    castForm h (wedge A (wedge B T)) =
      castForm (by omega) (wedge B (wedge A T)) := by
  rw [← cast_wedge_assoc (by omega) A B T, wedge_two_comm A B,
    castForm_wedge_left, castForm_castForm, cast_wedge_assoc]

private theorem pow_succ_wedge {p q N : ℕ} (h : 2 * (p + 1) + q = N)
    (S : Form E M 2) (T : Form E M q) :
    castForm h (wedge (formWedgePow S (p + 1)) T) =
      castForm (by omega) (wedge S (wedge (formWedgePow S p) T)) := by
  change castForm h (wedge (castForm (by omega) (wedge S (formWedgePow S p))) T) = _
  rw [castForm_wedge_left, castForm_castForm, cast_wedge_assoc]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

/-- Exact perturbations do not change the top integral of a wedge power against
any closed complementary form on the original compact manifold. -/
theorem topIntegral_pow_add_exact {p q N : ℕ} (hdeg : 2 * p + q = N)
    (b : Module.Basis (Fin N) ℝ E) (θ : Form E M 2)
    (hθ : exteriorDerivative θ = 0) (α : Form E M 1)
    (T : Form E M q) (hT : exteriorDerivative T = 0) :
    topIntegral b (castForm hdeg
      (wedge (formWedgePow (θ + exteriorDerivative α) p) T)) =
    topIntegral b (castForm hdeg (wedge (formWedgePow θ p) T)) := by
  have hS : exteriorDerivative (θ + exteriorDerivative α) = 0 := by
    rw [exteriorDerivative_add, hθ, exteriorDerivative_sq, add_zero]
  induction p generalizing q with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ_wedge, pow_succ_wedge]
    have htail := exteriorDerivative_wedge_eq_zero
      (exteriorDerivative_formWedgePow hS p) hT
    rw [add_wedge, castForm_add, topIntegral_add b _ _ isCompact_univ isCompact_univ
      (vanishesOff_univ _) (vanishesOff_univ _),
      topIntegral_castForm_exteriorDerivative_wedge_eq_zero b α htail _
        isCompact_univ (vanishesOff_univ α), add_zero,
      cast_swap_two _ θ (formWedgePow (θ + exteriorDerivative α) p) T,
      cast_swap_two _ θ (formWedgePow θ p) T]
    exact ih (by omega) (wedge θ T) (exteriorDerivative_wedge_eq_zero hθ hT)

/-- The original left reference factor has mass independent of the smooth ddC
potential; the reference form and background form are only required to be closed. -/
theorem reference_mass_add_ddC {n : ℕ}
    (b : Module.Basis (Fin ((n + 1) * 2)) ℝ E)
    (B θ : Form E M 2) (hB : exteriorDerivative B = 0)
    (hθ : exteriorDerivative θ = 0) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    topIntegral b (castForm (by omega)
      (wedge B (formWedgePow (θ + manifoldDdc J φ φ.contMDiff) n))) =
    topIntegral b (castForm (by omega) (wedge B (formWedgePow θ n))) := by
  rw [wedge_two_comm B, wedge_two_comm B, castForm_castForm, castForm_castForm]
  exact topIntegral_pow_add_exact (by omega) b θ hθ (manifoldDc J φ φ.contMDiff) B hB

end ComplexManifold.CompactCohomologicalMass
