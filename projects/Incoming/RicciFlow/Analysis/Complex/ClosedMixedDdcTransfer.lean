/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.CurrentLinear
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositivityStokes
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth

/-!
# Native ddC transfer past closed mixed factors

Closed J-invariant even forms stay unchanged when ddC is transferred to a
compact test form. The original operators, signs and top-form integral are used.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff
namespace ComplexManifold.ClosedMixedDdcTransfer
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

private theorem derivative_wedge_closed {m q : ℕ} (η : Form E M m) (T : Form E M q)
    (hT : exteriorDerivative T = 0) :
    exteriorDerivative (wedge η T) =
      castForm (by omega : (m + 1) + q = (m + q) + 1)
        (wedge (exteriorDerivative η) T) := by
  have he := exteriorDerivative_wedge η T
  rw [hT, form_wedge_zero, smul_zero, add_zero] at he
  change castForm (Nat.add_assoc m q 1) (exteriorDerivative (wedge η T)) =
    castForm (by omega : (m + 1) + q = m + (q + 1))
      (wedge (exteriorDerivative η) T) at he
  have he' := congrArg (castForm (Nat.add_assoc m q 1).symm) he
  simpa only [castForm_castForm, castForm_rfl] using he'

private theorem dc_wedge_closed_invariant {m p : ℕ} (η : Form E M m)
    (T : Form E M (2 * p)) (hT : exteriorDerivative T = 0)
    (hJT : jPullback jPullbackSmooth T = T) :
    formDc jPullbackSmooth (wedge η T) =
      castForm (by omega : (m + 1) + 2 * p = (m + 2 * p) + 1)
        (wedge (formDc jPullbackSmooth η) T) := by
  have hs : (-1 : ℝ) ^ (m + 2 * p + 1) / 2 = (-1 : ℝ) ^ (m + 1) / 2 := by
    rw [show m + 2 * p + 1 = (m + 1) + 2 * p by omega, pow_add, pow_mul]
    norm_num
  unfold formDc
  rw [jPullback_wedge, hJT, derivative_wedge_closed _ _ hT,
    jPullback_castForm, jPullback_wedge, hJT, hs, smul_wedge, castForm_smul]

/-- Canonical ddC acts only on the test factor when the other native factor
is closed, J-invariant and even-dimensional in degree. -/
theorem formDdc_wedge_closed_invariant {m p : ℕ}
    (η : Form E M m) (T : Form E M (2 * p))
    (hT : exteriorDerivative T = 0)
    (hJT : jPullback jPullbackSmooth T = T) :
    formDdc jPullbackSmooth (wedge η T) =
      castForm (by omega : (m + 2) + 2 * p = (m + 2 * p) + 2)
        (wedge (formDdc jPullbackSmooth η) T) := by
  unfold formDdc
  rw [dc_wedge_closed_invariant η T hT hJT, exteriorDerivative_castForm,
    derivative_wedge_closed _ _ hT, castForm_castForm]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M]

/-- Native compact-test integration by parts, with plus sign and original
normalization. Only the test form needs compact support, not the mixed factor. -/
theorem topIntegral_ddc_wedge_test {n m p : ℕ}
    (hdeg : 2 + (m + 2 * p) = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (η : Form E M m) (hη : IsTestForm η) (T : Form E M (2 * p))
    (hT : exteriorDerivative T = 0)
    (hJT : jPullback jPullbackSmooth T = T) :
    topIntegral b (castForm hdeg (wedge (manifoldDdc J u u.contMDiff) (wedge η T))) =
      topIntegral b (u • castForm (by omega : (m + 2) + 2 * p = n * 2)
        (wedge (formDdc jPullbackSmooth η) T)) := by
  obtain ⟨K, hK, hηK⟩ := hη
  have ht : VanishesOff (wedge η T) K := vanishesOff_wedge_left hηK T
  have he := weightedTopIntegral_castForm_formDdc_eq_smooth jPullbackSmooth b
    (by omega : m + 2 * p + 2 = n * 2) u (wedge η T) hK ht
  have hsupport := vanishesOff_castForm_formDdc jPullbackSmooth
    (by omega : m + 2 * p + 2 = n * 2) hK ht
  rw [weightedTopIntegral_eq_topIntegral_smul b u u (fun _ => rfl) _
    ⟨K, hK, hsupport⟩, formDdc_wedge_closed_invariant η T hT hJT,
    castForm_castForm] at he
  exact he.symm

end ComplexManifold.ClosedMixedDdcTransfer
