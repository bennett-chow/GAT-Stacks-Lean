/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted extension of Peng Lu's closed mixed factor calculation.
-/
import RicciFlow.Analysis.Complex.ClosedMixedDdcTransfer

/-! # Moving ddᶜ past a fixed factor

A constant complementary form in a complex chart is closed, as is its
pullback by J. This suffices even when the form is not J-invariant. The
two appearances of the sign from its degree cancel in dᶜ.
-/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.ClosedMixedDdcTransfer
open scoped Manifold ContDiff
open private derivative_wedge_closed from RicciFlow.Analysis.Complex.ClosedMixedDdcTransfer

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

private theorem test_dc_wedge {m p : ℕ} (η : Form E M m) (β : Form E M p)
    (hJβ : exteriorDerivative (jPullback jPullbackSmooth β) = 0) :
    formDc jPullbackSmooth (wedge η β) =
      castForm (by omega : (m + 1) + p = (m + p) + 1)
        (wedge (formDc jPullbackSmooth η) β) := by
  have hs : ((-1 : ℝ) ^ (m + p + 1) / 2) * (-1 : ℝ) ^ p = (-1 : ℝ) ^ (m + 1) / 2 := by
    rw [div_mul_eq_mul_div, ← pow_add, show m + p + 1 + p = m + 1 + 2 * p by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  unfold formDc
  rw [jPullback_wedge, derivative_wedge_closed _ _ hJβ, jPullback_castForm,
    jPullback_wedge, jPullback_jPullback, wedge_smul, castForm_smul, smul_smul,
    hs, smul_wedge, castForm_smul]

/-- If β and its J-pullback are closed, ddᶜ acts only on the other factor. -/
theorem test_ddc_wedge {m p : ℕ} (η : Form E M m) (β : Form E M p)
    (hβ : exteriorDerivative β = 0)
    (hJβ : exteriorDerivative (jPullback jPullbackSmooth β) = 0) :
    formDdc jPullbackSmooth (wedge η β) =
      castForm (by omega : (m + 2) + p = (m + p) + 2)
        (wedge (formDdc jPullbackSmooth η) β) := by
  unfold formDdc
  rw [test_dc_wedge η β hJβ, exteriorDerivative_castForm,
    derivative_wedge_closed _ _ hβ, castForm_castForm]

private theorem test_ddc_cast {k l : ℕ} (h : k = l) (α : Form E M k) :
    formDdc jPullbackSmooth (castForm h α) =
      castForm (by omega : k + 2 = l + 2) (formDdc jPullbackSmooth α) := by
  subst h
  simp only [castForm_rfl]

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- A test obtained by multiplying β by a smooth function has the
ordinary scalar complex Hessian in its first two slots of the wedge. -/
theorem test_ddc_smul [FiniteDimensional ℂ E] {p : ℕ}
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : Form E M p) (hβ : exteriorDerivative β = 0)
    (hJβ : exteriorDerivative (jPullback jPullbackSmooth β) = 0) :
    formDdc jPullbackSmooth (f • β) =
      castForm (Nat.add_comm 2 p) (wedge (manifoldDdc J f f.contMDiff) β) := by
  have hf : f • β = castForm (Nat.zero_add p) (wedge (ofFunction f f.contMDiff) β) := by
    apply ContMDiffSection.ext
    intro x
    exact (ContinuousAlternatingMap.zeroForm_wedgeProduct
      ((ofFunction f f.contMDiff) x) (β x)).symm
  rw [hf, test_ddc_cast, test_ddc_wedge _ _ hβ hJβ, formDdc_ofFunction, castForm_castForm]

end MMPCheck
end
