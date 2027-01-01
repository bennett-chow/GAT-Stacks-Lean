/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Analysis.Complex.ClosedMixedDdcTransfer

/-! # Moving the changed slot of a smooth mixed volume onto the test

The test is a function. The other factors are represented by a closed,
J-invariant form of complementary degree. We use the native normalization of ddᶜ.
-/

open Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff

namespace MMPCheck

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

attribute [local instance] ComplexManifold.realIsManifold

private theorem wedge_weight {a c : ℕ} (f : C^∞⟮𝓘(ℝ, E), X; ℝ⟯)
    (A : Form E X a) (B : Form E X c) : wedge A (f • B) = f • wedge A B := by
  apply ContMDiffSection.ext
  intro x
  exact ContinuousAlternatingMap.wedge_smul (f x) (A x) (B x) (ContinuousLinearMap.mul ℝ ℝ)

private theorem wedge_function {a : ℕ} (f : C^∞⟮𝓘(ℝ, E), X; ℝ⟯)
    (A : Form E X a) : wedge (ofFunction f f.contMDiff) A =
      castForm (by omega : a = 0 + a) (f • A) := by
  have h : wedge A (ofFunction f f.contMDiff) = f • A := by
    have he : ofFunction f f.contMDiff = f • oneForm E X := by
      ext x v
      change f x = f x * 1
      exact (mul_one _).symm
    rw [he, wedge_weight, wedge_oneForm]
  have he := wedge_comm (ofFunction f f.contMDiff) A
  simp only [Nat.zero_mul, pow_zero, one_smul, h] at he
  exact he

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space X] [SecondCountableTopology X]

/-- The change of one potential is transferred to the compactly supported test
with a plus sign. No compactness of the regular locus is required. -/
theorem mixed_stokes_scalar {n p : ℕ} (h : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (u φ : C^∞⟮𝓘(ℝ, E), X; ℝ⟯) (hφ : HasCompactSupport (φ : X → ℝ))
    (T : Form E X (2 * p)) (hT : exteriorDerivative T = 0)
    (hJ : jPullback jPullbackSmooth T = T) :
    topIntegral b (φ • castForm h (wedge (manifoldDdc J u u.contMDiff) T)) =
      topIntegral b (u • castForm h (wedge (manifoldDdc J φ φ.contMDiff) T)) := by
  have h₀ : VanishesOff (ofFunction φ φ.contMDiff) (tsupport (φ : X → ℝ)) := by
    intro x hx
    ext v
    change φ x = 0
    exact image_eq_zero_of_notMem_tsupport hx
  have he := ClosedMixedDdcTransfer.topIntegral_ddc_wedge_test
    (by omega : 2 + (0 + 2 * p) = n * 2) b u (ofFunction φ φ.contMDiff) ⟨_, hφ, h₀⟩ T hT hJ
  rw [wedge_function, castForm_wedge_right, castForm_castForm, wedge_weight,
    castForm_fun_smul, formDdc_ofFunction] at he
  exact he

/-- For a compact resolution, taking the total mass kills the changed slot.
This version does not require J-invariance of the other factors. -/
theorem mixed_stokes_total [CompactSpace X] {n a : ℕ} (h : 2 + a = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (u : C^∞⟮𝓘(ℝ, E), X; ℝ⟯)
    (T : Form E X a) (hT : exteriorDerivative T = 0) :
    topIntegral b (castForm h (wedge (manifoldDdc J u u.contMDiff) T)) = 0 :=
  topIntegral_castForm_exteriorDerivative_wedge_eq_zero b
    (manifoldDc J u u.contMDiff) hT h isCompact_univ
    (fun x hx => (hx (mem_univ x)).elim)

end MMPCheck
