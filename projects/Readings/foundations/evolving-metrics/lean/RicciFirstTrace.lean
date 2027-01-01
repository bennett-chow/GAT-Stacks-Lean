/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.ChristoffelCoordinates

/-! # The first trace in the variation of Ricci -/

noncomputable section

namespace RicciFlow.Geometry.RicciFirstTrace

-- BEGIN READER trace_in_a_fixed_frame
theorem trace_in_a_fixed_frame {ι : Type*} [Fintype ι]
    (curvature : ℝ → ι → ι → ℝ) (first second : ι → ℝ) {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => curvature s k k) (first k - second k) t) :
    HasDerivAt (fun s => ∑ k, curvature s k k) ((∑ k, first k) - ∑ k, second k) t := by
  simpa only [Finset.sum_sub_distrib] using HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => h k)
-- END READER trace_in_a_fixed_frame

-- BEGIN READER conformal_contraction
theorem conformal_contraction {n : ℕ} (H : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, H i j = H j i) (i j : Fin n) :
    (∑ k, ((if k = i then H k j else 0) + (if k = j then H k i else 0) -
      (if i = j then H k k else 0))) - (∑ _ : Fin n, H i j) =
      (2 - n : ℝ) * H i j - (if i = j then ∑ k, H k k else 0) := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hsymm j i]
  split_ifs <;> simp_all <;> ring
-- END READER conformal_contraction

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M]

-- BEGIN READER geometric_ricci_derivative
theorem geometric_ricci_derivative {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → M → CoordinateIdx (𝕜 := ℝ) E → CoordinateIdx (𝕜 := ℝ) E →
      CoordinateIdx (𝕜 := ℝ) E → ℝ)
    (Rm : ℝ → Tensor13Section (I := I) (M := M)) (p : M)
    (htrace : ∀ s ∈ D.carrier, ricciTensorRealizesRm13Trace (I := I) (S.ricci s) (Rm s))
    (hconn : ∀ s ∈ D.carrier, rm13RealizesConnection (I := I) (S.family.connection s) (Rm s))
    (hchart : ∀ s ∈ D.carrier, ConnectionCurvatureCoordAt (I := I) (S.family.connection s) p)
    (hA : ChristoffelVariationEquationInFrameOn (I := I) S (coordinateFrameAt (I := I) p)
      (coordinateFrameAt_isLocalFrame_one (I := I) p) A)
    (hmixed : ChristoffelVariationMixedDerivativeInFrameOnRegular (I := I) S
      (coordinateFrameAt (I := I) p) (coordinateFrameAt_isLocalFrame_one (I := I) p) A)
    (t : D.RegularTime) (i j : CoordinateIdx (𝕜 := ℝ) E) :
    let dA := christoffelVariationCovDerivCoordAt (I := I) (S.family.connection t) A t p
    HasDerivWithinAt (fun s => ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) p) s p i j)
      (∑ k, (dA k k i j - dA i k k j)) D.carrier (t : ℝ) := by
  have h := ricciVariationFormulaInCoordFrameAt_of_christoffelVariation
    (I := I) S A Rm p htrace hconn hchart hA hmixed t p (Set.mem_singleton p) i j
  simpa only [ricciVariationFromConnectionRHSInFrame, Finset.sum_sub_distrib] using h
-- END READER geometric_ricci_derivative

end RicciFlow.Geometry.RicciFirstTrace
