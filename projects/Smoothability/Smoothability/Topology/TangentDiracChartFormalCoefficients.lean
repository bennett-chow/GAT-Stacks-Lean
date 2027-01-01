/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartCoefficients
public import Smoothability.LinearAlgebra.SpinorHermitianAdjoint

/-! # Actual coefficients of the original chart Dirac formal transpose -/
public section
noncomputable section
open Bundle TauCeti Module Set
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The fixed ORIGINAL negative Clifford coefficient is skew-adjoint for the
literal original Hermitian form, without changing its Pi norm. -/
theorem spinorHermitianAdjoint_diracCliffordCoordinate (i : Fin 4) :
    spinorHermitianAdjointRealCLM (diracCliffordCoordinate i) =
      -diracCliffordCoordinate i := by
  have hm : LinearMap.toMatrix' (diracCliffordCoordinate i).toLinearMap =
      (-Complex.I) • symbol (Pi.single i 1) := by
    change LinearMap.toMatrix' ((-Complex.I) • Matrix.toLin' (symbol (Pi.single i 1))) = _
    rw [map_smul, LinearMap.toMatrix'_toLin']
  apply ContinuousLinearMap.ext
  intro v
  rw [spinorHermitianAdjointRealCLM_apply, hm, Matrix.conjTranspose_smul,
    symbol_conjTranspose, Matrix.smul_mulVec]
  have hI : star (-Complex.I) = Complex.I := Complex.conj_neg_I
  rw [hI]
  change Complex.I • (symbol (Pi.single i 1) *ᵥ v) =
    -((-Complex.I) • (symbol (Pi.single i 1) *ᵥ v))
  simp only [neg_smul, neg_neg]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- Actual principal coefficients are real combinations of the original
skew-adjoint Clifford matrices, including in a nonorthogonal fixed basis. -/
theorem spinorHermitianAdjoint_spinorDiracChartPrincipalCoefficient
    (a b : M) (β : Basis (Fin 4) ℝ F) (j : Fin 4) (y : F) :
    spinorHermitianAdjointRealCLM (s.spinorDiracChartPrincipalCoefficient a b β j y) =
      -s.spinorDiracChartPrincipalCoefficient a b β j y := by
  simp only [spinorDiracChartPrincipalCoefficient, map_sum, map_smul,
    spinorHermitianAdjoint_diracCliffordCoordinate, smul_neg, Finset.sum_neg_distrib]

/-- The zeroth-order formal-transpose coefficient includes the derivative of
EVERY actual principal coefficient. Its sign uses their proved skew-adjointness. -/
@[expose] def spinorDiracChartTransposeZeroCoefficient (a b : M)
    (β : Basis (Fin 4) ℝ F) (y : F) : S →L[ℂ] S :=
  spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y) +
    ∑ j : Fin 4, fderiv ℝ (s.spinorDiracChartPrincipalCoefficient a b β j) y (β j)

/-- The finite-direction formal-transpose expression on the ORIGINAL chart.
Its relation to the metric density will be proved separately by Green and IBP. -/
@[expose] def spinorDiracChartFormalTranspose (a b : M)
    (β : Basis (Fin 4) ℝ F) (φ : F → S) (y : F) : S :=
  (∑ j : Fin 4, s.spinorDiracChartPrincipalCoefficient a b β j y
    (fderiv ℝ φ y (β j))) + s.spinorDiracChartTransposeZeroCoefficient a b β y (φ y)

/-- The actual transpose zero coefficient is smooth on every genuine OPEN
chart overlap, with all coefficient derivatives obtained from original geometry. -/
theorem contDiffOn_spinorDiracChartTransposeZeroCoefficient (a b : M)
    (β : Basis (Fin 4) ℝ F) (Ω : Set F) (ho : IsOpen Ω)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b) :
    ContDiffOn ℝ ∞ (s.spinorDiracChartTransposeZeroCoefficient a b β) Ω := by
  have hz := spinorHermitianAdjointRealCLM.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartZeroCoefficient a b Ω hΩ hb)
  have hd (j : Fin 4) : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (s.spinorDiracChartPrincipalCoefficient a b β j) y (β j)) Ω :=
    ((s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb).fderiv_of_isOpen
      ho (by simp)).clm_apply contDiffOn_const
  exact hz.add (ContDiffOn.sum fun j _ => hd j)

end Smoothability.TangentSpinLift
