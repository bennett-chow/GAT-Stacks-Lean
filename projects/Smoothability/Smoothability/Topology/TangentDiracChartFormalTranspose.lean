/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartFormalCoefficients
public import Smoothability.LinearAlgebra.SpinorHermitianIntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Genuine local integration by parts for the original chart formal transpose -/
public section
noncomputable section
open Bundle TauCeti Module Set MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem fderiv_complexOperator_apply {a : F → S →L[ℂ] S} {g : F → S}
    {x : F} (ha : DifferentiableAt ℝ a x) (hg : DifferentiableAt ℝ g x) (v : F) :
    fderiv ℝ (fun y => a y (g y)) x v =
      a x (fderiv ℝ g x v) + (fderiv ℝ a x v) (g x) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have h := (R.hasFDerivAt.comp x ha.hasFDerivAt).clm_apply hg.hasFDerivAt
  have hd := congrArg (fun L : F →L[ℝ] S => L v) h.fderiv
  exact hd

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace F] [BorelSpace F] (s : TangentSpinLift I M)

/-- The actual original finite-direction transpose is proved by integration by
parts against compact tests. The second factor need only be C1 on the genuine
chart overlap; all integrability is derived, without any global extension. -/
theorem integrable_and_integral_spinorDiracChartOperator_transpose
    (μ : Measure F) [IsAddHaarMeasure μ] (a b : M) (β : Basis (Fin 4) ℝ F)
    (Ω : Set F) (ho : IsOpen Ω) (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (φ g : F → S) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hg : ContDiffOn ℝ 1 g Ω) :
    Integrable (fun y => spinorHermitian (s.spinorDiracChartOperator a b φ y) (g y)) μ ∧
    Integrable (fun y => spinorHermitian (φ y)
      (s.spinorDiracChartFormalTranspose a b β g y)) μ ∧
    (∫ y, spinorHermitian (s.spinorDiracChartOperator a b φ y) (g y) ∂μ) =
      ∫ y, spinorHermitian (φ y) (s.spinorDiracChartFormalTranspose a b β g y) ∂μ := by
  let _ : FiniteDimensional ℝ F := β.finiteDimensional_of_finite
  let A := fun j => s.spinorDiracChartPrincipalCoefficient a b β j
  let B := s.spinorDiracChartZeroCoefficient a b
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have happly {C : F → S →L[ℂ] S} (hC : ContDiffOn ℝ 1 C Ω) :
      ContDiffOn ℝ 1 (fun y => C y (g y)) Ω :=
    (R.contDiff.comp_contDiffOn hC).clm_apply hg
  have hA (j : Fin 4) : ContDiffOn ℝ 1 (A j) Ω :=
    (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb).of_le (by simp)
  have hB : ContDiffOn ℝ 1 B Ω :=
    (s.contDiffOn_spinorDiracChartZeroCoefficient a b Ω hΩ hb).of_le (by simp)
  let z := fun y => spinorHermitian (φ y) (spinorHermitianAdjointRealCLM (B y) (g y))
  let l := fun j y => -spinorHermitian (fderiv ℝ φ y (β j)) (A j y (g y))
  let r := fun j y => spinorHermitian (φ y)
    (fderiv ℝ (fun x => A j x (g x)) y (β j))
  have hibp (j : Fin 4) := integrable_and_integral_spinorHermitian_fderiv_on
    μ Ω ho φ (fun y => A j y (g y)) hφ hc hs (happly (hA j)) (β j)
  have hz : Integrable z μ :=
    (integrable_and_integral_spinorHermitian_fderiv_on μ Ω ho φ
      (fun y => spinorHermitianAdjointRealCLM (B y) (g y)) hφ hc hs
      (happly (spinorHermitianAdjointRealCLM.contDiff.comp_contDiffOn hB)) (β 0)).2.2.1
  have hl (j : Fin 4) : Integrable (l j) μ := (hibp j).1.neg
  have hr (j : Fin 4) : Integrable (r j) μ := (hibp j).2.1
  have he (j : Fin 4) : (∫ y, l j y ∂μ) = ∫ y, r j y ∂μ := by
    change (∫ y, -spinorHermitian (fderiv ℝ φ y (β j)) (A j y (g y)) ∂μ) = _
    rw [integral_neg, (hibp j).2.2.2, neg_neg]
  have hp (y : F) : spinorHermitian (s.spinorDiracChartOperator a b φ y) (g y) =
      (∑ j : Fin 4, l j y) + z y := by
    rw [s.spinorDiracChartOperator_eq_fixedDirections a b β φ y]
    simp only [map_add, LinearMap.add_apply, _root_.map_sum, LinearMap.sum_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [spinorHermitian_apply_adjoint,
        s.spinorHermitianAdjoint_spinorDiracChartPrincipalCoefficient,
        _root_.neg_apply, map_neg]
    · exact spinorHermitian_apply_adjoint (B y) (φ y) (g y)
  have hq (y : F) : spinorHermitian (φ y)
      (s.spinorDiracChartFormalTranspose a b β g y) = (∑ j : Fin 4, r j y) + z y := by
    by_cases hy : y ∈ Ω
    · have hd (j : Fin 4) := fderiv_complexOperator_apply
        ((hA j).differentiableOn_one.differentiableAt (ho.mem_nhds hy))
        (hg.differentiableOn_one.differentiableAt (ho.mem_nhds hy)) (β j)
      simp only [r, hd, spinorDiracChartFormalTranspose,
        spinorDiracChartTransposeZeroCoefficient, _root_.add_apply, _root_.sum_apply,
        map_add, _root_.map_sum, Finset.sum_add_distrib, z, A, B]
      abel
    · have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hy (hs ht))
      simp only [r, z, hzero, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, add_zero]
  have hli := (integrable_finsetSum Finset.univ (fun j _ => hl j)).add hz
  have hri := (integrable_finsetSum Finset.univ (fun j _ => hr j)).add hz
  refine ⟨hli.congr (Filter.Eventually.of_forall fun y => (hp y).symm),
    hri.congr (Filter.Eventually.of_forall fun y => (hq y).symm), ?_⟩
  simp_rw [hp, hq]
  rw [integral_add (integrable_finsetSum Finset.univ (fun j _ => hl j)) hz,
    integral_add (integrable_finsetSum Finset.univ (fun j _ => hr j)) hz,
    integral_finsetSum _ (fun j _ => hl j), integral_finsetSum _ (fun j _ => hr j)]
  simp only [he]

end Smoothability.TangentSpinLift
