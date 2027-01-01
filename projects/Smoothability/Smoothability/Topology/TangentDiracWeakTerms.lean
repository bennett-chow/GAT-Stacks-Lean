/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.CompactCoefficientIntegrability
public import Smoothability.Topology.TangentDiracChartFormalCoefficients
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Separate integrability of the original local Dirac weak-equation terms -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- Each term of the ORIGINAL formal-transpose weak equation is genuinely
integrable over whole Haar. Only local L2 of the unknown is required; actual
coefficient smoothness and compact scalar-test support provide every bound. -/
theorem integrable_spinorDiracChart_weak_terms (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    (a b : M) (β : Basis (Fin 4) ℝ F) (Ω : Set F) (ho : IsOpen Ω)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (w : F → S) (hw : MemLp w 2 (μ.restrict Ω))
    (η : F → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ω) :
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    let Z := fun y => (s.spinorDiracChartTransposeZeroCoefficient a b β y).restrictScalars ℝ
    (∀ j, Integrable (fun y => fderiv ℝ η y (β j) • C j y (w y)) μ) ∧
      (∀ j, Integrable (fun y => η y • fderiv ℝ (C j) y (β j) (w y)) μ) ∧
      Integrable (fun y => η y • Z y (w y)) μ ∧
      Integrable (fun y => η y •
        spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y) (w y)) μ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  let C := fun j y => R (s.spinorDiracChartPrincipalCoefficient a b β j y)
  let Z := fun y => R (s.spinorDiracChartTransposeZeroCoefficient a b β y)
  let B := fun y => R (spinorHermitianAdjointRealCLM (s.spinorDiracChartZeroCoefficient a b y))
  have hC (j : Fin 4) : ContDiffOn ℝ ∞ (C j) Ω :=
    R.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb)
  have hZ : ContDiffOn ℝ ∞ Z Ω := R.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartTransposeZeroCoefficient a b β Ω ho hΩ hb)
  have hB : ContDiffOn ℝ ∞ B Ω := R.contDiff.comp_contDiffOn
    (spinorHermitianAdjointRealCLM.contDiff.comp_contDiffOn
      (s.contDiffOn_spinorDiracChartZeroCoefficient a b Ω hΩ hb))
  have hterm (ρ : F → ℝ) (hρ : ContinuousOn ρ Ω)
      (hρ0 : ∀ y, y ∉ tsupport η → ρ y = 0)
      (A : F → S →L[ℝ] S) (hA : ContinuousOn A Ω) :
      Integrable (fun y => ρ y • A y (w y)) μ := by
    change Integrable (fun y => (ρ y • A y) (w y)) μ
    apply integrable_clm_apply_of_memLp_two_restrict μ Ω (tsupport η)
      hc.isCompact hs (fun y => ρ y • A y) ((hρ.mono hs).smul (hA.mono hs))
      _ w hw
    intro y hy
    rw [hρ0 y hy]
    exact _root_.zero_smul ℝ (A y)
  have hη0 (y : F) (hy : y ∉ tsupport η) : η y = 0 :=
    image_eq_zero_of_notMem_tsupport hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    apply hterm (fun y => fderiv ℝ η y (β j))
      (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
      _ (C j) (hC j).continuousOn
    intro y hy
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply]
  · intro j
    exact hterm η hη.continuous.continuousOn hη0
      (fun y => fderiv ℝ (C j) y (β j))
      (((hC j).fderiv_of_isOpen (m := ∞) ho (by simp)).clm_apply contDiffOn_const).continuousOn
  · exact hterm η hη.continuous.continuousOn hη0 Z hZ.continuousOn
  · exact hterm η hη.continuous.continuousOn hη0 B hB.continuousOn

end Smoothability.TangentSpinLift
