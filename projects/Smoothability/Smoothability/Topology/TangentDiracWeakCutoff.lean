/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracWeakTerms
public import Smoothability.Analysis.CompactCoefficientLp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Compact localization of the original weak Dirac equation, retaining forcing -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- A compact cutoff of an ORIGINAL local weak solution has whole-Haar L2
input and forcing. The forcing is the actual positive principal commutator;
it is not discarded. No derivative of the unknown is assumed or taken. -/
theorem spinorDiracChart_weak_cutoff (μ : Measure F) [Measure.IsAddHaarMeasure μ]
    (a b : M) (β : Basis (Fin 4) ℝ F) (Ω : Set F) (ho : IsOpen Ω)
    (hΩ : Ω ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ Ω, (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (w : F → S) (hw : MemLp w 2 (μ.restrict Ω))
    (χ : F → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) :
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    let Z := fun y => (s.spinorDiracChartTransposeZeroCoefficient a b β y).restrictScalars ℝ
    (∀ η : F → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (0 : S) = -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (w y) ∂μ) -
        (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (w y) ∂μ) +
          ∫ y, η y • Z y (w y) ∂μ) →
    let u := fun y => χ y • w y
    let f := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (w y)
    MemLp u 2 μ ∧ MemLp f 2 μ ∧
      (∀ y, y ∉ tsupport χ → u y = 0 ∧ f y = 0) ∧
      ∀ η : F → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        Integrable (fun y => η y • f y) μ ∧
        (∀ j, Integrable (fun y => fderiv ℝ η y (β j) • C j y (u y)) μ) ∧
        (∀ j, Integrable (fun y => η y • fderiv ℝ (C j) y (β j) (u y)) μ) ∧
        Integrable (fun y => η y • Z y (u y)) μ ∧
        (∫ y, η y • f y ∂μ) =
          -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (u y) ∂μ) -
            (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (u y) ∂μ) +
              ∫ y, η y • Z y (u y) ∂μ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let R := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  let C := fun j y => R (s.spinorDiracChartPrincipalCoefficient a b β j y)
  let Z := fun y => R (s.spinorDiracChartTransposeZeroCoefficient a b β y)
  dsimp only
  intro hweak
  let u := fun y => χ y • w y
  let f := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (w y)
  have hC (j : Fin 4) : ContDiffOn ℝ ∞ (C j) Ω := R.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartPrincipalCoefficient a b β j Ω hΩ hb)
  have hZ : ContDiffOn ℝ ∞ Z Ω := R.contDiff.comp_contDiffOn
    (s.contDiffOn_spinorDiracChartTransposeZeroCoefficient a b β Ω ho hΩ hb)
  have hdC (j : Fin 4) : ContinuousOn (fun y => fderiv ℝ (C j) y (β j)) Ω :=
    (((hC j).fderiv_of_isOpen (m := ∞) ho (by simp)).clm_apply contDiffOn_const).continuousOn
  have hχ0 (y : F) (hy : y ∉ tsupport χ) : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hdχ0 (y : F) (hy : y ∉ tsupport χ) (j : Fin 4) : fderiv ℝ χ y (β j) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply]
  have hprod (ρ : F → ℝ) (hρ : ContinuousOn ρ (tsupport χ))
      (hρ0 : ∀ y, y ∉ tsupport χ → ρ y = 0)
      (A : F → S →L[ℝ] S) (hA : ContinuousOn A (tsupport χ)) :
      MemLp (fun y => ρ y • A y (w y)) 2 μ ∧
        Integrable (fun y => ρ y • A y (w y)) μ := by
    have hk : ContinuousOn (fun y => ρ y • A y) (tsupport χ) := hρ.smul hA
    have hk0 (y : F) (hy : y ∉ tsupport χ) : ρ y • A y = 0 := by
      rw [hρ0 y hy]
      exact zero_smul ℝ (A y)
    exact ⟨memLp_two_clm_apply_of_memLp_two_restrict μ Ω (tsupport χ)
      hc.isCompact hs _ hk hk0 w hw,
      integrable_clm_apply_of_memLp_two_restrict μ Ω (tsupport χ)
        hc.isCompact hs _ hk hk0 w hw⟩
  have hu : MemLp u 2 μ :=
    (hprod χ hχ.continuous.continuousOn hχ0 (fun _ => ContinuousLinearMap.id ℝ S)
      continuousOn_const).1
  have hfpart (j : Fin 4) : MemLp (fun y => fderiv ℝ χ y (β j) • C j y (w y)) 2 μ :=
    (hprod (fun y => fderiv ℝ χ y (β j))
      ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (fun y hy => hdχ0 y hy j) (C j) ((hC j).continuousOn.mono hs)).1
  have hf : MemLp f 2 μ := memLp_finsetSum Finset.univ (fun j _ => hfpart j)
  refine ⟨hu, hf, ?_, ?_⟩
  · intro y hy
    simp only [hχ0 y hy, hdχ0 y hy, zero_smul, Finset.sum_const_zero, and_self]
  · intro η hη _
    let ψ := fun y => η y * χ y
    have hψ : ContDiff ℝ ∞ ψ := hη.mul hχ
    have hcψ : HasCompactSupport ψ := hc.mul_left
    have hsψ : tsupport ψ ⊆ Ω := tsupport_mul_subset_right.trans hs
    have heq := hweak ψ hψ hcψ hsψ
    change (0 : S) = -(∑ j : Fin 4, ∫ y, fderiv ℝ ψ y (β j) • C j y (w y) ∂μ) -
      (∑ j : Fin 4, ∫ y, ψ y • fderiv ℝ (C j) y (β j) (w y) ∂μ) +
        ∫ y, ψ y • Z y (w y) ∂μ at heq
    have hcross (j : Fin 4) : Integrable
        (fun y => η y • (fderiv ℝ χ y (β j) • C j y (w y))) μ := by
      simpa only [mul_smul] using
        (hprod (fun y => η y * fderiv ℝ χ y (β j))
          (hη.continuous.mul ((hχ.continuous_fderiv (by simp)).clm_apply
            continuous_const)).continuousOn
          (fun y hy => by rw [hdχ0 y hy j, mul_zero])
          (C j) ((hC j).continuousOn.mono hs)).2
    have hl (j : Fin 4) : Integrable
        (fun y => fderiv ℝ η y (β j) • C j y (u y)) μ := by
      simpa only [u, map_smul, mul_smul] using
        (hprod (fun y => fderiv ℝ η y (β j) * χ y)
          (((hη.continuous_fderiv (by simp)).clm_apply continuous_const).mul
            hχ.continuous).continuousOn
          (fun y hy => by rw [hχ0 y hy, mul_zero])
          (C j) ((hC j).continuousOn.mono hs)).2
    have hd (j : Fin 4) : Integrable
        (fun y => η y • fderiv ℝ (C j) y (β j) (u y)) μ := by
      simpa only [u, map_smul, mul_smul] using
        (hprod (fun y => η y * χ y) (hη.continuous.mul hχ.continuous).continuousOn
          (fun y hy => by rw [hχ0 y hy, mul_zero])
          (fun y => fderiv ℝ (C j) y (β j)) ((hdC j).mono hs)).2
    have hz : Integrable (fun y => η y • Z y (u y)) μ := by
      simpa only [u, map_smul, mul_smul] using
        (hprod (fun y => η y * χ y) (hη.continuous.mul hχ.continuous).continuousOn
          (fun y hy => by rw [hχ0 y hy, mul_zero]) Z (hZ.continuousOn.mono hs)).2
    have hfi : Integrable (fun y => η y • f y) μ := by
      simpa only [f, Finset.smul_sum] using
        integrable_finsetSum Finset.univ (fun j _ => hcross j)
    have hfirst (j : Fin 4) :
        (∫ y, fderiv ℝ ψ y (β j) • C j y (w y) ∂μ) =
          (∫ y, η y • (fderiv ℝ χ y (β j) • C j y (w y)) ∂μ) +
            ∫ y, fderiv ℝ η y (β j) • C j y (u y) ∂μ := by
      rw [← integral_add (hcross j) (hl j)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp only [ψ]
        rw [fderiv_fun_mul (hη.differentiable (by simp) y) (hχ.differentiable (by simp) y)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, add_smul,
          mul_smul, u, map_smul]
        rw [smul_comm (χ y) (fderiv ℝ η y (β j))]
    have hsecond (j : Fin 4) :
        (∫ y, ψ y • fderiv ℝ (C j) y (β j) (w y) ∂μ) =
          ∫ y, η y • fderiv ℝ (C j) y (β j) (u y) ∂μ := by
      simp only [ψ, u, map_smul, mul_smul]
    have hzero : (∫ y, ψ y • Z y (w y) ∂μ) = ∫ y, η y • Z y (u y) ∂μ := by
      simp only [ψ, u, map_smul, mul_smul]
    have hforce : (∫ y, η y • f y ∂μ) =
        ∑ j : Fin 4, ∫ y, η y • (fderiv ℝ χ y (β j) • C j y (w y)) ∂μ := by
      simp only [f, Finset.smul_sum]
      exact integral_finsetSum Finset.univ (fun j _ => hcross j)
    simp_rw [hfirst, hsecond, hzero] at heq
    rw [Finset.sum_add_distrib, ← hforce] at heq
    refine ⟨hfi, hl, hd, hz, ?_⟩
    change (∫ y, η y • f y ∂μ) =
      -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (u y) ∂μ) -
        (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (u y) ∂μ) +
          ∫ y, η y • Z y (u y) ∂μ
    linear_combination heq

end Smoothability.TangentSpinLift
