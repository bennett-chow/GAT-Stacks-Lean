/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCoordinateEnergy
public import Smoothability.Topology.RiemannianChartDensityBound
public import Smoothability.Topology.TangentSpinorIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Actual coordinate energy integrals controlled by the original metric volume -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  (s : TangentSpinLift I M)
local instance coordinateIntegralBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance coordinateIntegralVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance coordinateIntegralMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The genuine coordinate value and ordinary derivative energies, integrated
against the SAME basis-normalized Haar measure, are uniformly bounded by the
original intrinsic energy. No weak derivative, integrability or new norm is assumed. -/
theorem exists_compact_chart_coordinate_lintegral_bound (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : ∀ y, s.spinorCore.Fiber y,
      (∀ x ∈ K, MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => TotalSpace.mk' S y (ψ y)) x) →
      let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
      (∫⁻ y in (extChartAt I a) '' K,
        ENNReal.ofReal (‖q ((extChartAt I a).symm y)‖ ^ 2 +
          ‖fderiv ℝ (q ∘ (extChartAt I a).symm) y‖ ^ 2)
          ∂(Module.finBasis ℝ F).addHaar) ≤
        ENNReal.ofReal C * ∫⁻ x,
          ENNReal.ofReal ((s.spinorHermitianFiber x (ψ x) (ψ x)).re +
            (s.spinorGradientHermitian ψ ψ x).re) ∂s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨m, _, hm, _, hδ⟩ := exists_compact_chartVolumeDensity_bounds a hK ha
  obtain ⟨B, hB, hbound⟩ := s.exists_compact_chart_coordinate_energy_bound a b K hK ha hb hInt
  let C := (1 + B) / m
  have hC : 0 ≤ C := div_nonneg (by linarith) hm.le
  have hCm : C * m = 1 + B := div_mul_cancel₀ _ hm.ne'
  refine ⟨C, hC, fun ψ hψ => ?_⟩
  let χ := extChartAt I a
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let E := fun x => (s.spinorHermitianFiber x (ψ x) (ψ x)).re +
    (s.spinorGradientHermitian ψ ψ x).re
  have hE (x : M) : 0 ≤ E x := by
    have hH : 0 ≤ (s.spinorHermitianFiber x (ψ x) (ψ x)).re := by
      by_cases hz : ψ x = 0
      · simp [hz]
      · exact (s.spinorHermitianFiber_pos x (ψ x) hz).le
    exact add_nonneg hH (s.spinorGradientHermitian_nonneg ψ x)
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hsχ : K ⊆ χ.source := by
    change K ⊆ (extChartAt I a).source
    simpa only [extChartAt_source] using hs
  have himage : MeasurableSet (χ '' K) := hK.isClosed.measurableSet.image_extChartAt a hsχ
  have hpoint (x : M) (hx : x ∈ K) :
      ‖q x‖ ^ 2 + ‖fderiv ℝ (q ∘ χ.symm) (χ x)‖ ^ 2 ≤
        C * (chartVolumeDensity (I := I) a x * E x) := by
    have hH : spinorHermitian (q x) (q x) = s.spinorHermitianFiber x (ψ x) (ψ x) := by
      dsimp only [q]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (s.spinorConnectionChart b) (hb hx)]
      exact s.spinorHermitianFiber_connectionChart b x (hb hx) _ _
    have hq := norm_sq_le_spinorHermitian_self (q x)
    rw [hH] at hq
    have hd := hbound ψ x hx (hψ x hx)
    have hscale : 1 + B ≤ C * chartVolumeDensity (I := I) a x := by
      rw [← hCm]
      exact mul_le_mul_of_nonneg_left (hδ x hx).1 hC
    calc
      _ ≤ (1 + B) * E x := by
        have hn := s.spinorGradientHermitian_nonneg ψ x
        dsimp only [E] at *
        nlinarith
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hscale (hE x)
  have hchart := setLIntegral_riemannianVolume_of_subset (I := I) hs
    hK.isClosed.measurableSet (fun x => ENNReal.ofReal (E x))
  change (∫⁻ x in K, ENNReal.ofReal (E x) ∂s.metricVolume) =
    ∫⁻ y in χ '' K, ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) *
      ENNReal.ofReal (E (χ.symm y)) ∂(Module.finBasis ℝ F).addHaar at hchart
  calc
    _ ≤ ∫⁻ y in χ '' K, ENNReal.ofReal C *
        (ENNReal.ofReal (chartVolumeDensity (I := I) a (χ.symm y)) *
          ENNReal.ofReal (E (χ.symm y))) ∂(Module.finBasis ℝ F).addHaar := by
      apply setLIntegral_mono' himage
      rintro _ ⟨x, hx, rfl⟩
      rw [χ.left_inv (hsχ hx)]
      calc
        _ ≤ ENNReal.ofReal (C * (chartVolumeDensity (I := I) a x * E x)) :=
          ENNReal.ofReal_le_ofReal (hpoint x hx)
        _ = _ := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (chartVolumeDensity_nonneg a x)]
    _ = ENNReal.ofReal C * ∫⁻ x in K, ENNReal.ofReal (E x) ∂s.metricVolume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hchart]
    _ ≤ _ := mul_le_mul le_rfl
      (setLIntegral_le_lintegral K (fun x => ENNReal.ofReal (E x))) zero_le zero_le

end Smoothability.TangentSpinLift
