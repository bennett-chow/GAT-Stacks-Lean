/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCoordinateIntegral
public import Smoothability.Topology.TangentSpinorCoordinateRegularity
public import Smoothability.Topology.TangentSpinorH1Completion

/-! # Bounded local coordinate energies of the existing intrinsic H1 space -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
local instance localizationBoundAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance localizationBoundSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance localizationBoundBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance localizationBoundVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance localizationBoundSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance localizationBoundMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The nonnegative original total energy is exactly the squared EXISTING H1 norm. -/
theorem lintegral_spinorH1_energy (ψ : s.SmoothSpinorH1) :
    (∫⁻ x, ENNReal.ofReal
      ((s.spinorHermitianFiber x (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re +
        (s.spinorGradientHermitian (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ) x).re)
      ∂s.metricVolume) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hψ := (s.toH1SpinorSection ψ).contMDiff
  have hiH := s.integrable_spinorHermitianFiber _ _ hψ hψ
  have hiG := s.integrable_spinorGradientHermitian _ _ hψ hψ
  have hn (x : M) : 0 ≤
      (s.spinorHermitianFiber x (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re +
        (s.spinorGradientHermitian (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ) x).re := by
    have hH : 0 ≤ (s.spinorHermitianFiber x
        (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re := by
      by_cases hz : s.toH1SpinorSection ψ x = 0
      · simp [hz]
      · exact (s.spinorHermitianFiber_pos x _ hz).le
    exact add_nonneg hH (s.spinorGradientHermitian_nonneg _ x)
  have he : ENNReal.ofReal (∫ x,
      (s.spinorHermitianFiber x (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re +
        (s.spinorGradientHermitian (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ) x).re
        ∂s.metricVolume) = _ :=
    ofReal_integral_eq_lintegral_ofReal (hiH.re.add hiG.re)
      (Filter.Eventually.of_forall hn)
  rw [← he]
  congr 1
  have hj := s.norm_spinorL2Embedding_sq (s.smoothSpinorH1ToL2 ψ)
  rw [s.spinorL2Embedding.norm_map] at hj
  change ‖s.smoothSpinorH1ToL2 ψ‖ ^ 2 = ∫ x,
    (s.spinorHermitianFiber x (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re
      ∂s.metricVolume at hj
  calc
    _ = (∫ x, (s.spinorHermitianFiber x
          (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re ∂s.metricVolume) +
        ∫ x, (s.spinorGradientHermitian
          (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ) x).re ∂s.metricVolume :=
      integral_add hiH.re hiG.re
    _ = ‖ψ‖ ^ 2 := by
      rw [← hj]
      exact (s.norm_smoothSpinorH1_sq ψ).symm

variable [T2Space M]

/-- One constant controls both genuine coordinate L2 components for every
original native H1 section. It is a bound from the existing norm, not a new definition. -/
theorem exists_compact_chart_spinorH1_coordinate_bound (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorH1,
      let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
        (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm
      let μ := (Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)
      MemLp f 2 μ ∧ MemLp (fderiv ℝ f) 2 μ ∧
        (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 ∂μ) ≤ C * ‖ψ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_coordinate_lintegral_bound a b K hK ha hb hInt
  refine ⟨C, hC, fun ψ => ?_⟩
  let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
    (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm
  let μ := (Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)
  have hψ := (s.toH1SpinorSection ψ).contMDiff
  obtain ⟨hf, hd⟩ := s.memLp_two_spinorConnectionChart_comp_symm a b K hK ha hb hInt
    (s.toH1SpinorSection ψ) hψ
  refine ⟨hf, hd, ?_⟩
  have hv := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hi := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have h := hbound (s.toH1SpinorSection ψ) (fun x _ => (hψ x).mdifferentiableAt (by simp))
  dsimp only at h
  rw [s.lintegral_spinorH1_energy ψ] at h
  have he : ENNReal.ofReal (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 ∂μ) =
      ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hv.add hi)
      (Filter.Eventually.of_forall (fun _ => by positivity))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg ‖ψ‖))).mp
  rw [he, ENNReal.ofReal_mul hC]
  exact h

end Smoothability.TangentSpinLift
