/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1LocalizationEstimate
public import Smoothability.Analysis.CoordinateEnergyLinearEquiv

/-! # Original H1 energy in fixed auxiliary linear coordinates -/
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
  [T2Space M] (s : TangentSpinLift I M)
local instance transportBoundAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance transportBoundSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance transportBoundBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance transportBoundVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance transportBoundSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance transportBoundMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One constant controls actual coordinate value and derivative energies after
an explicit fixed linear change of model, on every subset of the compact chart image. -/
theorem exists_spinorH1_linearCoordinate_bound (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (L : F ≃L[ℝ] E) (U : Set E) (hU : U ⊆ L '' ((extChartAt I a) '' K)) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorH1,
      let f := ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
        (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm
      let μ := ((Module.finBasis ℝ F).addHaar.map L).restrict U
      MemLp f 2 μ ∧ MemLp (fderiv ℝ f) 2 μ ∧
        (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 ∂μ) ≤ C * ‖ψ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_spinorH1_coordinate_bound a b K hK ha hb hInt
  let B := max 1 (‖L.symm.toContinuousLinearMap‖ ^ 2)
  have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_right _ _)
  refine ⟨B * C, mul_nonneg hB hC, fun ψ => ?_⟩
  obtain ⟨hf, hd, he⟩ := hbound ψ
  obtain ⟨hLf, hLd, hLe⟩ := L.memLp_two_fderiv_comp_symm_energy hf hd
  have hm := Measure.restrict_mono_set ((Module.finBasis ℝ F).addHaar.map L) hU
  refine ⟨hLf.mono_measure hm, hLd.mono_measure hm, ?_⟩
  have hi := (hLf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
    (hLd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  calc
    _ ≤ _ := integral_mono_measure hm
      (Filter.Eventually.of_forall (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) hi
    _ ≤ _ := hLe
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hB

end Smoothability.TangentSpinLift
