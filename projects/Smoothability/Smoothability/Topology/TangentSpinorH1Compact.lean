/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1NeighborhoodReconstruction
public import Smoothability.Analysis.FiniteCompactDomination

/-! # Compactness of the original completed H1 inclusion -/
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
local instance globalCompactAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance globalCompactSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance globalCompactBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance globalCompactVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance globalCompactSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance globalCompactMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
/-- The SAME original inclusion of intrinsic completed H1 into original L2
is compact on a compact boundaryless manifold. -/
theorem isCompactOperator_spinorH1ToL2 [BoundarylessManifold I M] :
    IsCompactOperator s.spinorH1ToL2 := by
  classical
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let E := EuclideanSpace ℝ (Fin 4)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [E, s.modelRank])
  choose U hUa V A hAc C hC hbound using fun a =>
    s.exists_compact_spinorH1_neighborhood_reconstruction a
      BoundarylessManifold.isInteriorPoint L
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun a => (U a : Set M))
    (fun a => (U a).isOpen.mem_nhds (hUa a))
  have hcover : (⋃ i : t, (U i : Set M)) = univ := by
    simpa only [iUnion_subtype, Finset.mem_coe, top_eq_univ] using ht
  have hn (ψ : s.SmoothSpinorH1) :
      ‖s.spinorH1ToL2 (s.spinorH1Embedding ψ)‖ ^ 2 ≤
        ∑ i : t, C i * ‖A i (s.spinorH1Embedding ψ)‖ ^ 2 := by
    let Hψ := fun x => (s.spinorHermitianFiber x
      (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re
    have hi : Integrable Hψ s.metricVolume :=
      (s.integrable_spinorHermitianFiber _ _
        (s.toH1SpinorSection ψ).contMDiff (s.toH1SpinorSection ψ).contMDiff).re
    have hpos (x : M) : 0 ≤ Hψ x := by
      by_cases hx : s.toH1SpinorSection ψ x = 0
      · simp [Hψ, hx]
      · exact (s.spinorHermitianFiber_pos x _ hx).le
    have he : ENNReal.ofReal (‖s.spinorH1ToL2 (s.spinorH1Embedding ψ)‖ ^ 2) =
        ∫⁻ x, ENNReal.ofReal (Hψ x) ∂s.metricVolume := by
      rw [s.spinorH1ToL2_embedding, s.norm_spinorL2Embedding_sq]
      exact ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hpos)
    have hsum : 0 ≤ ∑ i : t, C i * ‖A i (s.spinorH1Embedding ψ)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (sq_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff hsum).mp
    rw [he]
    calc
      _ ≤ ∑ i : t, ∫⁻ x in U i, ENNReal.ofReal (Hψ x) ∂s.metricVolume := by
        have h := lintegral_iUnion_le (μ := s.metricVolume)
          (fun i : t => (U i : Set M)) (fun x => ENNReal.ofReal (Hψ x))
        simpa only [hcover, Measure.restrict_univ, tsum_fintype] using h
      _ ≤ ∑ i : t, ENNReal.ofReal (C i * ‖A i (s.spinorH1Embedding ψ)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => (hbound i ψ).2
      _ = _ := (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun i : t => C i * ‖A i (s.spinorH1Embedding ψ)‖ ^ 2)
        (fun i _ => mul_nonneg (hC i) (sq_nonneg _))).symm
  have hall (u : s.SpinorH1) : ‖s.spinorH1ToL2 u‖ ^ 2 ≤
      ∑ i : t, C i * ‖A i u‖ ^ 2 := by
    exact s.denseRange_spinorH1Embedding.induction_on u
      (isClosed_le (by fun_prop) (by fun_prop)) hn
  exact ContinuousLinearMap.isCompactOperator_of_finite_norm_sq_domination
    (s.spinorH1ToL2.restrictScalars ℝ) (fun i : t => A i) (fun i : t => C i)
    (fun i => hC i) (fun i => hAc i) hall

end Smoothability.TangentSpinLift
