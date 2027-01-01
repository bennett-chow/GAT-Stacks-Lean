/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1GraphLocalization
public import TauCeti.Analysis.Sobolev.GraphStep.LocalCompactness

/-! # Compact local coordinate values of the original H1 completion -/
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
local instance compactLocalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance compactLocalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance compactLocalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance compactLocalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance compactLocalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance compactLocalMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Restriction to a genuinely compactly contained coordinate open is a compact
map from the EXISTING H1 completion, agreeing with actual native coordinates. -/
theorem exists_compact_spinorH1_coordinateLocalization (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (L : F ≃L[ℝ] E) (Ω V : TopologicalSpace.Opens E)
    (hΩ : (Ω : Set E) ⊆ L '' ((extChartAt I a) '' K))
    (hVc : IsCompact (closure (V : Set E))) (hVO : closure (V : Set E) ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let μ := (Module.finBasis ℝ F).addHaar.map L
    ∃ A : s.SpinorH1 →L[ℝ] Lp S 2 (μ.restrict V), IsCompactOperator A ∧
      ∀ ψ : s.SmoothSpinorH1,
        A (s.spinorH1Embedding ψ) =ᵐ[μ.restrict V]
          ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
            (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  let μ := (Module.finBasis ℝ F).addHaar.map L
  let base := ContinuousLinearMap.id ℝ (Lp S 2 (μ.restrict Ω))
  obtain ⟨A, hA⟩ := s.exists_spinorH1_coordinateLocalization a b K hK ha hb hInt L Ω hΩ
  have hV : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  let B := (WeakDerivStep.restrictBaseL base hV).comp A
  have hc : IsCompactOperator B :=
    (WeakDerivStep.isCompactOperator_restrictBaseL base (by simp) hVc hVO).comp_clm A
  refine ⟨B, hc, fun ψ => ?_⟩
  have h := WeakDerivStep.restrictBaseL_apply_ae base hV (A (s.spinorH1Embedding ψ))
  have hr := (hA ψ).1.filter_mono
    (ae_mono (Measure.restrict_mono_set μ (SetLike.coe_subset_coe.mpr hV)))
  exact h.trans hr

end Smoothability.TangentSpinLift
