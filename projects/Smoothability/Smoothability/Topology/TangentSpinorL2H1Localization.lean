/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Localization
public import Smoothability.Topology.TangentSpinorH1GraphLocalization

/-! # Compatibility of original L2 and H1 coordinate values -/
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
local instance l2H1CompatibleAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance l2H1CompatibleSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance l2H1CompatibleBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance l2H1CompatibleVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance l2H1CompatibleSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance l2H1CompatibleMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The original completed L2 coordinate map agrees with the actual weak-graph
value map after the SAME original H1 inclusion. Both native coordinate formulas
are derived, including the genuine weak derivative on native H1 sections. -/
theorem exists_compatible_spinorL2_H1_coordinateLocalizations
    (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (Ω : TopologicalSpace.Opens F) (hΩ : (Ω : Set F) ⊆ (extChartAt I a) '' K) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let μ := (Module.finBasis ℝ F).addHaar
    let base := ContinuousLinearMap.id ℝ (Lp S 2 (μ.restrict Ω))
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 (μ.restrict Ω),
      ∃ B : s.SpinorH1 →L[ℝ] WeakDerivStep μ Ω 2 base,
      A.comp (s.spinorH1ToL2.restrictScalars ℝ) = (WeakDerivStep.prevL base).comp B ∧
      (∀ ψ : s.SmoothSpinorL2, A (s.spinorL2Embedding ψ) =ᵐ[μ.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm) ∧
      ∀ ψ : s.SmoothSpinorH1,
        let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm
        (WeakDerivStep.prev base (B (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω] f) ∧
        (WeakDerivStep.weakFDeriv base (B (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω]
          fderiv ℝ f) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let μ := (Module.finBasis ℝ F).addHaar
  let base := ContinuousLinearMap.id ℝ (Lp S 2 (μ.restrict Ω))
  obtain ⟨A, hA⟩ := s.exists_spinorL2_coordinateLocalization a b K hK ha hb Ω hΩ
  have hg : ∃ B : s.SpinorH1 →L[ℝ] WeakDerivStep μ Ω 2 base,
      ∀ ψ : s.SmoothSpinorH1,
        let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm
        (WeakDerivStep.prev base (B (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω] f) ∧
        (WeakDerivStep.weakFDeriv base (B (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω]
          fderiv ℝ f) := by
    let P (ν : Measure F) : Prop :=
      ∀ hν : IsFiniteMeasureOnCompacts ν,
      let _ : IsFiniteMeasureOnCompacts ν := hν
      let bν := ContinuousLinearMap.id ℝ (Lp S 2 (ν.restrict Ω))
      ∃ B : s.SpinorH1 →L[ℝ] WeakDerivStep ν Ω 2 bν,
        ∀ ψ : s.SmoothSpinorH1,
          let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
            (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm
          (WeakDerivStep.prev bν (B (s.spinorH1Embedding ψ)) =ᵐ[ν.restrict Ω] f) ∧
          (WeakDerivStep.weakFDeriv bν (B (s.spinorH1Embedding ψ)) =ᵐ[ν.restrict Ω]
            fderiv ℝ f)
    have hp : P (μ.map (ContinuousLinearEquiv.refl ℝ F)) := by
      intro hν
      let _ : IsFiniteMeasureOnCompacts (μ.map (ContinuousLinearEquiv.refl ℝ F)) := hν
      obtain ⟨B, hB⟩ := s.exists_spinorH1_coordinateLocalization a b K hK ha hb hInt
        (ContinuousLinearEquiv.refl ℝ F) Ω (by simpa only
          [ContinuousLinearEquiv.coe_refl', Set.image_id] using hΩ)
      refine ⟨B, fun ψ => ?_⟩
      have he : ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘
          (ContinuousLinearEquiv.refl ℝ F).symm =
          (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm := by
        simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl',
          Function.comp_id]
      exact ⟨(hB ψ).1.trans (Filter.Eventually.of_forall (congrFun he)),
        (hB ψ).2.trans (Filter.Eventually.of_forall (congrFun (congrArg (fderiv ℝ) he)))⟩
    have hm : μ.map (ContinuousLinearEquiv.refl ℝ F) = μ := by
      rw [ContinuousLinearEquiv.coe_refl', Measure.map_id]
    exact ((congrArg P hm).mp hp) inferInstance
  obtain ⟨B, hB⟩ := hg
  refine ⟨A, B, ?_, hA, hB⟩
  have he := s.denseRange_spinorH1Embedding.equalizer
    (A.comp (s.spinorH1ToL2.restrictScalars ℝ)).continuous
    ((WeakDerivStep.prevL base).comp B).continuous ?_
  · exact ContinuousLinearMap.ext (congrFun he)
  · funext ψ
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', WeakDerivStep.prevL_apply]
    rw [s.spinorH1ToL2_embedding]
    exact Lp.ext ((hA (s.smoothSpinorH1ToL2 ψ)).trans (hB ψ).1.symm)

end Smoothability.TangentSpinLift
