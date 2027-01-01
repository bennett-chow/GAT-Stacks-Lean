/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1LocalCompactness
public import Smoothability.Topology.LinearChartDomains
public import Smoothability.Topology.TangentSpinorL2Reconstruction

/-! # Local compact observations reconstruct original metric L2 energy -/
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
local instance reconstructLocalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance reconstructLocalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance reconstructLocalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance reconstructLocalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance reconstructLocalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance reconstructLocalMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every original interior point has a genuine neighborhood whose intrinsic
L2 energy is controlled by an actual compact coordinate observation of OLD H1. -/
theorem exists_compact_spinorH1_neighborhood_reconstruction (a : M)
    (ha : I.IsInteriorPoint a) (L : F ≃L[ℝ] E) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let μ := (Module.finBasis ℝ F).addHaar.map L
    ∃ U : TopologicalSpace.Opens M, a ∈ U ∧ ∃ V : TopologicalSpace.Opens E,
      ∃ A : s.SpinorH1 →L[ℝ] Lp S 2 (μ.restrict V), IsCompactOperator A ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorH1,
        (A (s.spinorH1Embedding ψ) =ᵐ[μ.restrict V]
          ((fun x => (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
            (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm) ∧
        (∫⁻ x in U, ENNReal.ofReal ((s.spinorHermitianFiber x
          (s.toH1SpinorSection ψ x) (s.toH1SpinorSection ψ x)).re) ∂s.metricVolume) ≤
          ENNReal.ofReal (C * ‖A (s.spinorH1Embedding ψ)‖ ^ 2) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  let μ := (Module.finBasis ℝ F).addHaar.map L
  let χ := extChartAt I a
  obtain ⟨Ω, V, hcentre, _, hVc, hVO, hK, hKs, hKu, hInt, himage⟩ :=
    exists_nested_linear_chart_domains a ha (s.smoothFrameLiftCover.cover a)
      (s.smoothFrameLiftCover.mem_cover a) L
  let K := (χ.symm ∘ L.symm) '' closure (Ω : Set E)
  have hKt : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hKs
  have hΩ : (Ω : Set E) ⊆ L '' (χ '' K) := by
    rw [himage]
    exact subset_closure
  let U : TopologicalSpace.Opens M :=
    ⟨χ.source ∩ χ ⁻¹' (L ⁻¹' (V : Set E)),
      isOpen_extChartAt_preimage' a (V.isOpen.preimage L.continuous)⟩
  have hUK : (U : Set M) ⊆ K := by
    intro x hx
    rcases hΩ (hVO (subset_closure hx.2)) with ⟨_, ⟨z, hz, rfl⟩, he⟩
    have heq : z = x := χ.injOn (hKs hz) hx.1 (L.injective he)
    exact heq ▸ hz
  have hUV : L '' (χ '' (U : Set M)) = (V : Set E) := by
    apply subset_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx.2
    · intro y hy
      rcases hΩ (hVO (subset_closure hy)) with ⟨_, ⟨x, hx, rfl⟩, he⟩
      refine ⟨χ x, ⟨x, ⟨hKs hx, ?_⟩, rfl⟩, he⟩
      change L (χ x) ∈ V
      rw [he]
      exact hy
  obtain ⟨A, hAc, hA⟩ := s.exists_compact_spinorH1_coordinateLocalization
    a a K hK hKt hKu hInt L Ω V hΩ hVc hVO
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_spinorL2_reconstruction
    a a K hK hKt hKu L
  refine ⟨U, ⟨mem_extChartAt_source a, hcentre⟩, V, A, hAc, C, hC, fun ψ => ?_⟩
  refine ⟨hA ψ, ?_⟩
  let f := ((fun x => (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
    (s.toH1SpinorSection ψ x)) ∘ χ.symm) ∘ L.symm
  have hf : MemLp f 2 (μ.restrict V) := (Lp.memLp (A (s.spinorH1Embedding ψ))).ae_eq (hA ψ)
  have he : hf.toLp f = A (s.spinorH1Embedding ψ) :=
    Lp.ext (hf.coeFn_toLp.trans (hA ψ).symm)
  have hsq : (∫⁻ y in V, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖A (s.spinorH1Embedding ψ)‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖),
      ← hf.norm_toLp_sq_integral, he]
  have hb := hbound U U.isOpen.measurableSet hUK (s.toH1SpinorSection ψ)
  rw [hUV] at hb
  change (∫⁻ x in U, _ ∂s.metricVolume) ≤
    ENNReal.ofReal C * ∫⁻ y in V, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ at hb
  rw [hsq, ← ENNReal.ofReal_mul hC] at hb
  exact hb

end Smoothability.TangentSpinLift
