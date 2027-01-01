/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1GraphLimit
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Original supported H1 graph limits retain the same completed localization -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance graphLocalizationBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance graphLocalizationVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance graphLocalizationMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Actual supported P-graph convergence gives an old H1 element whose old L2
image belongs to the supported native closure and has the prescribed coordinates
under the SAME native-compatible localization. No completed injectivity is used. -/
theorem exists_spinorH1_supported_limit_with_localization
    (a b : M) (Ω : TopologicalSpace.Opens F)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ (Ω : Set F), (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (L : Set F) (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (φ : ℕ → F → S) (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (hs : ∀ n, tsupport (φ n) ⊆ L) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let ν := (Module.finBasis ℝ F).addHaar
    ∀ (_ : ∀ n, MemLp (φ n) 2 ν)
      (_ : ∀ n, MemLp (s.spinorDiracChartOperator a b (φ n)) 2 ν)
      (u f : F → S), MemLp u 2 ν → MemLp f 2 ν →
      Tendsto (fun n => eLpNorm (φ n - u) 2 ν) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (s.spinorDiracChartOperator a b (φ n) - f) 2 ν)
        atTop (𝓝 0) →
      ∀ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
        (∀ ψ : s.SmoothSpinorL2, A (s.spinorL2Embedding ψ) =ᵐ[ν.restrict Ω]
          (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
            (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm) →
        ∃ z : s.SpinorH1,
          s.spinorH1ToL2 z ∈ closure {v | ∃ ψ : s.SmoothSpinorL2,
            (∀ x, x ∉ (extChartAt I a).symm '' L → s.toSpinorSection ψ x = 0) ∧
              s.spinorL2Embedding ψ = v} ∧
          A (s.spinorH1ToL2 z) =ᵐ[ν.restrict Ω] u := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let ν := (Module.finBasis ℝ F).addHaar
  dsimp only
  intro hu hf u f hmu hmf hut hft A hA
  have hut' : Tendsto (fun n => (hu n).toLp (φ n)) atTop (𝓝 (hmu.toLp u)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp] using hut
  have hft' : Tendsto (fun n => (hf n).toLp (s.spinorDiracChartOperator a b (φ n)))
      atTop (𝓝 (hmf.toLp f)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp] using hft
  obtain ⟨ψ, z, hψ, hzt⟩ := s.exists_spinorH1_limit_of_supported_original_graph
    a b Ω hΩ hb L hL hLΩ φ hφ hs hu hf hut'.cauchySeq hft'.cauchySeq
  have hjt := s.spinorH1ToL2.continuous.continuousAt.tendsto.comp hzt
  have heJ : (fun n => s.spinorH1ToL2 (s.spinorH1Embedding (ψ n))) =
      (fun n => s.spinorL2Embedding (ψ n)) :=
    funext (fun n => s.spinorH1ToL2_embedding (ψ n))
  change Tendsto (fun n => s.spinorH1ToL2 (s.spinorH1Embedding (ψ n)))
    atTop (𝓝 (s.spinorH1ToL2 z)) at hjt
  rw [heJ] at hjt
  refine ⟨z, mem_closure_of_tendsto hjt (Eventually.of_forall fun n =>
    ⟨ψ n, fun x hx => ((hψ n).2.1 x hx).1, rfl⟩), ?_⟩
  have heA (n : ℕ) : A (s.spinorL2Embedding (ψ n)) =
      ((hu n).restrict Ω).toLp (φ n) := by
    apply Lp.ext
    filter_upwards [hA (ψ n), ((hu n).restrict Ω).coeFn_toLp,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy hpy hyΩ
    rw [hy, hpy]
    have hyt := interior_subset (hΩ hyΩ)
    have hc := (hψ n).1 ((extChartAt I a).symm y) ((extChartAt I a).map_target hyt)
    rw [(extChartAt I a).right_inv hyt] at hc
    exact hc
  have hart : Tendsto (fun n => A (s.spinorL2Embedding (ψ n))) atTop
      (𝓝 (A (s.spinorH1ToL2 z))) := A.continuous.continuousAt.tendsto.comp hjt
  have hrt : Tendsto (fun n => ((hu n).restrict Ω).toLp (φ n)) atTop
      (𝓝 ((hmu.restrict Ω).toLp u)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simp only [Lp.edist_toLp_toLp]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hut
      (fun _ => bot_le) (fun n => eLpNorm_restrict_le _ _ _ _)
  have he : A (s.spinorH1ToL2 z) = (hmu.restrict Ω).toLp u := by
    apply tendsto_nhds_unique hart
    simpa only [heA] using hrt
  rw [he]
  exact (hmu.restrict Ω).coeFn_toLp

end Smoothability.TangentSpinLift
