/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2LocalizationBound
public import Smoothability.Analysis.LpTwoNormIntegral

/-! # Genuine coordinate values of the original L2 completion -/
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
local instance l2CompleteLocalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance l2CompleteLocalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance l2CompleteLocalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance l2CompleteLocalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance l2CompleteLocalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance l2CompleteLocalMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Genuine coordinate values extend boundedly from the native L2 sections to
the SAME original completed L2, on every subset of a compact chart overlap.
No derivative, weak regularity, or interiority is assumed. -/
theorem exists_spinorL2_coordinateLocalization (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (U : Set F)
    (hU : U ⊆ (extChartAt I a) '' K) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let μ := (Module.finBasis ℝ F).addHaar.restrict U
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 μ, ∀ ψ : s.SmoothSpinorL2,
      A (s.spinorL2Embedding ψ) =ᵐ[μ]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let μ := (Module.finBasis ℝ F).addHaar.restrict U
  let ν := (Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)
  let f := fun (ψ : s.SmoothSpinorL2) =>
    (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
      (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_spinorL2_coordinate_bound a b K hK ha hb
  have hμ : μ ≤ ν := Measure.restrict_mono hU le_rfl
  have hf (ψ : s.SmoothSpinorL2) : MemLp (f ψ) 2 μ := (hbound ψ).1.mono_measure hμ
  let A₀ : s.SmoothSpinorL2 →ₗ[ℝ] Lp S 2 μ := {
    toFun := fun ψ => (hf ψ).toLp (f ψ)
    map_add' := by
      intro ψ φ
      have he : f (ψ + φ) = f ψ + f φ := by
        funext y
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ _
          (s.toSpinorSection ψ _ + s.toSpinorSection φ _) = _
        exact map_add _ _ _
      simpa only [he] using (hf ψ).toLp_add (hf φ)
    map_smul' := by
      intro r ψ
      have he : f (r • ψ) = r • f ψ := by
        funext y
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ _
          (r • s.toSpinorSection ψ _) = _
        exact map_smul _ _ _
      simpa only [RingHom.id_apply, he] using (hf ψ).toLp_const_smul r }
  have hnorm (ψ : s.SmoothSpinorL2) : ‖A₀ ψ‖ ≤ Real.sqrt C * ‖ψ‖ := by
    have hsq : ‖A₀ ψ‖ ^ 2 ≤ C * ‖ψ‖ ^ 2 := by
      change ‖(hf ψ).toLp (f ψ)‖ ^ 2 ≤ _
      rw [(hf ψ).norm_toLp_sq_integral]
      exact (integral_mono_measure hμ
        (Filter.Eventually.of_forall fun y => sq_nonneg ‖f ψ y‖)
        ((hbound ψ).1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).trans (hbound ψ).2
    nlinarith [Real.sq_sqrt hC, norm_nonneg (A₀ ψ), Real.sqrt_nonneg C,
      norm_nonneg ψ, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg ψ)]
  let A₁ := A₀.mkContinuous (Real.sqrt C) hnorm
  refine ⟨A₁.fromCompletion, fun ψ => ?_⟩
  change A₁.fromCompletion (↑ψ) =ᵐ[μ] f ψ
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact (hf ψ).coeFn_toLp

end Smoothability.TangentSpinLift
