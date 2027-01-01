/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2SupportedBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Actual localization is faithful on the original completed supported subspace -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology NNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance supportedFaithfulBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance supportedFaithfulVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance supportedFaithfulMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Restricted coordinates determine a completed spinor only on the closure of
native spinors with the stated compact support. The native coordinate law and
original supported norm estimate derive this injectivity; global injectivity of
the localization is neither assumed nor asserted. -/
theorem spinorL2_localization_injOn_supported_closure
    (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hKΩ : (extChartAt I a) '' K ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let ν := (Module.finBasis ℝ F).addHaar
    ∀ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ψ : s.SmoothSpinorL2, A (s.spinorL2Embedding ψ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm) →
      Set.InjOn A (closure {v | ∃ ψ : s.SmoothSpinorL2,
        (∀ x, x ∉ K → s.toSpinorSection ψ x = 0) ∧ s.spinorL2Embedding ψ = v}) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let ν := (Module.finBasis ℝ F).addHaar
  dsimp only
  intro A hA
  obtain ⟨C, hbound⟩ := s.exists_compact_chart_spinorL2_supported_bound a b K hK ha hb
  have hKs : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have hn (ψ : s.SmoothSpinorL2) (hψ : ∀ x, x ∉ K → s.toSpinorSection ψ x = 0) :
      ‖s.spinorL2Embedding ψ‖ ≤ (C : ℝ) * ‖A (s.spinorL2Embedding ψ)‖ := by
    let q := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
      (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm
    have hq : MemLp q 2 (ν.restrict Ω) := (Lp.memLp (A (s.spinorL2Embedding ψ))).ae_eq (hA ψ)
    have hi : MemLp ((Ω : Set F).indicator q) 2 ν :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hq
    have he : ‖hi.toLp ((Ω : Set F).indicator q)‖ = ‖A (s.spinorL2Embedding ψ)‖ := by
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
        eLpNorm_congr_ae (hA ψ).symm]
    have h := hbound ψ ((Ω : Set F).indicator q) hi hψ (by
      intro x hx
      rw [Set.indicator_of_mem (hKΩ ⟨x, hx, rfl⟩)]
      change (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.toSpinorSection ψ x) =
        (s.spinorConnectionChart b).continuousLinearMapAt ℝ
          ((extChartAt I a).symm (extChartAt I a x))
          (s.toSpinorSection ψ ((extChartAt I a).symm (extChartAt I a x)))
      rw [(extChartAt I a).left_inv (hKs hx)])
    rw [he] at h
    exact h
  let T : Set s.SpinorL2 := {v | ∃ ψ : s.SmoothSpinorL2,
    (∀ x, x ∉ K → s.toSpinorSection ψ x = 0) ∧ s.spinorL2Embedding ψ = v}
  have hnative (u : s.SpinorL2) (hu : u ∈ T) (v : s.SpinorL2) (hv : v ∈ T) :
      ‖u - v‖ ≤ (C : ℝ) * ‖A (u - v)‖ := by
    obtain ⟨ψ, hψ, rfl⟩ := hu
    obtain ⟨φ, hφ, rfl⟩ := hv
    have h := hn (ψ - φ) (by
      intro x hx
      change s.toSpinorSection ψ x - s.toSpinorSection φ x = 0
      rw [hψ x hx, hφ x hx, sub_self])
    simpa only [map_sub] using h
  have hfirst (v : s.SpinorL2) (hv : v ∈ T) :
      ∀ u ∈ closure T, ‖u - v‖ ≤ (C : ℝ) * ‖A (u - v)‖ := by
    exact closure_minimal (fun u hu => hnative u hu v hv)
      (isClosed_le (continuous_id.sub continuous_const).norm
        (continuous_const.mul (A.continuous.comp (continuous_id.sub continuous_const)).norm))
  have hboth (u : s.SpinorL2) (hu : u ∈ closure T) :
      ∀ v ∈ closure T, ‖u - v‖ ≤ (C : ℝ) * ‖A (u - v)‖ := by
    exact closure_minimal (fun v hv => hfirst v hv u hu)
      (isClosed_le (continuous_const.sub continuous_id).norm
        (continuous_const.mul (A.continuous.comp (continuous_const.sub continuous_id)).norm))
  intro u hu v hv he
  have h := hboth u hu v hv
  rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end Smoothability.TangentSpinLift
