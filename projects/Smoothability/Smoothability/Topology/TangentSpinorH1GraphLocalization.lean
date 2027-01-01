/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1LinearCoordinates
public import Smoothability.Analysis.LpTwoNormIntegral
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Genuine weak graph localization of the original H1 completion -/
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
local instance graphLocalAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance graphLocalSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance graphLocalBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance graphLocalVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance graphLocalSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance graphLocalMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The existing H1 completion has a bounded localization into the actual
weak-derivative graph. Both native components retain their literal coordinates. -/
theorem exists_spinorH1_coordinateLocalization (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (L : F ≃L[ℝ] E) (Ω : TopologicalSpace.Opens E)
    (hΩ : (Ω : Set E) ⊆ L '' ((extChartAt I a) '' K)) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
    let μ := (Module.finBasis ℝ F).addHaar.map L
    let base := ContinuousLinearMap.id ℝ (Lp S 2 (μ.restrict Ω))
    ∃ A : s.SpinorH1 →L[ℝ] WeakDerivStep μ Ω 2 base,
      ∀ ψ : s.SmoothSpinorH1,
        let f := ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm
        (WeakDerivStep.prev base (A (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω] f) ∧
        (WeakDerivStep.weakFDeriv base (A (s.spinorH1Embedding ψ)) =ᵐ[μ.restrict Ω]
          fderiv ℝ f) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : FiniteDimensional ℝ E := L.toLinearEquiv.finiteDimensional
  let μ := (Module.finBasis ℝ F).addHaar.map L
  let base := ContinuousLinearMap.id ℝ (Lp S 2 (μ.restrict Ω))
  let f := fun (ψ : s.SmoothSpinorH1) =>
    ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
      (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm
  obtain ⟨C, hC, hbound⟩ :=
    s.exists_spinorH1_linearCoordinate_bound a b K hK ha hb hInt L Ω hΩ
  have hf (ψ : s.SmoothSpinorH1) : MemLp (f ψ) 2 (μ.restrict Ω) := (hbound ψ).1
  have hd (ψ : s.SmoothSpinorH1) : MemLp (fderiv ℝ (f ψ)) 2 (μ.restrict Ω) :=
    (hbound ψ).2.1
  have hdiff (ψ : s.SmoothSpinorH1) (y : E) (hy : y ∈ (Ω : Set E)) :
      DifferentiableAt ℝ (f ψ) y := by
    rcases hΩ hy with ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hxs : x ∈ (chartAt H a).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using ha hx
    have hi : extChartAt I a x ∈ interior (extChartAt I a).target :=
      (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H a) hxs).mp (hInt x hx)
    have hcover : (extChartAt I a).symm (extChartAt I a x) ∈
        s.smoothFrameLiftCover.cover b := by
      rw [(extChartAt I a).left_inv (by simpa only [extChartAt_source] using hxs)]
      exact hb hx
    have hc := s.contDiffAt_spinorConnectionChart_comp_symm a b (extChartAt I a x) hi
      hcover (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ).contMDiff
    have hl := L.symm.differentiableAt (x := L (extChartAt I a x))
    apply DifferentiableAt.comp _ _ hl
    simpa only [L.symm_apply_apply] using hc.differentiableAt (by simp)
  have hw (ψ : s.SmoothSpinorH1) :
      HasWeakFDerivOn μ Ω ((hf ψ).toLp (f ψ)) ((hd ψ).toLp (fderiv ℝ (f ψ))) := by
    have h := hasWeakFDerivOn_of_differentiableOn
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hf ψ).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hd ψ).locallyIntegrable (by norm_num)))
      (hdiff ψ)
    exact (h.congr_ae (hf ψ).coeFn_toLp.symm).congr_ae_deriv (hd ψ).coeFn_toLp.symm
  let g (ψ : s.SmoothSpinorH1) : WeakDerivStep μ Ω 2 base :=
    WeakDerivStep.mk base ((hf ψ).toLp (f ψ)) ((hd ψ).toLp (fderiv ℝ (f ψ))) (hw ψ)
  have hprev (ψ : s.SmoothSpinorH1) : WeakDerivStep.prev base (g ψ) = (hf ψ).toLp (f ψ) :=
    WeakDerivStep.prev_mk _ _ _ _
  have hderiv (ψ : s.SmoothSpinorH1) : WeakDerivStep.weakFDeriv base (g ψ) =
      (hd ψ).toLp (fderiv ℝ (f ψ)) := WeakDerivStep.weakFDeriv_mk _ _ _ _
  let A₀ : s.SmoothSpinorH1 →ₗ[ℝ] WeakDerivStep μ Ω 2 base := {
    toFun := g
    map_add' := by
      intro ψ φ
      apply WeakDerivStep.ext
      rw [← WeakDerivStep.prevL_apply base (g ψ + g φ), map_add]
      simp only [WeakDerivStep.prevL_apply, hprev]
      have he : f (ψ + φ) = f ψ + f φ := by
        funext y
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ _
          (s.toH1SpinorSection ψ _ + s.toH1SpinorSection φ _) = _
        exact map_add _ _ _
      simpa only [he] using (hf ψ).toLp_add (hf φ)
    map_smul' := by
      intro r ψ
      apply WeakDerivStep.ext
      rw [RingHom.id_apply, ← WeakDerivStep.prevL_apply base (r • g ψ), map_smul]
      simp only [WeakDerivStep.prevL_apply, hprev]
      have he : f (r • ψ) = r • f ψ := by
        funext y
        change (s.spinorConnectionChart b).continuousLinearMapAt ℝ _
          (r • s.toH1SpinorSection ψ _) = _
        exact map_smul _ _ _
      simpa only [he] using (hf ψ).toLp_const_smul r }
  have hnorm (ψ : s.SmoothSpinorH1) : ‖A₀ ψ‖ ≤ Real.sqrt C * ‖ψ‖ := by
    have hsq : ‖A₀ ψ‖ ^ 2 ≤ C * ‖ψ‖ ^ 2 := by
      rw [WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base]
      change ‖WeakDerivStep.prev base (g ψ)‖ ^ 2 +
        ‖WeakDerivStep.weakFDeriv base (g ψ)‖ ^ 2 ≤ _
      rw [hprev, hderiv, (hf ψ).norm_toLp_sq_integral, (hd ψ).norm_toLp_sq_integral,
        ← integral_add ((hf ψ).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          ((hd ψ).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
      exact (hbound ψ).2.2
    nlinarith [Real.sq_sqrt hC, norm_nonneg (A₀ ψ), Real.sqrt_nonneg C,
      norm_nonneg ψ, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg ψ)]
  let A₁ := A₀.mkContinuous (Real.sqrt C) hnorm
  refine ⟨A₁.fromCompletion, fun ψ => ?_⟩
  change (WeakDerivStep.prev base (A₁.fromCompletion (↑ψ)) =ᵐ[μ.restrict Ω] f ψ) ∧
    (WeakDerivStep.weakFDeriv base (A₁.fromCompletion (↑ψ)) =ᵐ[μ.restrict Ω] fderiv ℝ (f ψ))
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change (WeakDerivStep.prev base (g ψ) =ᵐ[μ.restrict Ω] f ψ) ∧
    (WeakDerivStep.weakFDeriv base (g ψ) =ᵐ[μ.restrict Ω] fderiv ℝ (f ψ))
  rw [hprev, hderiv]
  exact ⟨(hf ψ).coeFn_toLp, (hd ψ).coeFn_toLp⟩

end Smoothability.TangentSpinLift
