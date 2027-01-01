import Smoothability.Analysis.LpTwoNormIntegral
import TauCeti.Analysis.Sobolev.GraphStep.LocalCompactness
import Mathlib.Topology.Algebra.LinearMapCompletion

import Smoothability.Analysis.CoordinateEnergyLinearEquiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.Measure

/-! Compact local restriction for a linear family with a bounded scalar first-order energy. -/
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A uniform integral bound for the values and genuine first derivatives gives a compact
restriction from the completion of the original space to every compactly contained open set.
On the original inputs the restriction agrees almost everywhere with the specified function. -/
private theorem exists_compact_restrict_hilbert (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω V : Opens E) (hVc : IsCompact (closure (V : Set E))) (hVO : closure (V : Set E) ⊆ Ω)
    (f : X →ₗ[ℝ] (E → ℝ))
    (hdiff : ∀ x : X, ∀ y ∈ (Ω : Set E), DifferentiableAt ℝ (f x) y)
    (hf : ∀ x : X, MemLp (f x) 2 (μ.restrict Ω))
    (hd : ∀ x : X, MemLp (fderiv ℝ (f x)) 2 (μ.restrict Ω))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : X,
      (∫ y in (Ω : Set E), ‖f x y‖ ^ 2 + ‖fderiv ℝ (f x) y‖ ^ 2 ∂μ)
        ≤ C * ‖x‖ ^ 2) :
    ∃ A : UniformSpace.Completion X →L[ℝ] Lp ℝ 2 (μ.restrict V), IsCompactOperator A ∧
      ∀ x : X, A (x : UniformSpace.Completion X) =ᵐ[μ.restrict V] f x := by
  let base := ContinuousLinearMap.id ℝ (Lp ℝ 2 (μ.restrict Ω))
  have hw (x : X) :
      HasWeakFDerivOn μ Ω ((hf x).toLp (f x)) ((hd x).toLp (fderiv ℝ (f x))) := by
    have h := hasWeakFDerivOn_of_differentiableOn
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hf x).locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((hd x).locallyIntegrable (by norm_num)))
      (hdiff x)
    exact (h.congr_ae (hf x).coeFn_toLp.symm).congr_ae_deriv (hd x).coeFn_toLp.symm
  let G (x : X) : WeakDerivStep μ Ω 2 base :=
    WeakDerivStep.mk base ((hf x).toLp (f x)) ((hd x).toLp (fderiv ℝ (f x))) (hw x)
  have hprev (x : X) : WeakDerivStep.prev base (G x) = (hf x).toLp (f x) :=
    WeakDerivStep.prev_mk _ _ _ _
  have hderiv (x : X) : WeakDerivStep.weakFDeriv base (G x) = (hd x).toLp (fderiv ℝ (f x)) :=
    WeakDerivStep.weakFDeriv_mk _ _ _ _
  let T : X →ₗ[ℝ] WeakDerivStep μ Ω 2 base :=
    { toFun := G
      map_add' := by
        intro x y
        apply WeakDerivStep.ext
        rw [← WeakDerivStep.prevL_apply base (G x + G y), map_add]
        simp only [WeakDerivStep.prevL_apply, hprev]
        simpa only [f.map_add] using (hf x).toLp_add (hf y)
      map_smul' := by
        intro r x
        apply WeakDerivStep.ext
        rw [RingHom.id_apply, ← WeakDerivStep.prevL_apply base (r • G x), map_smul]
        simp only [WeakDerivStep.prevL_apply, hprev]
        simpa only [f.map_smul] using (hf x).toLp_const_smul r }
  have hnorm (x : X) : ‖T x‖ ≤ Real.sqrt C * ‖x‖ := by
    have hsq : ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
      rw [WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq base]
      change ‖WeakDerivStep.prev base (G x)‖ ^ 2 +
        ‖WeakDerivStep.weakFDeriv base (G x)‖ ^ 2 ≤ _
      rw [hprev, hderiv, (hf x).norm_toLp_sq_integral, (hd x).norm_toLp_sq_integral,
        ← integral_add ((hf x).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          ((hd x).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
      exact hbound x
    nlinarith [Real.sq_sqrt hC, norm_nonneg (T x), Real.sqrt_nonneg C,
      norm_nonneg x, mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)]
  let L := (T.mkContinuous (Real.sqrt C) hnorm).fromCompletion
  have hV : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  refine ⟨(WeakDerivStep.restrictBaseL base hV).comp L,
    (WeakDerivStep.isCompactOperator_restrictBaseL base (by simp) hVc hVO).comp_clm L, ?_⟩
  intro x
  have hL : L (x : UniformSpace.Completion X) = G x :=
    ContinuousLinearMap.fromCompletion_apply_coe _ x
  have hr := WeakDerivStep.restrictBaseL_apply_ae base hV (G x)
  change (WeakDerivStep.restrictBaseL base hV) (L (x : UniformSpace.Completion X))
    =ᵐ[μ.restrict V] f x
  rw [hL]
  apply hr.trans
  change (⇑(WeakDerivStep.prev base (G x) : Lp ℝ 2 (μ.restrict Ω))) =ᵐ[μ.restrict V] f x
  rw [hprev]
  exact (hf x).coeFn_toLp.filter_mono
    (ae_mono (Measure.restrict_mono_set μ (SetLike.coe_subset_coe.mpr hV)))

end TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A uniform first-order scalar energy bound in the original normed model gives a compact
restriction on its original Haar space, agreeing almost everywhere on all original inputs. -/
theorem exists_compact_restrict_of_fderiv_energy_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω V : Opens E) (hVc : IsCompact (closure (V : Set E))) (hVO : closure (V : Set E) ⊆ Ω)
    (f : X →ₗ[ℝ] (E → ℝ))
    (hdiff : ∀ x : X, ∀ y ∈ (Ω : Set E), DifferentiableAt ℝ (f x) y)
    (hf : ∀ x : X, MemLp (f x) 2 (μ.restrict Ω))
    (hd : ∀ x : X, MemLp (fderiv ℝ (f x)) 2 (μ.restrict Ω))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : X,
      (∫ y in (Ω : Set E), ‖f x y‖ ^ 2 + ‖fderiv ℝ (f x) y‖ ^ 2 ∂μ)
        ≤ C * ‖x‖ ^ 2) :
    ∃ A : UniformSpace.Completion X →L[ℝ] Lp ℝ 2 (μ.restrict V), IsCompactOperator A ∧
      ∀ x : X, A (x : UniformSpace.Completion X) =ᵐ[μ.restrict V] f x := by
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by simp [P])
  let Ω' : Opens P := ⟨L '' (Ω : Set E), L.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  let V' : Opens P := ⟨L '' (V : Set E), L.toHomeomorph.isOpenMap _ V.isOpen⟩
  have he : L '' closure (V : Set E) = closure (V' : Set P) :=
    L.toHomeomorph.image_closure _
  have hVc' : IsCompact (closure (V' : Set P)) := he ▸ hVc.image L.continuous
  have hVO' : closure (V' : Set P) ⊆ Ω' := he ▸ image_mono (f := L) hVO
  let f' : X →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun x => f x ∘ L.symm
      map_add' := fun x z => funext fun y => congrFun (f.map_add x z) (L.symm y)
      map_smul' := fun c x => funext fun y => congrFun (f.map_smul c x) (L.symm y) }
  have hdiff' (x : X) (y : P) (hy : y ∈ Ω') : DifferentiableAt ℝ (f' x) y := by
    have hy' : L.symm y ∈ (Ω : Set E) := by
      obtain ⟨z, hz, rfl⟩ := hy
      rw [L.symm_apply_apply]
      exact hz
    exact (hdiff x _ hy').comp y L.symm.differentiableAt
  let B := max 1 (‖L.symm.toContinuousLinearMap‖ ^ 2)
  have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_right _ _)
  have en (x : X) := L.memLp_two_fderiv_comp_symm_energy (hf x) (hd x)
  have hb (x : X) :
      (∫ y in (Ω' : Set P), ‖f' x y‖ ^ 2 + ‖fderiv ℝ (f' x) y‖ ^ 2 ∂μ.map L) ≤
        B * C * ‖x‖ ^ 2 := by
    calc
      _ ≤ B * (∫ y in (Ω : Set E), ‖f x y‖ ^ 2 + ‖fderiv ℝ (f x) y‖ ^ 2 ∂μ) :=
        (en x).2.2
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbound x) hB
  obtain ⟨T, hT, hTx⟩ := exists_compact_restrict_hilbert (μ.map L) Ω' V'
    hVc' hVO' f' hdiff' (fun x => (en x).1) (fun x => (en x).2.1) (mul_nonneg hB hC) hb
  let e := L.toHomeomorph.toMeasurableEquiv
  have hL : MeasurePreserving L (μ.restrict V) ((μ.map L).restrict V') := by
    refine ⟨L.continuous.measurable, ?_⟩
    change (μ.restrict (V : Set E)).map e = (μ.map e).restrict (e '' (V : Set E))
    rw [e.restrict_map, e.injective.preimage_image]
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ L hL).toContinuousLinearMap
  refine ⟨J.comp T, hT.clm_comp J, fun x => ?_⟩
  apply (Lp.coeFn_compMeasurePreserving (T (x : UniformSpace.Completion X)) hL).trans
  have h := hL.quasiMeasurePreserving.ae_eq_comp (hTx x)
  simpa only [Function.comp_def, f', LinearMap.coe_mk, AddHom.coe_mk, L.symm_apply_apply] using h

end TauCeti
