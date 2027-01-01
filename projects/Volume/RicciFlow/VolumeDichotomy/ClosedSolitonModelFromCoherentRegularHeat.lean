/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SolitonReverse
import RicciFlow.VolumeDichotomy.ClosedTangentKernelTransportFromDensePoles

/-! # The normalized soliton model on the prescribed coherent trajectories -/
noncomputable section
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Real
open Bamler Bamler.MetricFlow
open scoped Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Coherent slice homotheties identify the soliton model of the actual distinguished law.
For the ordinary kernel it suffices to know transport at positive lag on a dense set of
later poles. Its value at parameter σ is the physical backward law at the reference slice,
with the later pole moved to time exp(-σ) times the reference time. -/
theorem closedSolitonModel_of_coherent_regular_heat
    {I : Set ℝ} (hI : IsSolitonTimes I) (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (t₀ : I) (D : (s t : I) → F.Slice s ≃ F.Slice t)
    (scale : ∀ s t x y, dist (D s t x) (D s t y) =
      ((solitonScale t : ℝ) / solitonScale s) * dist x y)
    (comp : ∀ r s t x, D s t (D r s x) = D r t x)
    (mass : ∀ t, (μ.probability t : Measure _).map (D t t₀) = μ.probability t₀)
    (U : (t : I) → Set (F.Slice t)) (dense : ∀ t, Dense (U t))
    (heat : ∀ (s t a b : I) (st : s < t) (ab : a < b),
      (a : ℝ) * t = s * b → ∀ x ∈ U t,
        (F.kernel s t st.le x).map (D s a) = F.kernel a b ab.le (D t b x)) :
    ∃ A : SolitonModel hI F μ (NormalizedSlice hI F t₀),
      ∀ t x, A.phi t x = NormalizedSlice.mk hI F t₀ (D t t₀ x) := by
  have pos (t : I) : 0 < (solitonScale t : ℝ) := NNReal.coe_pos.mpr (solitonScale_pos (hI.neg t.2))
  have continuous (s t : I) : Continuous (D s t) :=
    (LipschitzWith.of_dist_le_mul (K := solitonScale t / solitonScale s) fun x y =>
      (scale s t x y).le).continuous
  have transport (s t a b : I) (st : s ≤ t) (ab : a ≤ b) (ratio : (a : ℝ)*t = s*b)
      (x : F.Slice t) : (F.kernel s t st x).map (D s a) = F.kernel a b ab (D t b x) := by
    rcases st.eq_or_lt with rfl | st
    · have eq : a = b := Subtype.ext (by
        rw [mul_comm (a : ℝ)] at ratio
        exact mul_left_cancel₀ (hI.neg s.2).ne ratio)
      subst b
      rw [F.kernel_refl,F.kernel_refl,Kernel.id_apply,Kernel.id_apply,
        Measure.map_dirac' (continuous s a).measurable]
    · have ab' : a < b := lt_of_le_of_ne ab (by
        rintro rfl
        rw [mul_comm (s : ℝ)] at ratio
        exact st.ne (Subtype.ext (mul_left_cancel₀ (hI.neg a.2).ne ratio).symm))
      let f (y : F.Slice t) := (F.kernelProbability s t st.le y).map (D s a)
      let g (y : F.Slice t) := F.kernelProbability a b ab (D t b y)
      have cf : Continuous f := (ProbabilityMeasure.continuous_map (continuous s a)).comp
        (F.continuous_kernelProbability s t st.le)
      have cg : Continuous g := (F.continuous_kernelProbability a b ab).comp (continuous t b)
      have du : DenseRange (Subtype.val : U t → F.Slice t) := by
        simpa only [DenseRange,Subtype.range_coe] using dense t
      have eq : f = g := du.equalizer cf cg (funext fun y => by
        apply ProbabilityMeasure.toMeasure_injective
        simpa only [f,g,Function.comp_apply,ProbabilityMeasure.toMeasure_map,
          MetricFlow.kernelProbability,Measure.coe_toProbabilityMeasure] using
          heat s t a b st ab' ratio y.val y.property)
      have row := congrArg (ProbabilityMeasure.toMeasure (Ω := F.Slice a)) (congrFun eq x)
      simpa only [f,g,ProbabilityMeasure.toMeasure_map,MetricFlow.kernelProbability,
        Measure.coe_toProbabilityMeasure] using row
  let slice (t : I) : F.Slice t ≃ᵢ ScaledMetric (solitonScale t) (NormalizedSlice hI F t₀) :=
    { toEquiv := (D t t₀).trans ((NormalizedSlice.equiv hI F t₀).trans (ScaledMetric.equiv _ _))
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change (solitonScale t : ℝ) * dist (NormalizedSlice.mk hI F t₀ (D t t₀ x))
          (NormalizedSlice.mk hI F t₀ (D t t₀ y)) = dist x y
        rw [NormalizedSlice.dist_mk,scale]
        field_simp [(pos t).ne',(pos t₀).ne'] }
  let model : SolitonModel hI F μ (NormalizedSlice hI F t₀) :=
    { slice := slice
      potential := (μ.probability t₀).map (NormalizedSlice.mk hI F t₀)
      map_probability := fun t => by
        rw [ProbabilityMeasure.toMeasure_map,← mass t,
          Measure.map_map (NormalizedSlice.measurable_mk hI F t₀) (continuous t t₀).measurable]
        rfl
      measure := fun σ hσ y => (F.kernelProbability t₀ (hI.modelTime t₀ σ hσ)
        (hI.le_modelTime t₀ σ hσ) (D t₀ _ (NormalizedSlice.val hI F t₀ y))).map
          (NormalizedSlice.mk hI F t₀)
      map_kernel := fun s t st x => by
        let σ := log ((s : ℝ)/t)
        have hσ : 0 ≤ σ := log_div_nonneg_of_le_of_neg st (hI.neg t.2)
        let b := hI.modelTime t₀ σ hσ
        have ratio : (t₀ : ℝ)*t = s*b := by
          change (t₀ : ℝ)*t = s*(exp (-log ((s : ℝ)/t)) * t₀)
          rw [exp_neg,exp_log (div_pos_of_neg_of_neg (hI.neg s.2) (hI.neg t.2)),inv_div]
          field_simp [(hI.neg s.2).ne]
        change (F.kernel s t st x).map (NormalizedSlice.mk hI F t₀ ∘ D s t₀) =
          (F.kernel t₀ b _ (D t₀ b (D t t₀ x))).map (NormalizedSlice.mk hI F t₀)
        rw [← Measure.map_map (NormalizedSlice.measurable_mk hI F t₀) (continuous s t₀).measurable,
          transport s t t₀ b st (hI.le_modelTime t₀ σ hσ) ratio,comp] }
  exact ⟨model,fun _ _ => rfl⟩

end RicciFlow.VolumeDichotomy
