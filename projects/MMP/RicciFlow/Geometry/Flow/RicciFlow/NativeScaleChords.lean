/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartOverlap

/-! # Endpoint and intermediate laws of translated chart chords -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For the endpoint law only null sets matter. Intermediate times
have domination constant one, including time zero. -/
def nativeScaleChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (K B : Set E) (s : ℝ) (π : Measure E) [IsProbabilityMeasure π],
    MeasurableSet K → MeasurableSet B → Convex ℝ B → ρ B ≠ ⊤ → K ⊆ B →
    0 < s → π ≪ ρ → (∀ᵐ w ∂π, ∀ p ∈ K, p + s • w ∈ B) →
    let μ := ρ.restrict K
    let ν := ρ.restrict B
    let τ := volume.restrict (Icc (0 : ℝ) 1)
    let F := fun a : E × E => (a.1, a.1 + s • a.2)
    let g := fun a : (E × E) × ℝ => a.1.1 + a.2 • (s • a.1.2)
    Measure.map F (μ.prod π) ≪ ν.prod ν ∧ Measure.map g ((μ.prod π).prod τ) ≤ ν

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]

private theorem translated_slice {K B : Set E} {s : ℝ} {π : Measure E}
    [IsProbabilityMeasure π] (hK : MeasurableSet K)
    (hc : Convex ℝ B) (hb : ρ B ≠ ⊤) (hk : K ⊆ B)
    (hw : ∀ᵐ w ∂π, ∀ p ∈ K, p + s • w ∈ B)
    (A : Set E) (hA : MeasurableSet A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((ρ.restrict K).prod π) ((fun a : E × E => a.1 + t • (s • a.2)) ⁻¹' A) ≤
      ρ.restrict B A := by
  have hfin : IsFiniteMeasure (ρ.restrict K) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hb (measure_mono hk))
  have he : ρ.restrict B A = ∫⁻ _ : E, ρ.restrict B A ∂π := by simp
  refine le_trans ?_ he.ge
  rw [Measure.prod_apply_symm (hA.preimage (by fun_prop))]
  apply lintegral_mono_ae
  filter_upwards [hw] with w hw'
  change ρ.restrict K ((fun x => x + t • (s • w)) ⁻¹' A) ≤ _
  rw [Measure.restrict_apply' hK, Measure.restrict_apply hA]
  refine le_trans (b := ρ ((· + t • (s • w)) ⁻¹' (A ∩ B))) (measure_mono ?_) ?_
  · rintro x ⟨hx, hxK⟩
    have h := hc.add_smul_sub_mem (hk hxK) (hw' x hxK) ht
    rw [add_sub_cancel_left] at h
    exact ⟨hx, h⟩
  · exact (measure_preimage_add_right ρ _ _).le

/-- At the endpoint, dilate the direction only for null sets.
For intermediate times translate the starting point instead. -/
theorem native_scale_chords : nativeScaleChordsContract := by
  intro X _ _ _ _ _ μ _ K B s π _ hK hB hc hb hk hs hπ hw σ ν τ F g
  have hσ : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hb (measure_mono hk))
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hF : Measurable F := by unfold F; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA ha => ?_
    rw [Measure.map_apply hF hA]
    apply Measure.measure_prod_null_of_ae_null (hA.preimage hF)
    have hsub : σ ≤ ν := Measure.restrict_mono hk le_rfl
    have ha' := (Measure.measure_ae_null_of_prod_null ha).filter_mono (ae_mono hsub)
    filter_upwards [ae_restrict_mem hK, ha'] with x hx hh
    change μ.restrict B (Prod.mk x ⁻¹' A) = 0 at hh
    rw [Measure.restrict_apply' hB] at hh
    let S := (s • ·) ⁻¹' ((x + ·) ⁻¹' ((Prod.mk x ⁻¹' A) ∩ B))
    have hn : π S = 0 := by
      apply hπ
      unfold S
      rw [Measure.addHaar_preimage_smul μ hs.ne', measure_preimage_add, hh, mul_zero]
    refine nonpos_iff_eq_zero.mp ((measure_mono_ae (t := S) ?_).trans hn.le)
    filter_upwards [hw] with w hw' using fun h => ⟨h, hw' x hx⟩
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hg hA, Measure.prod_apply_symm (hA.preimage hg)]
    have he : ν A = ∫⁻ _ : ℝ, ν A ∂τ := by simp [τ]
    refine le_trans ?_ he.ge
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      translated_slice μ hK hc hb hk hw A hA t ht)

end DifferentialGeometry.PDE.RicciFlow
end
