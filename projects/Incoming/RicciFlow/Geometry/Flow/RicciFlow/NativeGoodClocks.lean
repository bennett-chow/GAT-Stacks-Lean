/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointGreenPair
import RicciFlow.Analysis.TransverseTwoSquares

/-! # Separated good clocks on the original physical window -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Choose two physical times in a prescribed full-measure set.
The action uses the same half-open interval as the shrinking limit. -/
def nativeGoodClocksContract : Prop :=
  ∀ (T l α : ℝ) (G S : ℝ → ℝ) (good : Set ℝ),
    let J := Ioc (T - 3 * l / 4) (T - l / 2)
    let θ := α + Real.sqrt (l * ∫ t in J, S t)
    let e := fun t => α + 2 * (T - t) * (G t + Real.sqrt (S t))
    0 < l → 0 ≤ α → IntegrableOn G J → IntegrableOn S J →
    (∀ᵐ t ∂volume.restrict J, 0 ≤ G t ∧ 0 ≤ S t ∧ t ∈ good) →
    2 * (∫ t in J, G t) ≤ α →
    ∃ s ∈ J, ∃ t ∈ J, s ∈ good ∧ t ∈ good ∧
      T - s ∈ Icc (11 * l / 16) (12 * l / 16) ∧
      T - t ∈ Icc (8 * l / 16) (9 * l / 16) ∧
      l / 8 ≤ t - s ∧ T - s + (T - t) ≤ 21 * l / 16 ∧
      e s ≤ 16 * θ ∧ e t ≤ 16 * θ

private lemma physical_reflection (T a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (hi : IntegrableOn f (Ioc (T - b) (T - a))) :
    IntegrableOn (fun q => f (T - q)) (Icc a b) ∧
    (∫ q in Icc a b, f (T - q)) = ∫ t in Ioc (T - b) (T - a), f t := by
  have hle := sub_le_sub_left hab T
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    simpa only [sub_sub_cancel] using (h.comp_sub_left T).symm
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_of_le hle]

private lemma physical_good (T a b : ℝ) (P : ℝ → Prop)
    (hp : ∀ᵐ t ∂volume.restrict (Ioc (T - b) (T - a)), P t) :
    ∀ᵐ q ∂volume.restrict (Icc a b), P (T - q) := by
  have hr := (ae_restrict_iff' measurableSet_Ioc).mp hp
  have ht := (volume.measurePreserving_sub_left T).quasiMeasurePreserving.ae hr
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem measurableSet_Ioo] with q hq h
  exact hq ⟨sub_lt_sub_left h.2 T, sub_le_sub_left h.1.le T⟩

/-- Apply the two-lag selector to the error majorant itself. The good set
retains the physical interval, including the half-open endpoint convention. -/
theorem native_good_clocks : nativeGoodClocksContract := by
  intro T l α G S good J θ e hl ha hG hS hp hb
  let I := Icc (l / 2) (3 * l / 4)
  let U := fun q => G (T - q)
  let V := fun q => Real.sqrt (S (T - q))
  let σ := fun q => α + 2 * q * (U q + V q)
  let H := {q | T - q ∈ J ∧ T - q ∈ good}
  have hle : l / 2 ≤ 3 * l / 4 := by linarith
  obtain ⟨hi, hi'⟩ := physical_reflection T _ _ hle G hG
  obtain ⟨hj, hj'⟩ := physical_reflection T _ _ hle S hS
  have hg : ∀ᵐ q ∂volume.restrict I, 0 ≤ U q ∧ 0 ≤ S (T - q) ∧ q ∈ H := by
    apply physical_good T (l / 2) (3 * l / 4) (fun t =>
      0 ≤ G t ∧ 0 ≤ S t ∧ t ∈ J ∧ t ∈ good)
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with t h ht
    exact ⟨h.1, h.2.1, ht, h.2.2⟩
  have he : (fun q => V q ^ 2) =ᵐ[volume.restrict I] (fun q => S (T - q)) :=
    hg.mono fun _ h => Real.sq_sqrt h.2.1
  have hA : (∫ q in I, V q ^ 2) = ∫ t in J, S t := (integral_congr_ae he).trans hj'
  have hu : 2 * (∫ q in I, U q) ≤ α := by
    rw [show (∫ q in I, U q) = _ from hi']
    exact hb
  obtain ⟨x, hx, y, hy, hX, hY, hxy, hs, h₁, h₂⟩ :=
    transverse_good_lags (M := 0) (G := U) (S := V) (σ := σ) (good := H) hl ha hi
      (hj.congr_fun_ae he.symm) (by
        filter_upwards [hg, ae_restrict_mem measurableSet_Icc] with q h hq
        have hq₀ : 0 ≤ q := (by positivity : 0 ≤ l / 2).trans hq.1
        have hv : 0 ≤ V q := Real.sqrt_nonneg _
        refine ⟨h.1, hv, h.2.2, ?_⟩
        rw [sub_zero, abs_of_nonneg (show 0 ≤ σ q from
          add_nonneg ha (mul_nonneg (by positivity) (add_nonneg h.1 hv)))]) hu
  change |σ x - 0| ≤ 16 * (α + Real.sqrt (l * ∫ q in I, V q ^ 2)) at h₁
  change |σ y - 0| ≤ 16 * (α + Real.sqrt (l * ∫ q in I, V q ^ 2)) at h₂
  rw [sub_zero, hA] at h₁ h₂
  refine ⟨T - x, hX.1, T - y, hY.1, hX.2, hY.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [sub_sub_cancel]
  · rwa [sub_sub_cancel]
  · linarith only [hxy]
  · rwa [sub_sub_cancel, sub_sub_cancel]
  · simpa only [e, sub_sub_cancel] using (le_abs_self _).trans h₁
  · simpa only [e, sub_sub_cancel] using (le_abs_self _).trans h₂

end DifferentialGeometry.PDE.RicciFlow
end
