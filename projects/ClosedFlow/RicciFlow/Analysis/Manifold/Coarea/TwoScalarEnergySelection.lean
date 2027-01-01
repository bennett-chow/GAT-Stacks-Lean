/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarFixedLevel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Successive actual coarea selection outside a small bad image

A measurable projected bad set of product measure less than one is avoided
by successive scalar choices. Fubini is used only for that ordinary bad set;
the reciprocal-Gram energy is integrated only after the first level is fixed.
Thus joint measurability of fiber energy in both coordinate values is absent
from the hypotheses and the proof. All selected fibers are realized and regular.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Manifold.Coarea

private theorem exists_interval_parameter_avoiding_with_energy
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) {C : ℝ≥0}
    (henergy : ∫⁻ s, H s ≤ C) {N B : Set ℝ} (hN : volume N = 0)
    (hB : volume B < 1) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, s ∉ B ∧ s ∉ N ∧ H s < (C : ℝ≥0∞) + 1 := by
  let L : ℝ≥0∞ := (C : ℝ≥0∞) + 1
  have hL0 : L ≠ 0 := by dsimp [L]; positivity
  have hLt : L ≠ (∞ : ℝ≥0∞) := by dsimp [L]; finiteness
  have hratio : (C : ℝ≥0∞) / L < 1 := by
    apply (ENNReal.div_lt_iff (Or.inl hL0) (Or.inl hLt)).mpr
    simpa only [one_mul] using ENNReal.lt_add_right (a := (C : ℝ≥0∞))
      ENNReal.coe_ne_top (by simp : (1 : ℝ≥0∞) ≠ 0)
  have htail : volume {s | L ≤ H s} < 1 :=
    ((meas_ge_le_lintegral_div hH.aemeasurable hL0 hLt).trans
      (ENNReal.div_le_div_right henergy L)).trans_lt hratio
  have hsmall : volume (B ∪ (N ∪ {s | L ≤ H s})) < volume (Ioo (-1 : ℝ) 1) := by
    calc
      volume (B ∪ (N ∪ {s | L ≤ H s})) ≤
          volume B + (volume N + volume {s | L ≤ H s}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ < 1 + 1 := by simpa only [hN, zero_add] using ENNReal.add_lt_add hB htail
      _ = volume (Ioo (-1 : ℝ) 1) := by norm_num [Real.volume_Ioo]
  have hnsub : ¬ Ioo (-1 : ℝ) 1 ⊆ B ∪ (N ∪ {s | L ≤ H s}) :=
    fun hs => (measure_mono hs).not_gt hsmall
  obtain ⟨s, hs, hn⟩ := Set.not_subset.mp hnsub
  exact ⟨s, hs, fun h => hn (Or.inl h), fun h => hn (Or.inr (Or.inl h)),
    lt_of_not_ge (fun h => hn (Or.inr (Or.inr h)))⟩

section Scalar
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- Scalar coarea and Sard PRODUCE a regular level in `(-1,1)` with bounded
inverse-gradient energy in its actual induced volume. No regular-value or
energy-decomposition supplier is an input. -/
theorem exists_regular_level_avoiding_with_inverse_gradient_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {B : Set ℝ} (hB : volume B < 1)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {w : M → ℝ≥0∞} (hw : Measurable w)
    {C : ℝ≥0} (henergy : ∫⁻ x, w x ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ C) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, s ∉ B ∧ ∃ hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0,
      let _ := regularLevelChartedSpace hf s hreg
      let _ := regularLevelIsManifold hf s hreg
      let _ : CompactSpace {x : M // f x = s} :=
        isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
      (∫⁻ x : {x : M // f x = s}, w x.1 / ENNReal.ofReal
        (Real.sqrt (g.inner x.1 (gradientFun g f x.1) (gradientFun g f x.1)))
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := {x : M // f x = s}) (regularLevelMetric g hf s hreg)) < (C : ℝ≥0∞) + 1 := by
  classical
  obtain ⟨hm, he⟩ := coarea_regular_points_inverse_gradient g hf hw
  have hbound : (∫⁻ s : ℝ, ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      w x / ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
      ∂riemannianHausdorffMeasure g n) ≤ C :=
    he.symm.le.trans ((lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans henergy)
  obtain ⟨N, _, hN, _, _, hregular, _⟩ :=
    RicciFlow.Analysis.Manifold.exists_compact_null_regular_values hf
      (HasCompactSupport.of_compactSpace f) 0
  obtain ⟨s, hs, hsB, hsN, hlow⟩ :=
    exists_interval_parameter_avoiding_with_energy hm hbound hN hB
  let hreg := hregular s hsN
  refine ⟨s, hs, hsB, hreg, ?_⟩
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let _ : CompactSpace {x : M // f x = s} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
  let gL := regularLevelMetric g hf s hreg
  have hsub : {x | f x = s} ⊆ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} := fun x hx => hreg x hx
  rw [inter_eq_right.mpr hsub] at hlow
  have hmweight : Measurable (fun x => w x / ENNReal.ofReal
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))) :=
    hw.div (ENNReal.continuous_ofReal.comp (continuous_metricGradientNorm g hf)).measurable
  have hmap := map_regularLevel_volume_eq_hausdorff g hf s hreg
  rw [← hmap, lintegral_map hmweight continuous_subtype_val.measurable] at hlow
  exact hlow
end Scalar

section TwoScalars
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- Two successive scalar selections produce a nonempty regular fiber of the
GIVEN two coordinates and bound its reciprocal original spatial-Gram energy.
The bound `C + 2` is uniform. No jointly measurable two-value energy, chosen
fiber, Jacobian law, or energy bound on a chosen fiber is supplied. -/
theorem exists_nonempty_regular_two_scalar_fiber_avoiding_with_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hsmall : volume.prod volume B < 1)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (himage : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ∃ x : M, f x = s ∧ h x = t)
    {w : M → ℝ≥0∞} (hw : Measurable w) {C : ℝ≥0}
    (henergy : ∫⁻ x, w x ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ C) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, ∃ t ∈ Ioo (-1 : ℝ) 1,
      ∃ hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0,
      let _ := regularLevelChartedSpace hf s hreg
      let _ := regularLevelIsManifold hf s hreg
      let _ : CompactSpace {x : M // f x = s} :=
        isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
      let gL := regularLevelMetric g hf s hreg
      (s, t) ∉ B ∧ (∃ x : M, f x = s ∧ h x = t) ∧
      (∀ x : {x : M // f x = s}, h x.1 = t →
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) (h ∘ Subtype.val) x ≠ 0) ∧
      (∫⁻ x in {x : {x : M // f x = s} | h x.1 = t},
        w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
          ∂riemannianHausdorffMeasure gL n) < (C : ℝ≥0∞) + 2 := by
  classical
  let β : ℝ → ℝ≥0∞ := fun s => volume (Prod.mk s ⁻¹' B)
  have hβ : Measurable β := measurable_measure_prodMk_left hB
  have hβint : ∫⁻ s, β s < 1 := by rwa [← Measure.prod_apply hB]
  have hbad : volume {s | 1 ≤ β s} < 1 := by
    have hh := meas_ge_le_lintegral_div (μ := volume) hβ.aemeasurable
      (by simp : (1 : ℝ≥0∞) ≠ 0)
      (by simp : (1 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    calc
      volume {s | 1 ≤ β s} ≤ ∫⁻ s, β s := by simpa only [div_one] using hh
      _ < 1 := hβint
  obtain ⟨s, hs, hsB, hreg, hsenergy⟩ :=
    exists_regular_level_avoiding_with_inverse_gradient_energy g hbad hf hw henergy
  have hsection : volume (Prod.mk s ⁻¹' B) < 1 := lt_of_not_ge hsB
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let : CompactSpace {x : M // f x = s} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
  let gL := regularLevelMetric g hf s hreg
  let hL : {x : M // f x = s} → ℝ := h ∘ Subtype.val
  have hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞ hL :=
    hh.comp (contMDiff_regularLevelInclusion hf s hreg)
  obtain ⟨hm, he⟩ := coarea_fixed_regular_level_inverse_spatial_gram g hf hh s hreg hw
  have hbound : (∫⁻ t : ℝ, ∫⁻ x in {x : {x : M // f x = s} |
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} ∩ {x | hL x = t},
      w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
        ∂riemannianHausdorffMeasure gL n) ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [hL, gL]
    simp only [Function.comp_apply]
    rw [← he]
    exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans
      (by simpa only [ENNReal.coe_add, ENNReal.coe_one] using hsenergy.le)
  obtain ⟨N, _, hN, _, _, htregular, _⟩ :=
    RicciFlow.Analysis.Manifold.exists_compact_null_regular_values hhL
      (HasCompactSupport.of_compactSpace hL) 0
  obtain ⟨t, ht, htB, htN, htenergy⟩ :=
    exists_interval_parameter_avoiding_with_energy hm hbound hN hsection
  refine ⟨s, hs, t, ht, hreg, htB, himage s hs t ht, htregular t htN, ?_⟩
  have hsub : {x | hL x = t} ⊆ {x | mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} :=
    fun x hx => htregular t htN x hx
  dsimp only [hL] at hsub
  simp only [Function.comp_apply] at hsub
  rw [inter_eq_right.mpr hsub] at htenergy
  simpa only [ENNReal.coe_add, ENNReal.coe_one, add_assoc, one_add_one_eq_two] using htenergy
end TwoScalars

end RicciFlow.Analysis.Manifold.Coarea
