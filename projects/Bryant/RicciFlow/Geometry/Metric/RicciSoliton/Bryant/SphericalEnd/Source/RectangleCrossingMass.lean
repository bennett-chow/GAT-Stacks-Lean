/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRectangleCrossing
import Mathlib.MeasureTheory.Measure.Prod

/-! # Integrated rectangle crossing on the actual closed four-manifold -/
noncomputable section
open Set Manifold MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal
namespace BryantBlueprint.SphericalEnd

private theorem one_le_of_ae {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsProbabilityMeasure m] {U : Set X} (hu : ∀ᵐ x ∂m, x ∈ U) : 1 ≤ m U := by
  simpa only [measure_univ] using
    (measure_mono_ae (show (univ : Set X) ≤ᵐ[m] U from hu.mono fun _ h _ => h))

private theorem one_le_three_marginals
    {Z L R A : Type*} [MeasurableSpace Z] [MeasurableSpace L] [MeasurableSpace R]
    [MeasurableSpace A] (μ : Measure Z) (ν : Measure L) (τ : Measure R) (σ : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure σ] {B : Set (Z × L)} {C : Set (Z × R)} {D : Set (Z × A)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ᵐ z ∂μ, ∀ᵐ l ∂ν, ∀ᵐ r ∂τ, ∀ᵐ a ∂σ, (z, l) ∈ B ∨ (z, r) ∈ C ∨ (z, a) ∈ D) :
    1 ≤ (μ.prod ν) B + (μ.prod τ) C + (μ.prod σ) D := by
  have hp : ∀ᵐ z ∂μ, (1 : ℝ≥0∞) ≤ ν (Prod.mk z ⁻¹' B) + τ (Prod.mk z ⁻¹' C) +
      σ (Prod.mk z ⁻¹' D) := by
    filter_upwards [h] with z hz
    by_cases hb : ∀ᵐ l ∂ν, (z, l) ∈ B
    · exact (one_le_of_ae ν (U := Prod.mk z ⁻¹' B) hb).trans (le_add_right (le_add_right le_rfl))
    by_cases hc : ∀ᵐ r ∂τ, (z, r) ∈ C
    · exact (one_le_of_ae τ (U := Prod.mk z ⁻¹' C) hc).trans (le_add_right (le_add_left le_rfl))
    have hl := (not_eventually.mp hb).and_eventually hz
    obtain ⟨l, hl, hrest⟩ := hl.exists
    obtain ⟨r, hr, htop⟩ := ((not_eventually.mp hc).and_eventually hrest).exists
    have hd := htop.mono fun a ha => (ha.resolve_left hl).resolve_left hr
    exact (one_le_of_ae σ (U := Prod.mk z ⁻¹' D) hd).trans (le_add_left le_rfl)
  let u (z : Z) := ν (Prod.mk z ⁻¹' B)
  let v (z : Z) := τ (Prod.mk z ⁻¹' C)
  let w (z : Z) := σ (Prod.mk z ⁻¹' D)
  have hu : Measurable u := measurable_measure_prodMk_left hB
  have hv : Measurable v := measurable_measure_prodMk_left hC
  have ht := lintegral_mono_ae hp
  change (∫⁻ _z : Z, (1 : ℝ≥0∞) ∂μ) ≤ ∫⁻ z, (u z+v z)+w z ∂μ at ht
  rw [lintegral_add_left (by fun_prop : Measurable (fun z => u z+v z)),
    lintegral_add_left hu] at ht
  simpa only [Measure.prod_apply hB, Measure.prod_apply hC, Measure.prod_apply hD, lintegral_const,
    measure_univ, mul_one, u, v, w] using ht

/-- The top image accounts for every parameter not accounted for by a failed
left or right side test. The probability measures may localize the crossing to
arbitrary boxes with absolutely continuous transverse and left marginals. -/
theorem one_le_rectangle_crossing_masses_four_manifold
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (ν τ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure σ] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    {B C D : Set ((EuclideanSpace ℝ (Fin 3)) × ℝ)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hside : ∀ᵐ z ∂μ, ∀ᵐ l ∂ν, ∀ᵐ r ∂τ, ∀ᵐ a ∂σ, l < r ∧
      ((z, l) ∉ B → ∃! p, Z p = z ∧ w p = l ∧ h p ≤ a) ∧
      ((z, r) ∉ C → ∀ q, Z q = z → w q = r → a < h q) ∧
      (∀ q, Z q = z → w q ∈ Icc l r → h q = a → (z, a) ∈ D)) :
    1 ≤ (μ.prod ν) B + (μ.prod τ) C + (μ.prod σ) D := by
  apply one_le_three_marginals μ ν τ σ hB hC hD
  filter_upwards [hμ.ae_le (ae_rectangle_crossing_four_manifold I Z w h hZ hw hh), hside]
    with z hz hside
  filter_upwards [hν.ae_le hz, hside] with l hl hside
  filter_upwards [hside] with r hside
  filter_upwards [hside] with a hside
  by_cases hb : (z, l) ∈ B
  · exact Or.inl hb
  by_cases hc : (z, r) ∈ C
  · exact Or.inr (Or.inl hc)
  obtain ⟨q, hq, hqw, hqh⟩ := hl r a hside.1 (hside.2.1 hb) (hside.2.2.1 hc)
  exact Or.inr (Or.inr (hside.2.2.2 q hq hqw hqh))
end BryantBlueprint.SphericalEnd
