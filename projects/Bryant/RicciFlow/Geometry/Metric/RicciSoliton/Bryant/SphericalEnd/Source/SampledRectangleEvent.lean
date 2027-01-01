/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRectangleCrossing

/-! # Probability of an arbitrary correlated event of rectangle tests -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure Manifold Filter DifferentialGeometry
open scoped ContDiff Manifold Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- Union bound for a measurable event in a product sample whose bad tests
are seen by the three two-coordinate marginals. -/
theorem measure_event_le_three_marginals
    {Z L R A : Type*} [MeasurableSpace Z] [MeasurableSpace L] [MeasurableSpace R]
    [MeasurableSpace A] (μ : Measure Z) (ν : Measure L) (τ : Measure R) (σ : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure σ] {Q : Set (Z × L × R × A)} {B : Set (Z × L)}
    {C : Set (Z × R)} {D : Set (Z × A)} (hQ : MeasurableSet Q)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ᵐ z ∂μ, ∀ᵐ l ∂ν, ∀ᵐ r ∂τ, ∀ᵐ a ∂σ, (z, l, r, a) ∈ Q →
      (z, l) ∈ B ∨ (z, r) ∈ C ∨ (z, a) ∈ D) :
    (μ.prod (ν.prod (τ.prod σ))) Q ≤ (μ.prod ν) B + (μ.prod τ) C + (μ.prod σ) D := by
  let m := μ.prod (ν.prod (τ.prod σ))
  let b (p : Z × L × R × A) := (p.1,p.2.1)
  let c (p : Z × L × R × A) := (p.1,p.2.2.1)
  let d (p : Z × L × R × A) := (p.1,p.2.2.2)
  have hb : MeasurePreserving b m (μ.prod ν) := (MeasurePreserving.id μ).prod measurePreserving_fst
  have hc : MeasurePreserving c m (μ.prod τ) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst.comp measurePreserving_snd)
  have hd : MeasurePreserving d m (μ.prod σ) :=
    (MeasurePreserving.id μ).prod (measurePreserving_snd.comp measurePreserving_snd)
  let V := (b ⁻¹' B ∪ c ⁻¹' C) ∪ d ⁻¹' D
  have hV : MeasurableSet V :=
    ((hb.measurable hB).union (hc.measurable hC)).union (hd.measurable hD)
  have ha : Q ≤ᵐ[m] V := by
    have hM : MeasurableSet {p | p ∈ Q → p ∈ V} := hQ.imp hV
    apply (ae_prod_iff_ae_ae hM).mpr
    filter_upwards [h] with z hz
    apply (ae_prod_iff_ae_ae (hM.preimage (measurable_prodMk_left (x := z)))).mpr
    filter_upwards [hz] with l hl
    apply (ae_prod_iff_ae_ae ((hM.preimage (measurable_prodMk_left (x := z))).preimage
      (measurable_prodMk_left (x := l)))).mpr
    filter_upwards [hl] with r hr
    filter_upwards [hr] with a hv hq
    exact or_assoc.mpr (hv hq)
  have hm := (measure_mono_ae ha).trans (measure_union_le (b ⁻¹' B ∪ c ⁻¹' C) (d ⁻¹' D))
  refine (hm.trans (add_le_add (measure_union_le _ _) le_rfl)).trans_eq ?_
  rw [hb.measure_preimage hB.nullMeasurableSet,hc.measure_preimage hC.nullMeasurableSet,
    hd.measure_preimage hD.nullMeasurableSet]

/-- In the true compact four-manifold, arbitrary sampled tests whose left
side has a unique low preimage, whose right side has none, and whose top
cannot be hit have measure bounded by the respective failed side/top tests. -/
theorem sampled_event_measure_le_of_rectangle_crossing
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (ν τ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [IsProbabilityMeasure σ] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    {Q : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ)}
    {B C D : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hQ : MeasurableSet Q) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hs : ∀ z l r a, (z, l, r, a) ∈ Q → l < r ∧
      ((z, l) ∉ B → ∃! p, Z p = z ∧ w p = l ∧ h p ≤ a) ∧
      ((z, r) ∉ C → ∀ p, Z p = z → w p = r → a < h p) ∧
      (∀ p, Z p = z → w p ∈ Icc l r → h p = a → (z, a) ∈ D)) :
    (μ.prod (ν.prod (τ.prod σ))) Q ≤ (μ.prod ν) B + (μ.prod τ) C + (μ.prod σ) D := by
  apply measure_event_le_three_marginals μ ν τ σ hQ hB hC hD
  filter_upwards [hμ.ae_le (ae_rectangle_crossing_four_manifold I Z w h hZ hw hh)] with z hz
  filter_upwards [hν.ae_le hz] with l hl
  filter_upwards with r
  filter_upwards with a hq
  obtain ⟨hlr,hleft,hright,htop⟩ := hs z l r a hq
  by_cases hb : (z, l) ∈ B
  · exact Or.inl hb
  by_cases hc : (z, r) ∈ C
  · exact Or.inr (Or.inl hc)
  obtain ⟨p,hz',hw',hh'⟩ := hl r a hlr (hleft hb) (hright hc)
  exact Or.inr (Or.inr (htop p hz' hw' hh'))

end BryantBlueprint.SphericalEnd
