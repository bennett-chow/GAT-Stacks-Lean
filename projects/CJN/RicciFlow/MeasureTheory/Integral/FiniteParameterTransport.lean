/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.LocalTransportAE
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring
/-!
# Finite sampling of locally transported pair costs.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.MeasureTheory
/-- Finite time sampling and an actual local pushforward identity control
the integrated supremum of a transported pair cost. The regularity input
is a local time modulus, not a supremum-integral interchange. -/
theorem lintegral_iSup_second_transport_le_finite_net
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {A B : Set α} (hA : MeasurableSet A) (hAB : A ⊆ B)
    {S : Set ℝ} {Φ : ℝ → α → α}
    (hΦ : ∀ t ∈ S, MeasurableEmbedding (Φ t))
    (hmap : ∀ t ∈ S, (Measure.map (Φ t) μ).restrict B = μ.restrict B)
    (himage : ∀ t ∈ S, MapsTo (Φ t) A B)
    {D : α × α → ℝ≥0∞} (hD : Measurable D)
    {ι : Type*} [Fintype ι] (grid : ι → ℝ) (hgrid : ∀ i, grid i ∈ S)
    {K η : ℝ} (hK : 0 ≤ K)
    (hcover : ∀ t ∈ S, ∃ i, |t - grid i| ≤ η)
    (hmodulus : ∀ x ∈ A, ∀ y ∈ A, ∀ s ∈ S, ∀ t ∈ S,
      D (x, Φ s y) ≤ D (x, Φ t y) + ENNReal.ofReal (K * |s - t|)) :
    (∫⁻ xy in A ×ˢ A, ⨆ t : S, D (xy.1, Φ t.val xy.2) ∂μ.prod μ) ≤
      (Fintype.card ι : ℝ≥0∞) * (∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ) +
        ENNReal.ofReal (K * η) * (μ A) ^ 2 := by
  classical
  let C := fun i (xy : α × α) => D (xy.1, Φ (grid i) xy.2)
  have hC : ∀ i, Measurable (C i) := fun i =>
    hD.comp (measurable_fst.prodMk ((hΦ _ (hgrid i)).measurable.comp measurable_snd))
  have hi (i : ι) : (∫⁻ xy in A ×ˢ A, C i xy ∂μ.prod μ) ≤
      ∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ := by
    have he : MeasurableEmbedding (Prod.map id (Φ (grid i))) :=
      (show MeasurableEmbedding (id : α → α) from MeasurableEmbedding.id).prodMap
        (hΦ _ (hgrid i))
    apply setLIntegral_comp_le_of_map_restrict_eq he
    · rw [← Measure.map_prod_map μ μ measurable_id (hΦ _ (hgrid i)).measurable,
        Measure.map_id, ← Measure.prod_restrict, hmap _ (hgrid i), Measure.prod_restrict]
    · intro xy hxy
      exact ⟨hAB hxy.1, himage _ (hgrid i) hxy.2⟩
  have hp (xy : α × α) (hxy : xy ∈ A ×ˢ A) :
      (⨆ t : S, D (xy.1, Φ t.val xy.2)) ≤
        (∑ i, C i xy) + ENNReal.ofReal (K * η) := by
    apply iSup_le
    intro t
    obtain ⟨i, hi⟩ := hcover t.val t.property
    apply (hmodulus xy.1 hxy.1 xy.2 hxy.2 t.val t.property (grid i) (hgrid i)).trans
    apply add_le_add
    · exact Finset.single_le_sum (f := fun j => C j xy) (fun _ _ => zero_le) (Finset.mem_univ i)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hi hK)
  calc
    _ ≤ ∫⁻ xy in A ×ˢ A, (∑ i, C i xy) + ENNReal.ofReal (K * η) ∂μ.prod μ :=
      setLIntegral_mono' (hA.prod hA) hp
    _ = (∑ i, ∫⁻ xy in A ×ˢ A, C i xy ∂μ.prod μ) +
        ENNReal.ofReal (K * η) * (μ A) ^ 2 := by
      rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ (fun i _ => hC i),
        setLIntegral_const, Measure.prod_prod]
      ring
    _ ≤ _ := add_le_add (by
      calc
        _ ≤ ∑ _i : ι, ∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ := Finset.sum_le_sum (fun i _ => hi i)
        _ = _ := by simp) le_rfl
end RicciFlow.MeasureTheory
