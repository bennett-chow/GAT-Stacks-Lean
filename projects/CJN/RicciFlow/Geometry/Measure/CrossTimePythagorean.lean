/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.FiniteParameterTransport
import RicciFlow.Geometry.Metric.CrossPythagoreanVariation

/-!
# Integrated two-time Pythagorean control from actual local transport.
-/

noncomputable section
namespace RicciFlow.Geometry
open Set _root_.MeasureTheory
open scoped ENNReal Topology
/-- Finite time sampling upgrades the actual one-moving-endpoint
Pythagorean cost to a comparison at two independent endpoint times.
Local volume conservation, time speed and potential Lipschitz bounds
supply the upgrade, with an explicit finite-net loss. -/
theorem lintegral_iSup_cross_time_pythagorean_le_finite_net
    {α : Type*} [MetricSpace α] [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {F : ℝ → α → α} {f : α → ℝ} {T R L Lf η : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLf : 0 ≤ Lf)
    (hF : ∀ t ∈ Icc (-T) T, MeasurableEmbedding (F t))
    (hmap : ∀ t ∈ Icc (-T) T, (Measure.map (F t) μ).restrict B = μ.restrict B)
    (himage : ∀ t ∈ Icc (-T) T, MapsTo (F t) A B)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ R)
    (hpotential : ∀ x ∈ B, ∀ y ∈ B, |f x - f y| ≤ Lf * dist x y)
    (hspeed : ∀ x ∈ A, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      dist (F s x) (F t x) ≤ L * |s - t|)
    (hD : Measurable ((B ×ˢ B).indicator (fun xy : α × α =>
      ⨆ t : Icc (-T) T, ‖dist (F t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        t.val * (f xy.1 - f xy.2) - t.val ^ 2 / 2‖ₑ)))
    {J : α → ℝ≥0∞} (hJ : Measurable J)
    (hcoord : ∀ y ∈ A, ∀ s ∈ Icc (-T) T, ‖f (F s y) - f y - s‖ₑ ≤ J y)
    {ι : Type*} [Fintype ι] (grid : ι → ℝ) (hgrid : ∀ i, grid i ∈ Icc (-T) T)
    (hcover : ∀ t ∈ Icc (-T) T, ∃ i, |t - grid i| ≤ η) :
    (∫⁻ xy in A ×ˢ A, ⨆ t : Icc (-T) T, ⨆ s : Icc (-T) T,
      ‖dist (F t.val xy.1) (F s.val xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        (t.val - s.val) * (f xy.1 - f xy.2) - (t.val - s.val) ^ 2 / 2‖ₑ ∂μ.prod μ) ≤
      ((Fintype.card ι : ℝ≥0∞) + 1) *
        (∫⁻ xy in B ×ˢ B, ⨆ t : Icc (-T) T,
          ‖dist (F t.val xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
            t.val * (f xy.1 - f xy.2) - t.val ^ 2 / 2‖ₑ ∂μ.prod μ) +
      ENNReal.ofReal T * (μ A * ∫⁻ y in A, J y ∂μ) +
      ENNReal.ofReal ((2 * R + T * Lf) * L * η) * (μ A) ^ 2 := by
  classical
  let S := Icc (-T) T
  let P := fun t (xy : α × α) => dist (F t xy.1) xy.2 ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
    t * (f xy.1 - f xy.2) - t ^ 2 / 2
  let D := (B ×ˢ B).indicator (fun xy : α × α => ⨆ t : S, ‖P t.val xy‖ₑ)
  let C := (2 * R + T * Lf) * L
  have hC : 0 ≤ C := by positivity
  have hDval (x y : α) (hx : x ∈ B) (hy : y ∈ B) :
      D (x, y) = ⨆ t : S, ‖P t.val (x, y)‖ₑ :=
    indicator_of_mem (show (x, y) ∈ B ×ˢ B from ⟨hx, hy⟩) _
  have hmodulus : ∀ x ∈ A, ∀ y ∈ A, ∀ s ∈ S, ∀ t ∈ S,
      D (x, F s y) ≤ D (x, F t y) + ENNReal.ofReal (C * |s - t|) := by
    intro x hx y hy s hs t ht
    rw [hDval _ _ (hAB hx) (himage s hs hy), hDval _ _ (hAB hx) (himage t ht hy)]
    apply iSup_le
    intro v
    have hh := abs_pythagorean_defect_le_of_second_endpoint (F v.val) f x (F s y) (F t y)
      hT (hdiam _ (himage v.val v.property hx) _ (himage s hs hy))
      (hdiam _ (himage v.val v.property hx) _ (himage t ht hy))
      (hdiam _ (hAB hx) _ (himage s hs hy)) (hdiam _ (hAB hx) _ (himage t ht hy))
      (hpotential _ (himage s hs hy) _ (himage t ht hy)) (abs_le.mpr v.property)
    have hreg : |P v.val (x, F s y)| ≤ |P v.val (x, F t y)| + C * |s - t| := by
      apply hh.trans
      apply add_le_add le_rfl
      change (2 * R + T * Lf) * dist (F s y) (F t y) ≤ C * |s - t|
      calc
        _ ≤ (2 * R + T * Lf) * (L * |s - t|) :=
          mul_le_mul_of_nonneg_left (hspeed y hy s hs t ht) (by positivity)
        _ = _ := by dsimp only [C]; ring
    have he := ENNReal.ofReal_le_ofReal hreg
    rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))] at he
    simp only [← Real.norm_eq_abs, ofReal_norm] at he
    exact he.trans (add_le_add (le_iSup (fun v : S => ‖P v.val (x, F t y)‖ₑ) v) le_rfl)
  have htransport := RicciFlow.MeasureTheory.lintegral_iSup_second_transport_le_finite_net
    hA hAB hF hmap himage hD grid hgrid hC hcover hmodulus
  have hpoint (xy : α × α) (hxy : xy ∈ A ×ˢ A) :
      (⨆ t : S, ⨆ s : S,
        ‖dist (F t.val xy.1) (F s.val xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
          (t.val - s.val) * (f xy.1 - f xy.2) - (t.val - s.val) ^ 2 / 2‖ₑ) ≤
      (⨆ s : S, D (xy.1, F s.val xy.2)) + D (xy.2, xy.1) + ENNReal.ofReal T * J xy.2 := by
    apply iSup_le
    intro t
    apply iSup_le
    intro s
    have hh := ENNReal.ofReal_le_ofReal
      (abs_cross_time_pythagorean_defect_le F f t.val s.val xy.1 xy.2)
    rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _)] at hh
    simp only [← Real.norm_eq_abs, ofReal_norm] at hh
    apply hh.trans
    apply add_le_add
    · apply add_le_add
      · apply le_trans ?_ (le_iSup (fun s : S => D (xy.1, F s.val xy.2)) s)
        rw [hDval _ _ (hAB hxy.1) (himage s.val s.property hxy.2)]
        exact le_iSup (fun t : S => ‖P t.val (xy.1, F s.val xy.2)‖ₑ) t
      · rw [hDval _ _ (hAB hxy.2) (hAB hxy.1)]
        exact le_iSup (fun s : S => ‖P s.val (xy.2, xy.1)‖ₑ) s
    · apply mul_le_mul' _ (hcoord xy.2 hxy.2 s.val s.property)
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr t.property)
  have hDrev : Measurable (fun xy : α × α => D (xy.2, xy.1)) := hD.comp measurable_swap
  have hreverse : (∫⁻ xy in A ×ˢ A, D (xy.2, xy.1) ∂μ.prod μ) ≤
      ∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ := by
    have he : MeasurableEmbedding (Prod.swap : α × α → α × α) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    apply RicciFlow.MeasureTheory.setLIntegral_comp_le_of_map_restrict_eq he
    · rw [Measure.prod_swap]
    · intro xy hxy
      exact ⟨hAB hxy.2, hAB hxy.1⟩
  have hJprod : (∫⁻ xy in A ×ˢ A, J xy.2 ∂μ.prod μ) = μ A * ∫⁻ y in A, J y ∂μ := by
    have hm : Measurable (fun xy : α × α => J xy.2) := hJ.comp measurable_snd
    rw [setLIntegral_prod _ hm.aemeasurable]
    dsimp only [Prod.snd]
    rw [setLIntegral_const, mul_comm]
  have hDeq : (∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ) =
      ∫⁻ xy in B ×ˢ B, ⨆ t : S, ‖P t.val xy‖ₑ ∂μ.prod μ :=
    setLIntegral_congr_fun (hB.prod hB) (fun xy hxy => indicator_of_mem hxy _)
  calc
    _ ≤ ∫⁻ xy in A ×ˢ A,
        (⨆ s : S, D (xy.1, F s.val xy.2)) + D (xy.2, xy.1) +
          ENNReal.ofReal T * J xy.2 ∂μ.prod μ := setLIntegral_mono' (hA.prod hA) hpoint
    _ = ((∫⁻ xy in A ×ˢ A, ⨆ s : S, D (xy.1, F s.val xy.2) ∂μ.prod μ) +
        ∫⁻ xy in A ×ˢ A, D (xy.2, xy.1) ∂μ.prod μ) +
          ENNReal.ofReal T * (μ A * ∫⁻ y in A, J y ∂μ) := by
      have hm : Measurable (fun xy : α × α => ENNReal.ofReal T * J xy.2) :=
        measurable_const.mul (hJ.comp measurable_snd)
      rw [lintegral_add_right _ hm, lintegral_add_right _ hDrev,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJprod]
    _ ≤ (((Fintype.card ι : ℝ≥0∞) * (∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ) +
        ENNReal.ofReal (C * η) * (μ A) ^ 2) +
        ∫⁻ xy in B ×ˢ B, D xy ∂μ.prod μ) +
          ENNReal.ofReal T * (μ A * ∫⁻ y in A, J y ∂μ) :=
      add_le_add (add_le_add htransport hreverse) le_rfl
    _ = _ := by rw [hDeq]; dsimp only [C, P, S]; ring
end RicciFlow.Geometry
