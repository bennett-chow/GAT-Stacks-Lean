/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import CylinderRecords
import VolumeOfRicciFlow
import Mathlib.Analysis.Real.Sqrt

/-! # Total volume at the scalar records of the closed shrinking product -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow

namespace RicciFlow.CylinderRecords

local notation "P" => SphereTwo × CircleOne
local notation "J" => ModelWithCorners.prod (𝓡 2) (𝓡 1)

private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

/-- The real mass of the entire Riemannian product at time t. -/
def productVolume {T a : ℝ} (hT : 0 < T) (ha : 0 < a) (t : ℝ) : ℝ :=
  (riemannianVolumeMeasure J P ((closedProductFlow hT ha).base.metric t)).real univ

private theorem volume_derivative {T a t : ℝ} (hT : 0 < T) (ha : 0 < a)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (productVolume hT ha) (-((T - t)⁻¹ * productVolume hT ha t)) t := by
  have h := hasDerivAt_real_volume_of_ricci_flow (closedProductFlow hT ha)
    (closedProductFlow_isSolution hT ha) (t := t) ht
  change HasDerivAt (fun s => productVolume hT ha s) _ t
  simpa only [productVolume, closedProduct_scalar hT ha ht.2, integral_const,
    smul_eq_mul, mul_comm] using h

/-- At all interior times the total Riemannian volume is a fixed positive
constant times the remaining time. -/
theorem closedProduct_volume_profile {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo 0 T, productVolume hT ha t = C * (T - t) := by
  let V := productVolume hT ha
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => V s / (T - s)) 0 t := by
    have h := (volume_derivative hT ha ht).div ((hasDerivAt_const t T).sub (hasDerivAt_id t))
      (sub_ne_zero.mpr ht.2.ne')
    apply h.congr_deriv
    simp only [Pi.sub_apply, id_eq] at *
    field_simp [sub_ne_zero.mpr ht.2.ne']
    ring
  let u := T / 2
  have hu : u ∈ Ioo 0 T := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  let μ := riemannianVolumeMeasure J P ((closedProductFlow hT ha).base.metric u)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  let : Nonempty SphereTwo := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let : Nonempty CircleOne := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hV : 0 < V u := (measureReal_univ_pos : 0 < μ.real univ)
  refine ⟨V u / (T - u), div_pos hV (sub_pos.mpr hu.2), ?_⟩
  intro t ht
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (hd x hx).deriv) ht hu
  exact (div_eq_iff (sub_ne_zero.mpr ht.2.ne')).mp he
-- End of closedProduct_volume_profile

/-- For any fixed backward time, total scalar-rescaled volume tends to infinity
along every sequence of genuine record times approaching T. -/
theorem closedProduct_rescaled_volume_tendsto_atTop {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Ioo 0 T) (hlim : Tendsto t atTop (𝓝 T))
    (s : ℝ) (hs : s ≤ 0) :
    let Q := fun i => (T - t i)⁻¹
    Tendsto (fun i => (Real.sqrt (Q i)) ^ 3 * productVolume hT ha (t i + s / Q i)) atTop atTop := by
  dsimp only
  obtain ⟨C,hC,hV⟩ := closedProduct_volume_profile hT ha
  have hd : Tendsto (fun i => T - t i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hlim
  have hQ : Tendsto (fun i => (T - t i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hd, Filter.Eventually.of_forall (fun i => sub_pos.mpr (ht i).2)⟩)
  have hu : Tendsto (fun i => t i + s / (T - t i)⁻¹) atTop (𝓝 T) := by
    simpa only [div_inv_eq_mul, mul_zero, add_zero] using hlim.add (tendsto_const_nhds.mul hd)
  have hmul := (Real.tendsto_sqrt_atTop.comp hQ).const_mul_atTop
    (mul_pos hC (show 0 < 1 - s by linarith))
  apply hmul.congr'
  filter_upwards [hu.eventually (lt_mem_nhds hT)] with i hi
  have hpos := sub_pos.mpr (ht i).2
  have hq := inv_pos.mpr hpos
  have hr := Real.sq_sqrt hq.le
  have hbefore : t i + s / (T - t i)⁻¹ < T := by
    linarith [div_nonpos_of_nonpos_of_nonneg hs hq.le, (ht i).2]
  rw [hV _ ⟨hi,hbefore⟩, pow_succ, hr, div_inv_eq_mul]
  dsimp only [Function.comp_apply]
  field_simp [hpos.ne']
  ring
-- End of closedProduct_rescaled_volume_tendsto_atTop

end RicciFlow.CylinderRecords
