/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import RicciFlow.Analysis.Elliptic.LocalVolumeEquation

/-! # Computing the local logarithm from two coordinate volumes

The two densities use one coordinate measure, which may include
a constant normalizing factor. Only a neighborhood of the center
is needed, even when the determinant vanishes outside that chart.
-/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace E] [MeasurableSpace E] [Zero E]

/-- The measures of a patch in one parametrization. The coordinate
map may be extended by a cutoff. It inverts the parametrization only
near zero and almost everywhere for the coordinate volume. -/
def HasCommonVolumeChart (μ ν : Measure X) (χ : E → X) (ℓ d : E → ℝ) : Prop :=
  ∃ (O : Set X) (V : Measure E) (z : X → E),
    IsOpen O ∧ χ 0 ∈ O ∧ Continuous χ ∧ Continuous z ∧ Continuous ℓ ∧
    (∀ᶠ v in 𝓝 0, z (χ v) = v) ∧ (∀ᵐ v ∂V, z (χ v) = v) ∧
    μ.restrict O = (V.withDensity (fun v => ENNReal.ofReal (Real.exp (ℓ v)))).map χ ∧
    ν.restrict O = (V.withDensity (fun v => ENNReal.ofReal (d v))).map χ

variable [BorelSpace X] [BorelSpace E] {μ ν : Measure X} {χ : E → X} {ℓ d : E → ℝ}

/-- The log volume relative to μ pulls back to log d minus ℓ.
Only positivity at the center is used for this local conclusion. -/
theorem HasCommonVolumeChart.log_density (data : HasCommonVolumeChart μ ν χ ℓ d)
    (cd : Continuous d) (pos : 0 < d 0) :
    ∃ (U : Set X) (r : X → ℝ), IsOpen U ∧ χ 0 ∈ U ∧ HasLogDensityOn ν μ U r ∧
      ∀ᶠ v in 𝓝 0, Real.log (d v) = r (χ v) + ℓ v := by
  obtain ⟨O, V, z, ho, mem, cc, cz, cl, loc, ae, m, n⟩ := data
  let R := fun x => d (z x) / Real.exp (ℓ (z x))
  have cr : Continuous R := (cd.comp cz).div
    (Real.continuous_exp.comp (cl.comp cz)) (fun _ => (Real.exp_pos _).ne')
  have eq : ν.restrict O = (μ.restrict O).withDensity (fun x => ENNReal.ofReal (R x)) := by
    rw [m, n]
    apply weighted_ratio_map cc.measurable cl.measurable.exp cr.measurable
      (Eventually.of_forall fun _ => Real.exp_pos _)
    filter_upwards [ae] with v hv
    simp only [R, hv]
  let a := d 0 / 2
  have ha : 0 < a := half_pos pos
  have low : a < d (z (χ 0)) := by rw [loc.self_of_nhds]; exact half_lt_self pos
  let r := fun x => Real.log (max a (d (z x))) - ℓ (z x)
  have cont : Continuous r := ((continuous_const.max (cd.comp cz)).log
    (fun x => (ha.trans_le (le_max_left _ _)).ne')).sub (cl.comp cz)
  refine ⟨O ∩ {x | a < d (z x)}, r,
    ho.inter (isOpen_lt continuous_const (cd.comp cz)), ⟨mem, low⟩, ⟨cont, ?_⟩, ?_⟩
  · intro S sub hs
    have so : S ⊆ O := sub.trans inter_subset_left
    have restrict (W : Measure X) : W.restrict O S = W S := by
      rw [Measure.restrict_apply hs.measurableSet, inter_eq_self_of_subset_left so]
    rw [← restrict ν, eq, ← restrict_withDensity ho.measurableSet, restrict,
      withDensity_apply _ hs.measurableSet, withDensity_apply _ hs.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    have h : a < d (z x) := (sub hx).2
    simp only [R, r, max_eq_right h.le, Real.exp_sub, Real.exp_log (ha.trans h)]
  filter_upwards [loc, cd.continuousAt.eventually (lt_mem_nhds (half_lt_self pos))] with v hv hv'
  simp only [r, hv, max_eq_right (show a ≤ d v from le_of_lt hv'), sub_add_cancel]

end MeasureTheory
