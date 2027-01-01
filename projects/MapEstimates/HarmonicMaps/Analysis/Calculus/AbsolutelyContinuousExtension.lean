/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Constant extension of actual AC curves and fixed derivatives

Constant padding retains local AC, global derivative Lp and local value Lp.
The ordinary chain rule identifies the derivative of an AC curve fixed by a C1 map.
No global value Lp assertion is made for nonzero constant tails.
-/

section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

section Metric

variable {F : Type*} [PseudoMetricSpace F] {u : ℝ → F} {a b : ℝ}

/-- Constant padding by the actual interval projection preserves absolute
continuity on every finite interval. -/
theorem AbsolutelyContinuousOnInterval.iccExtend
    (hu : AbsolutelyContinuousOnInterval u a b) (hab : a ≤ b) (c d : ℝ) :
    AbsolutelyContinuousOnInterval
      (IccExtend hab (fun x : Icc a b => u x)) c d := by
  have hLip : LipschitzWith 1 (fun x : ℝ => (projIcc a b hab x : ℝ)) := by
    simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.subtype_val (Icc a b)).comp (LipschitzWith.projIcc hab)
  have hmono : Monotone (fun x : ℝ => (projIcc a b hab x : ℝ)) :=
    fun _ _ hxy => monotone_projIcc hab hxy
  have hmap : MapsTo (fun x : ℝ => (projIcc a b hab x : ℝ))
      (uIcc c d) (uIcc a b) := by
    intro x _
    simpa only [uIcc_of_le hab] using (projIcc a b hab x).property
  exact hu.comp_monotone_lipschitzOn hLip.lipschitzOnWith (hmono.monotoneOn (uIcc c d)) hmap

end Metric

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : ℝ → F} {a b : ℝ}

/-- Away from the two endpoints, constant padding retains the actual derivative
inside the interval and has derivative zero outside. No differentiability
assumption on the original map is needed for this almost-everywhere identity. -/
theorem Set.deriv_IccExtend_restrict_ae (hab : a ≤ b) (u : ℝ → F) :
    deriv (IccExtend hab (fun x : Icc a b => u x)) =ᵐ[volume]
      (Ioo a b).indicator (deriv u) := by
  filter_upwards [(volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b]
    with x hxa hxb
  by_cases hx : x ∈ Ioo a b
  · have heq : IccExtend hab (fun y : Icc a b => u y) =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact IccExtend_of_mem hab (fun z : Icc a b => u z)
        (Ioo_subset_Icc_self hy)
    rw [indicator_of_mem hx]
    exact heq.deriv_eq
  · rw [indicator_of_notMem hx]
    rcases le_total x a with hleft | hright
    · have hxa' : x < a := lt_of_le_of_ne hleft hxa
      have heq : IccExtend hab (fun y : Icc a b => u y) =ᶠ[𝓝 x]
          (fun _ : ℝ => u a) := by
        filter_upwards [isOpen_Iio.mem_nhds hxa'] with y hy
        exact IccExtend_of_le_left hab (fun z : Icc a b => u z) hy.le
      exact heq.deriv_eq.trans (deriv_const x (u a))
    · have hax : a < x := lt_of_le_of_ne hright hxa.symm
      have hbx : b ≤ x := not_lt.mp (fun hxb' => hx ⟨hax, hxb'⟩)
      have hbx' : b < x := lt_of_le_of_ne hbx hxb.symm
      have heq : IccExtend hab (fun y : Icc a b => u y) =ᶠ[𝓝 x]
          (fun _ : ℝ => u b) := by
        filter_upwards [isOpen_Ioi.mem_nhds hbx'] with y hy
        exact IccExtend_of_right_le hab (fun z : Icc a b => u z) hy.le
      exact heq.deriv_eq.trans (deriv_const x (u b))

/-- An actual Lp derivative on the original closed interval becomes a global
Lp derivative of the same constant extension, for every exponent. -/
theorem MeasureTheory.MemLp.deriv_iccExtend {p : ℝ≥0∞}
    (hdu : MemLp (deriv u) p (volume.restrict (Icc a b))) (hab : a ≤ b) :
    MemLp (deriv (IccExtend hab (fun x : Icc a b => u x))) p volume := by
  have hi : MemLp ((Ioo a b).indicator (deriv u)) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).2
      (hdu.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Icc_self))
  exact (memLp_congr_ae (Set.deriv_IccExtend_restrict_ae hab u)).2 hi

omit [NormedSpace ℝ F] in
/-- The values of the constant extension belong to every Lp space on each
bounded interval. This does not assert global integrability of the values. -/
theorem AbsolutelyContinuousOnInterval.memLp_iccExtend
    (hu : AbsolutelyContinuousOnInterval u a b) (hab : a ≤ b)
    (p : ℝ≥0∞) (c d : ℝ) :
    MemLp (IccExtend hab (fun x : Icc a b => u x)) p
      (volume.restrict (Icc c d)) := by
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab] using hu.continuousOn
  have hext : Continuous (IccExtend hab (fun x : Icc a b => u x)) :=
    continuous_IccExtend_iff.mpr huc.domRestrict
  exact hext.continuousOn.memLp_restrict_compact isCompact_Icc p

end Normed

end
end

section
noncomputable section
open Filter Function MeasureTheory Set
open scoped Topology ContDiff ENNReal

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inside the original interval, actual constant padding and the original
map have the same derivative, without any differentiability assumption. -/
theorem Set.deriv_IccExtend_of_mem_Ioo {a b s : ℝ} (hab : a ≤ b)
    (u : ℝ → F) (hs : s ∈ Ioo a b) :
    deriv (IccExtend hab (fun y : Icc a b => u y)) s = deriv u s := by
  have heq : IccExtend hab (fun y : Icc a b => u y) =ᶠ[𝓝 s] u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    exact IccExtend_of_mem hab (fun z : Icc a b => u z) (Ioo_subset_Icc_self hy)
  exact heq.deriv_eq

variable [FiniteDimensional ℝ F]

/-- The derivative of an actual AC curve is fixed by the differential of a
C1 map that fixes the actual curve on its interval. This is obtained from
the ordinary chain rule and neighborhood equality on the interval interior. -/
theorem AbsolutelyContinuousOnInterval.ae_deriv_fixed_by_fderiv
    {u : ℝ → F} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hab : a ≤ b) {O : Set F} (hO : IsOpen O) {R : F → F}
    (hR : ContDiffOn ℝ 1 R O) (hmem : ∀ s ∈ Icc a b, u s ∈ O)
    (hfix : ∀ s ∈ Icc a b, R (u s) = u s) :
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      DifferentiableAt ℝ u s ∧ fderiv ℝ R (u s) (deriv u s) = deriv u s := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc]
    with s hs hsi
  have hdiff : DifferentiableAt ℝ u s := hs (by
    simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self hsi)
  have hRD : DifferentiableAt ℝ R (u s) :=
    (hR.contDiffAt (hO.mem_nhds (hmem s (Ioo_subset_Icc_self hsi)))).differentiableAt
      one_ne_zero
  have heq : R ∘ u =ᶠ[𝓝 s] u := by
    filter_upwards [isOpen_Ioo.mem_nhds hsi] with t ht
    exact hfix t (Ioo_subset_Icc_self ht)
  refine ⟨hdiff, ?_⟩
  exact (hRD.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv.symm.trans heq.deriv_eq

end Normed

end
end
