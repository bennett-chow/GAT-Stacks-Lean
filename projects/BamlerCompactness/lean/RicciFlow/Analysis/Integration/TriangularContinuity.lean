/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.TriangularDerivative
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Slope
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuity and the initial derivative of an actual time potential

Joint continuity on the closed time triangle suffices. A continuous extension
used solely inside the proof clamps both variables into that triangle. The
initial derivative comes from a shrinking interval, with no time derivative
of the original integrand assumed at or away from the diagonal.

## Continuity and initial differentiation of actual triangular integrals

Only joint continuity on the closed time triangle is required. Rescaling the
actual integral to a fixed unit interval proves continuity and the genuine
initial one-sided derivative, without differentiating the input family.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace DifferentialGeometry.Analysis.Integration
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem exists_continuous_triangle_extension
    {H : ℝ → ℝ → Y} {a b : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ∃ F : ℝ → ℝ → Y, Continuous (Function.uncurry F) ∧
      ∀ u r, a ≤ r → r ≤ u → u ≤ b → F u r = H u r := by
  let c : ℝ → ℝ := fun u => (projIcc a b hab u).val
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let p : ℝ × ℝ → ℝ × ℝ := fun z => (c z.1, min (c z.2) (c z.1))
  have hp : Continuous p := (hc.comp continuous_fst).prodMk
    ((hc.comp continuous_snd).min (hc.comp continuous_fst))
  have hmap (z : ℝ × ℝ) : p z ∈ {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b} :=
    ⟨le_min (projIcc a b hab z.2).property.1 (projIcc a b hab z.1).property.1,
      min_le_right _ _, (projIcc a b hab z.1).property.2⟩
  refine ⟨fun u r => H (p (u, r)).1 (p (u, r)).2, ?_, ?_⟩
  · exact continuousOn_univ.mp (hH.comp hp.continuousOn (fun z _ => hmap z))
  · intro u r har hru hub
    have hur : u ∈ Icc a b := ⟨har.trans hru, hub⟩
    have hrr : r ∈ Icc a b := ⟨har, hru.trans hub⟩
    simp only [p, c, projIcc_of_mem hab hur, projIcc_of_mem hab hrr, min_eq_left hru]

private theorem hasDerivAt_diagonal_intervalIntegral
    {F : ℝ → ℝ → Y} (hF : Continuous (Function.uncurry F)) (a : ℝ) :
    HasDerivAt (fun u => ∫ r in a..u, F u r) (F a a) a := by
  let G : ℝ → Y := fun u => ∫ v in (0 : ℝ)..1, F u ((u - a) * v + a)
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u v => F u ((u - a) * v + a)) (μ := volume)
    (hF.comp (continuous_fst.prodMk
      (((continuous_fst.sub continuous_const).mul continuous_snd).add continuous_const))) 0 1
  have hGa : G a = F a a := by simp [G]
  have heq (u : ℝ) : (∫ r in a..u, F u r) = (u - a) • G u := by
    dsimp only [G]
    rw [intervalIntegral.smul_integral_comp_mul_add]
    simp
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hevent : slope (fun u => ∫ r in a..u, F u r) a =ᶠ[𝓝[≠] a] G := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hua : u - a ≠ 0 := sub_ne_zero.mpr hu
    simp only [slope_def_module, heq, sub_self, zero_smul, sub_zero, inv_smul_smul₀ hua]
  rw [← hGa]
  exact (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hevent.symm

omit [CompleteSpace Y] in
/-- The actual pointwise time integral is continuous on the whole closed time
interval when its applied integrand is jointly continuous on the time triangle. -/
theorem continuousOn_triangular_integral
    {H : ℝ → ℝ → Y} {a b : ℝ} (hab : a ≤ b)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun u => ∫ r in a..u, H u r) (Icc a b) := by
  obtain ⟨F, hF, heq⟩ := exists_continuous_triangle_extension hab hH
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) hF
    (continuous_id : Continuous (fun u : ℝ => u)) (a₀ := a)
  apply hc.continuousOn.congr
  intro u hu
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc a u := by simpa only [uIcc_of_le hu.1] using hr
  exact (heq u r hr'.1 hr'.2 hu.2).symm

/-- The initial right derivative of the actual potential is exactly its
integrand's diagonal value. No derivative of the integrand is required. The
strict interval hypothesis makes this a genuine one-sided derivative. -/
theorem triangular_integral_hasDerivWithinAt_left
    {H : ℝ → ℝ → Y} {a b : ℝ} (hab : a < b)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    HasDerivWithinAt (fun u => ∫ r in a..u, H u r) (H a a) (Icc a b) a := by
  obtain ⟨F, hF, heq⟩ := exists_continuous_triangle_extension hab.le hH
  have hd := (hasDerivAt_diagonal_intervalIntegral hF a).hasDerivWithinAt
    (s := Icc a b)
  rw [heq a a le_rfl le_rfl hab.le] at hd
  apply hd.congr
  · intro u hu
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc a u := by simpa only [uIcc_of_le hu.1] using hr
    exact (heq u r hr'.1 hr'.2 hu.2).symm
  · simp only [intervalIntegral.integral_same]

end DifferentialGeometry.Analysis.Integration

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RicciFlow.Analysis.Integration
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

omit [CompleteSpace F] in
/-- The actual oriented integral equals its affine unit-interval rescaling,
including coinciding and reversed endpoints. -/
theorem intervalIntegral_eq_unit_average (f : ℝ → F) (a b : ℝ) :
    (∫ t in a..b, f t) =
      (b - a) • ∫ r : Icc (0 : ℝ) 1, f ((b - a) * r.val + a) := by
  rw [integral_subtype measurableSet_Icc (fun r : ℝ => f ((b - a) * r + a)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp

omit [CompleteSpace F] in
/-- Rescaling a continuous triangular integrand gives a continuous unit average
on the original closed interval. -/
theorem continuousOn_triangular_unit_average {a b : ℝ} (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun t => ∫ r : Icc (0 : ℝ) 1, H t ((t - a) * r.val + a)) (Icc a b) := by
  apply continuousOn_integral_of_compact_support isCompact_univ
  · apply hH.comp
      ((continuousOn_fst).prodMk
        (((continuousOn_fst.sub continuousOn_const).mul
          (continuous_subtype_val.comp continuous_snd).continuousOn).add continuousOn_const))
    intro p hp
    have hr := p.2.property
    dsimp only [Function.comp_def, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    refine ⟨?_, ?_, hp.1.2⟩ <;> nlinarith [hp.1.1, hr.1, hr.2]
  · intro _ r _ hr
    exact (hr (mem_univ r)).elim

omit [CompleteSpace F] in
/-- The actual triangular integral is continuous on the closed time interval,
including both endpoints. -/
theorem continuousOn_triangular_integral {a b : ℝ} (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun t => ∫ r in a..t, H t r) (Icc a b) := by
  have hgap : ContinuousOn (fun t : ℝ => t - a) (Icc a b) :=
    continuousOn_id.sub (continuousOn_const (c := a))
  have h := hgap.smul (continuousOn_triangular_unit_average H hH)
  apply h.congr
  intro t _
  exact intervalIntegral_eq_unit_average (H t) a t

/-- The unit average at the initial endpoint is the actual diagonal value. -/
theorem triangular_unit_average_initial (H : ℝ → ℝ → F) (a : ℝ) :
    (∫ r : Icc (0 : ℝ) 1, H a ((a - a) * r.val + a)) = H a a := by
  simp only [sub_self, zero_mul, zero_add, integral_const]
  have hm : (volume : Measure (Icc (0 : ℝ) 1)).real univ = 1 := by
    rw [Measure.real, MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    simp
  rw [hm, one_smul]

/-- Joint continuity alone gives the genuine right initial derivative of the
actual triangular integral, with the positive diagonal endpoint term. -/
theorem hasDerivWithinAt_triangular_integral_initial {a b : ℝ} (hab : a < b)
    (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    HasDerivWithinAt (fun t => ∫ r in a..t, H t r) (H a a) (Ici a) a := by
  let A (t : ℝ) := ∫ r : Icc (0 : ℝ) 1, H t ((t - a) * r.val + a)
  have hc := continuousOn_triangular_unit_average H hH a ⟨le_rfl, hab.le⟩
  have hA : Tendsto A (𝓝[>] a) (𝓝 (H a a)) := by
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab,
      triangular_unit_average_initial H a] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici a \ {a} = Ioi a := by ext x; simp
  rw [hset]
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope, intervalIntegral.integral_same, vsub_eq_sub, sub_zero,
    intervalIntegral_eq_unit_average (H t) a t]
  exact (inv_smul_smul₀ (sub_ne_zero.mpr (ne_of_gt ht)) (A t)).symm

end RicciFlow.Analysis.Integration

end
