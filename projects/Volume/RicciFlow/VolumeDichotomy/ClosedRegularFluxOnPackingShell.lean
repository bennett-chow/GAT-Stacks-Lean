/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeFromSlicePacking
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Ordinary flux controlled by the original spacetime packing

The locus on which the continuous flux is nonzero is open and contained
in the specified shell. This allows the original packing bound to control
the integral even for a shell with positive boundary measure.
-/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy

universe u

attribute [local instance] borelOf

variable {J : Set ℝ} {F : MetricFlow.{u} J} (hI : J.OrdConnected) (hIn : J.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
  {t : ℝ} {n : ℕ}

/-- Only the actual nonzero set of the integrand must lie in the shell. -/
theorem closedRegularSlice_continuous_flux_le_packing
    (f : SliceManifold F t n → ℝ) (hf : Continuous f)
    {S : Set F.regularPart} (hS : SliceManifold.val '' support f ⊆ S)
    {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (bound : ∀ x ∈ support f, |f x| ≤ C)
    (packing : (F.regularPartSpacetime hI hIn hcompat).sliceVolume t S ≤ ENNReal.ofReal V) :
    letI := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
    let μ := riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ C * V := by
  let _ := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  let : BorelSpace (SliceManifold F t n) := borelSpace_borelOf _
  let μ := riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
  have hv : μ (support f) ≤ ENNReal.ofReal V :=
    (closedRegularSlice_metricVolume_le_packing hI hIn hcompat hf.isOpen_support).trans
      (((F.regularPartSpacetime hI hIn hcompat).sliceVolume_mono hS).trans packing)
  have hfin := hv.trans_lt ENNReal.ofReal_lt_top
  have point (x) (hx : x ∈ support f) : ‖f x‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using bound x hx
  refine ⟨(integrableOn_iff_integrable_of_support_subset (Subset.rfl : support f ⊆ support f)).mp
    (Measure.integrableOn_of_bounded hfin.ne hf.aestronglyMeasurable
      ((ae_restrict_iff' hf.isOpen_support.measurableSet).2 (ae_of_all _ point))), ?_⟩
  rw [← MeasureTheory.setIntegral_support (F := f), ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hfin point).trans
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
    (ENNReal.toReal_ofReal hV)) hC

/-- The cutoff flux uses the ordinary packing cost of its original radius
shell. The cutoff takes values in `[0,1]`, so its derivative vanishes at
both endpoints even where the radius is discontinuous. -/
theorem closedRegularSlice_weighted_cutoff_flux_le_packing
    (y χ w : SliceManifold F t n → ℝ) (hy : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ y)
    (hχ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ) (hw : Continuous w) (range : ∀ x, χ x ∈ Icc 0 1)
    (R : SliceManifold F t n → ℝ≥0∞) (r : ℝ≥0∞)
    (low : ∀ x, R x ≤ r → χ x = 0) (high : ∀ x, 2 * r ≤ R x → χ x = 1)
    {K : Set (SliceManifold F t n)} (localize : support (fun x => w x * χ x) ⊆ K)
    (S : Set F.regularPart) (shell : SliceManifold.val '' (K ∩ {x | r < R x ∧ R x < 2 * r}) ⊆ S)
    {B D V : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hV : 0 ≤ V) (height : ∀ x ∈ K, |w x| ≤ B)
    (packing : (F.regularPartSpacetime hI hIn hcompat).sliceVolume t S ≤ ENNReal.ofReal V) :
    letI := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
    let g := SliceManifold.metric F t n
    let μ := riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) g
    let f := fun x => w x * g.inner x (gradientFun g χ x) (gradientFun g y x)
    (∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1) →
    (∀ x, Real.sqrt (normGradSqFun g χ x) ≤ D) →
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ (B * D) * V := by
  let _ := SliceManifold.sigmaCompactSpace (F := F) (t := t) (n := n) hI hIn
  intro g μ f unit grad
  have active (x) (hx : x ∈ support f) : x ∈ K ∧ r < R x ∧ R x < 2 * r := by
    have val : w x ≠ 0 := fun hw0 => hx (by simp [f, hw0])
    have moving : gradientFun g χ x ≠ 0 := fun he => hx (by
      change w x * g.inner x (gradientFun g χ x) (gradientFun g y x) = 0
      rw [he, map_zero]
      simp)
    have pos : χ x ≠ 0 := fun h => moving (gradientFun_eq_zero_of_isLocalMin g
      (Eventually.of_forall fun z => by rw [h]; exact (range z).1)
      (hχ.mdifferentiable (by decide) x))
    have lt : χ x ≠ 1 := fun h => moving (gradientFun_eq_zero_of_isLocalMax g
      (Eventually.of_forall fun z => by rw [h]; exact (range z).2)
      (hχ.mdifferentiable (by decide) x))
    exact ⟨localize (mul_ne_zero val pos), lt_of_not_ge (fun hh => pos (low x hh)),
      lt_of_not_ge (fun hh => lt (high x hh))⟩
  have cont : Continuous f := hw.mul (WithBoundary.continuous_g_inner_gradFun_gradFun g hχ hy)
  apply closedRegularSlice_continuous_flux_le_packing hI hIn hcompat f cont
    ((image_mono (fun x hx => active x hx)).trans shell) (mul_nonneg hB hD) hV _ packing
  intro x hx
  have bound := g.abs_metric_inner_le_sqrt_metric_quadratic x
    (gradientFun g χ x) (gradientFun g y x)
  rw [unit, Real.sqrt_one, mul_one] at bound
  exact (abs_mul _ _).trans_le (mul_le_mul (height x (active x hx).1) (bound.trans (grad x))
    (abs_nonneg _) hB)

end RicciFlow.VolumeDichotomy
