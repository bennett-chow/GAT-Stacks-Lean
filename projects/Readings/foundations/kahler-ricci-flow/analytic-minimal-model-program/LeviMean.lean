/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MaximumGerm
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Strict plurisubharmonicity tested by means

For a complex disk the measure is normalized angular measure pushed
to the boundary, and the carrier may be the whole closed disk. The
background term is the mean excess of a local potential. The scale
is the nonnegative mean excess for a reference form.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Real

/-- A centered probability test with a background correction and a
nonnegative scale. The test is available on sets containing its carrier. -/
structure LeviMean (Y : Type*) [TopologicalSpace Y] [MeasurableSpace Y] where
  /-- The point whose value is compared to the average. -/
  center : Y
  /-- A set containing the center and carrying the test measure. -/
  carrier : Set Y
  mem : center ∈ carrier
  compact : IsCompact carrier
  /-- The averaging measure, of mass one. -/
  μ : Measure Y
  prob : IsProbabilityMeasure μ
  supported : ∀ᵐ y ∂μ, y ∈ carrier
  /-- The mean excess of the background primitive. -/
  background : ℝ
  /-- The multiplier of the strictness coefficient. -/
  scale : ℝ
  nonneg : 0 ≤ scale

namespace LeviMean

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {d : LeviMean Y}
  {f g : Y → ℝ} {c a δ : ℝ}

/-- The background-corrected mean excess dominates c times the scale. -/
def Tests (d : LeviMean Y) (c : ℝ) (f : Y → ℝ) : Prop :=
  f d.center + c * d.scale ≤ (∫ y, f y ∂d.μ) + d.background

/-- A smaller coefficient gives a weaker test. -/
theorem Tests.mono (h : d.Tests c f) (ha : a ≤ c) : d.Tests a f :=
  (add_le_add_right (mul_le_mul_of_nonneg_right ha d.nonneg) _).trans h

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- Only continuity on the compact carrier is required. -/
theorem integrable (d : LeviMean Y) (hf : ContinuousOn f d.carrier) : Integrable f d.μ := by
  let _ := d.prob
  have h : IntegrableOn f d.carrier d.μ := hf.integrableOn_compact d.compact
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem d.supported] at h

/-- Jensen's inequality for the regularized maximum and a single
probability test, even if the functions are only locally continuous. -/
theorem jensen (d : LeviMean Y) (hd : 0 < δ) (hf : ContinuousOn f d.carrier)
    (hg : ContinuousOn g d.carrier) :
    smoothMax δ (∫ y, f y ∂d.μ) (∫ y, g y ∂d.μ) ≤
      ∫ y, smoothMax δ (f y) (g y) ∂d.μ := by
  let _ := d.prob
  have hmax : ContinuousOn (fun y => smoothMax δ (f y) (g y)) d.carrier :=
    (smoothMax.contDiff δ).continuous.comp_continuousOn (hf.prodMk hg)
  have fi := d.integrable hf
  have gi := d.integrable hg
  have h := (smoothMax.convexOn hd).map_integral_le
    (smoothMax.contDiff δ).continuous.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (fi.prodMk gi) (d.integrable hmax)
  rw [integral_pair fi gi] at h
  exact h

/-- Translation invariance uses the same background and the same
margin on both branches. Jensen then gives the desired mean test. -/
theorem Tests.maximum (hf : d.Tests c f) (hg : d.Tests c g) (hd : 0 < δ)
    (cf : ContinuousOn f d.carrier) (cg : ContinuousOn g d.carrier) :
    d.Tests c (fun y => smoothMax δ (f y) (g y)) := by
  unfold Tests at *
  rw [← smoothMax.add_right]
  refine ((smoothMax.monotone_left _ _) hf).trans ?_
  refine ((smoothMax.monotone_right _ _) hg).trans ?_
  rw [smoothMax.add_right]
  exact add_le_add_left (d.jensen hd cf cg) _

end LeviMean

end Real
