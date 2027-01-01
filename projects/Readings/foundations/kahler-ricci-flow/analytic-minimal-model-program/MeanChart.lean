/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ShiftedMean
import RicciFlow.Analysis.Elliptic.MeanAverage
import RicciFlow.Analysis.Elliptic.MeanKernel

/-! # Local smoothing with the same positive margin at every accuracy -/

open Filter MeasureTheory Set Metric Topology
open scoped ContDiff

namespace Real

variable {Y E I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [NormedAddCommGroup E]

/-- The closure of the small open patch lies in the regular part.
The larger region L has a closed coordinate image on which both
primitives are available. Shifts of the test disks are allowed there. -/
structure IsMeanChart (D : I → LeviMean Y) (O U L : Set Y)
    (z : Y → E) (T : Y → E → Y) (a b : Y → ℝ) : Prop where
  interior : IsOpen O
  compact : IsCompact (closure O)
  regular : closure O ⊆ U
  larger : ∀ x ∈ closure O, L ∈ 𝓝 x
  coord : IsClosedEmbedding (fun y : L => z y)
  shift : ∀ x ∈ closure O, Tendsto (fun p : Y × E => T p.1 p.2) (𝓝 (x, 0)) (𝓝 x)
  disks : HasTranslatedTests D T z O L
  cont₁ : ContinuousOn a L
  cont₂ : ContinuousOn b L
  primitive : ∀ i, (D i).carrier ⊆ L → (D i).Represents a b

namespace IsMeanChart

variable {D : I → LeviMean Y} {O U L : Set Y} {z : Y → E}
  {T : Y → E → Y} {a b u : Y → ℝ} {c r : ℝ}

/-- The larger chart contains the closure of the smaller patch. -/
theorem subset (h : IsMeanChart D O U L z T a b) : closure O ⊆ L :=
  fun x hx => mem_of_mem_nhds (h.larger x hx)

/-- Coordinates are continuous on the larger chart. -/
theorem continuous (h : IsMeanChart D O U L z T a b) : ContinuousOn z L :=
  continuousOn_iff_continuous_domRestrict.mpr h.coord.continuous

variable [T2Space Y] [OpensMeasurableSpace Y] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- A convolution of the lifted potential, returned to the original
background, still satisfies the strict mean bounds. -/
theorem convolve (h : IsMeanChart D O U L z T a b) (hu : Continuous u)
    {F w : E → ℝ} (cf : Continuous F) (rep : ∀ y ∈ L, F (z y) = u y + a y - c * b y)
    (cw : Continuous w) (kw : HasCompactSupport w) (hw : ∀ t, 0 ≤ w t)
    (small : Function.support w ⊆ ball 0 r)
    (smooth : ContDiff ℝ ∞ (fun x => ∫ t, w t * F (x - t) ∂ν))
    {x : Y} (hx : x ∈ O) (margin : HasTranslationMargin D T L u c r x) :
    HasMeanBoundAt D c x (fun y => (∫ t, w t * F (z y - t) ∂ν) - a y + c * b y) := by
  obtain ⟨V, hv, sub, tests⟩ := h.disks.local_lift h.primitive hu.continuousOn
    h.cont₁ h.cont₂ rep (h.interior.mem_nhds hx) margin
  have outer := sub.trans (subset_closure.trans h.subset)
  have g : ContinuousOn (fun y => ∫ t, w t * F (z y - t) ∂ν) L :=
    smooth.continuous.comp_continuousOn h.continuous
  refine ⟨V, hv, ((g.sub h.cont₁).add (continuousOn_const.mul h.cont₂)).mono outer,
    fun i hi => ?_⟩
  have big := hi.trans outer
  exact (h.primitive i big).of_lift (g.mono big) (h.cont₁.mono big) (h.cont₂.mono big)
    ((D i).translated_average cw kw hw (h.continuous.mono big) cf
      fun t ht => tests i hi t (small ht))

end IsMeanChart

end Real
