/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopePointwise

/-!
# Order structure of the actual relaxed slopes

The relaxed-slope relation is upward closed in the almost-everywhere L2 order.
On proper metric Borel spaces, the relaxed slopes of a finite-energy class
are exactly the L2 classes above its canonical pointwise minimal slope.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem IsRelaxedSlope.mono {μ : Measure X} {u G H : Lp ℝ 2 μ}
    (hG : IsRelaxedSlope μ u G) (hGH : G ≤ H) : IsRelaxedSlope μ u H := by
  let D := H - G
  have hD : 0 ≤ D := sub_nonneg.mpr hGH
  let T (p : Lp ℝ 2 μ × Lp ℝ 2 μ) := (p.1, p.2 + D)
  have hc : Continuous T := continuous_fst.prodMk (continuous_snd.add_const D)
  have hs := (isClosed_relaxedSlopePairs μ).preimage hc
  have hh := closure_minimal (s := boundedLipschitzSlopePairs μ)
    (t := {p | IsRelaxedSlope μ (T p).1 (T p).2}) (fun p hp => ?_) hs hG
  · change IsRelaxedSlope μ u (G + D) at hh
    have he : G + D = H := by dsimp only [D]; abel
    rwa [he] at hh
  · obtain ⟨f, L, hL, hf, he, hF⟩ := hp
    apply subset_closure
    refine ⟨f, L, hL, hf, he, ?_⟩
    filter_upwards [hF, (Lp.coeFn_nonneg D).mpr hD, Lp.coeFn_add p.2 D] with x hx hd ha
    change (asymptoticLipschitz f x).toReal ≤ (p.2 + D) x
    rw [ha, Pi.add_apply]
    exact hx.trans (le_add_of_nonneg_right hd)

theorem isRelaxedSlope_of_lipschitz {μ : Measure X}
    (f : X →ᵇ ℝ) {K : ℝ≥0} (hK : LipschitzWith K f) (hf : MemLp f 2 μ)
    {G : Lp ℝ 2 μ} (hG : ∀ᵐ x ∂μ, (asymptoticLipschitz f x).toReal ≤ G x) :
    IsRelaxedSlope μ (hf.toLp f) G :=
  subset_closure ⟨f, K, hK, hf, rfl, hG⟩

end MeasureTheory

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem isRelaxedSlope_iff_minimalRelaxedSlope_le {μ : Measure X}
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) (G : Lp ℝ 2 μ) :
    IsRelaxedSlope μ u G ↔ minimalRelaxedSlope u hu ≤ G :=
  ⟨minimalRelaxedSlope_le u hu, (minimalRelaxedSlope_spec u hu).1.mono⟩

end MeasureTheory
