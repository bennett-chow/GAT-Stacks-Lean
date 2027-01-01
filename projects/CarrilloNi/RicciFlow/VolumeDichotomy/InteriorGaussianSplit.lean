/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitRealization

/-! # Restricting an open-past splitting to the past of an interior point

Bamler III, Theorem 15.50, produces the global metric-flow product strictly
before the terminal pole. Rebasing at an interior time keeps the full slice
there. The based heat flow is restricted to its support only afterwards.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- A full metric flow in elapsed time relative to the interior time b. The
metric and the kernels are exactly the old ones, including the entire b-slice. -/
def interiorPastFlow {h : ℝ} (F : MetricFlow.{u} (Iio h)) {b : ℝ} (hb : b < h) :
    MetricFlow.{u} (Iic (0 : ℝ)) := by
  let τ (s : Iic (0 : ℝ)) : Iio h := ⟨b+s,by change b+(s:ℝ) < h; linarith [show (s:ℝ) ≤ 0 from s.2]⟩
  have hm : StrictMono τ := by
    intro s t he
    exact add_lt_add_right (show (s:ℝ) < t from he) b
  exact {
    Slice := fun t => F.Slice (τ t)
    metric := fun t => F.metric (τ t)
    complete := fun t => F.complete (τ t)
    separable := fun t => F.separable (τ t)
    measurableSpace := fun t => F.measurableSpace (τ t)
    borelSpace := fun t => F.borelSpace (τ t)
    kernel := fun s t hst => F.kernel (τ s) (τ t) (hm.monotone hst)
    markov := fun _ _ _ => F.markov _ _ _
    kernel_refl := fun t => F.kernel_refl (τ t)
    kernel_comp := fun _ _ _ _ _ => F.kernel_comp _ _ _ _ _
    gaussian_regularization := fun s t hst T u hu hr hinit => by
      have hr := F.gaussian_regularization (τ s) (τ t) (hm hst) T u hu hr hinit
      simpa only [τ, add_sub_add_left_eq_sub] using hr }

/-- Translation preserves the stated concentration constant of the actual flow. -/
theorem interiorPastFlow_concentrated {h : ℝ} (F : MetricFlow.{u} (Iio h))
    {H : ℝ≥0} (hF : F.IsHConcentrated H) {b : ℝ} (hb : b < h) :
    (interiorPastFlow F hb).IsHConcentrated H := by
  intro s t hst x y
  let τ (r : Iic (0 : ℝ)) : Iio h := ⟨b+r,by change b+(r:ℝ) < h; linarith [show (r:ℝ) ≤ 0 from r.2]⟩
  have he : τ s ≤ τ t := add_le_add_right (show (s:ℝ) ≤ t from hst) b
  have hconc := hF (τ s) (τ t) he x y
  change metricVariance (F.kernel (τ s) (τ t) he x) (F.kernel (τ s) (τ t) he y) ≤
    edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t:ℝ)-s))
  rw [show ((τ t : Iio h) : ℝ) - ((τ s : Iio h) : ℝ) = (t:ℝ)-s by dsimp [τ]; abel] at hconc
  exact hconc

/-- The metric-flow product in the strict past, with Gaussian transition rows
for every pole and elapsed time, including time zero transitions. -/
structure InteriorGaussianSplit {h : ℝ} (P : MetricFlow.{u} (Iio h)) where
  factor : MetricFlow.{u} (Iio h)
  identify : ∀ t : Iio h, WithLp 2 (factor.Slice t × ℝ) ≃ᵢ P.Slice t
  kernel : ∀ s t (hst : s ≤ t) (x : factor.Slice t) (z : ℝ),
    (tangentProductProbability (factor.kernelProbability s t hst x)
      (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
        Measure (WithLp 2 (factor.Slice s × ℝ))).map (identify s) =
      P.kernel s t hst (identify t (WithLp.toLp 2 (x,z)))

/-- For each interior time this is the native full-slice splitting consumed
by tangent retention, before making either of the based pairs. -/
def InteriorGaussianSplit.atInteriorTime {h b : ℝ} {P : MetricFlow.{u} (Iio h)}
    (L : InteriorGaussianSplit P) (hb : b < h) :
    AncientGaussianSplit (interiorPastFlow P hb) := by
  let τ (r : Iic (0 : ℝ)) : Iio h := ⟨b+r,by change b+(r:ℝ) < h; linarith [show (r:ℝ) ≤ 0 from r.2]⟩
  exact {
    factor := interiorPastFlow L.factor hb
    identify := fun t => L.identify (τ t)
    kernel := fun s t hst x z => by
      have he : τ s ≤ τ t := add_le_add_right (show (s:ℝ) ≤ t from hst) b
      have hk := L.kernel (τ s) (τ t) he x z
      change (tangentProductProbability (L.factor.kernelProbability (τ s) (τ t) he x)
        (tangentGaussianProbability z (2 * Real.toNNReal ((t:ℝ)-s))) :
        Measure (WithLp 2 (L.factor.Slice (τ s) × ℝ))).map (L.identify (τ s)) =
        P.kernel (τ s) (τ t) he (L.identify (τ t) (WithLp.toLp 2 (x,z)))
      simpa only [τ, add_sub_add_left_eq_sub] using hk }

end RicciFlow.VolumeDichotomy
