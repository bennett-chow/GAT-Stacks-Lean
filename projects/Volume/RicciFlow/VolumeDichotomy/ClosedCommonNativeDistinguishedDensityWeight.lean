/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceDomain
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distinguished age-squared density on the actual native characteristic -/
noncomputable section
open Set Function Filter MeasureTheory Topology TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The four-dimensional density weight and a common physical time ratio give
exactly the age-squared density normalization used by the ordinary-kernel consumer. -/
theorem age_squared_density_of_four_dimensional_weight
    {s t a b v w : ℝ} (hs : s < 0) (ha : a < 0) (ratio : a * t = s * b)
    (weight : v = (Real.sqrt ((-a) / (-s))) ^ 4 * w) :
    (t - s) ^ 2 * v = (b - a) ^ 2 * w := by
  have positive : 0 < (-a) / (-s) := div_pos (neg_pos.mpr ha) (neg_pos.mpr hs)
  have square : (Real.sqrt ((-a) / (-s))) ^ 4 = ((-a) / (-s)) ^ 2 := by
    calc
      _ = ((Real.sqrt ((-a) / (-s))) ^ 2) ^ 2 := by ring
      _ = ((-a) / (-s)) ^ 2 := by rw [Real.sq_sqrt positive.le]
  have lag : b - a = ((-a) / (-s)) * (t - s) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (neg_ne_zero.mpr hs.ne)).mpr
    nlinarith [ratio]
  rw [weight, square, lag]
  ring

namespace ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On the same native evaluations as the common trajectory law, the actual
characteristic density scaling supplies the distinguished half of the consumer's
age-squared comparison. The scaling premise is the density component of
`original_maximal_characteristic_conserves_potential_and_scales_density`, specialized
at dimension four; no ordinary-pole density is substituted. -/
theorem original_common_native_distinguished_age_squared_weight
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s 4
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A 4
    let J := coveredSpacetimeModel 4
    let ord : S.times.OrdConnected :=
      (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let d := nonterminalDensity ord S.conjugate
    ∀ (emb : (s : S.times) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) =
        (x.val : S.flow.regularPart)) (Z : (x : X) → TangentSpace J x),
      (∀ (x : X) (r : ℝ), r ∈ maximalIntegralCurveInterval Z x →
        d (CoveredRegularSpacetime.nativePoint x).val =
          (Real.sqrt ((0 - CoveredSpacetime.clock (maximalIntegralCurve Z x r)) / 
            (0 - CoveredSpacetime.clock x))) ^ 4 * 
              d (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z x r)).val) →
      ∀ (U : (s a : T) → Opens (V (o s))) (y : (s a : T) → U s a → V (o a)),
      (∀ s a (z : U s a),
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
        emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) →
      ∀ (s t a b : T), (a : ℝ) * t = s * b → ∀ z : U s a,
        ((t : ℝ) - s) ^ 2 * d (z.val.val : S.flow.regularPart) =
          ((b : ℝ) - a) ^ 2 * d ((y s a z).val : S.flow.regularPart) := by
  intro T S o V A X J ord d emb point Z density U y path s t a b ratio z
  have cs : CoveredSpacetime.clock (emb (o s) z.val) = (s : ℝ) :=
    (congrArg (fun p : S.flow.regularPart => (p.val.time : ℝ)) (point (o s) z.val)).trans
      z.val.val.time_val
  have ca : CoveredSpacetime.clock (emb (o a) (y s a z)) = (a : ℝ) :=
    (congrArg (fun p : S.flow.regularPart => (p.val.time : ℝ)) (point (o a) (y s a z))).trans
      (y s a z).val.time_val
  have weight := density (emb (o s) z.val) ((a : ℝ) - s) (path s a z).1
  rw [← (path s a z).2, point, point] at weight
  have calibrated : d (z.val.val : S.flow.regularPart) =
      (Real.sqrt ((-(a : ℝ)) / (-(s : ℝ)))) ^ 4 * 
        d ((y s a z).val : S.flow.regularPart) := by
    simpa only [cs, ca, zero_sub] using weight
  exact age_squared_density_of_four_dimensional_weight s.2.2 a.2.2 ratio calibrated

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
