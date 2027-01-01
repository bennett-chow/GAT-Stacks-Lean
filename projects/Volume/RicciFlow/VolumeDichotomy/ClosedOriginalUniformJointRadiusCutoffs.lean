/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformLocalRadiusPhase
import RicciFlow.VolumeDichotomy.ClosedCharacteristicUniformLocalPhaseCutoffs

/-! # One original-atlas cutoff constant before every radius and time band -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The prescribed original radius and supplied time-product metric admit
joint cutoffs with one nonnegative constant before every radius, point,
tangent direction and bounded time band. The universal witness furnished by
the partition theorem is 28 times the fixed scalar cutoff constant. -/
theorem original_uniform_joint_radius_cutoffs
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let hC := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    ∀ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y,t)) =
        P.originalAncientChartRadius σ (K j) t y) →
      CoveredSpacetime.HasTimeProductMetric G →
      let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
      ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : X → ℝ,
        ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
        (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
        (∀ x, ENNReal.ofReal (2*r) ≤ R x → χ x = 1) ∧
        ∀ x, ∀ v : TangentSpace J x,
          |mvfderiv J χ x v| ≤ (D/r^2)*Real.sqrt (G.inner x v v) := by
  intro S n A X J hC
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : SigmaCompactSpace X := CoveredRegularSpacetime.sigmaCompactSpace
    ((P.original_strict_past_setting full conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial full none)
  intro ρ G identify product R
  exact exists_uniform_joint_radius_cutoffs_of_normalized_local_phase G R
    (P.original_uniform_local_radius_phase hdim full conc σ mono K ρ G identify product)
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
