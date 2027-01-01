/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicConservation
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeActualCharacteristic
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
/-! # Canonical physical characteristics for the original distinguished potential -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The canonical time-product metric and the actual distinguished density give one
smooth physical vector field on the prescribed spacetime. Every surviving maximal
trajectory advances its native clock, conserves its calibrated potential, and rescales
the actual density by exactly the original age ratio. -/
theorem exists_original_canonical_characteristic_with_density_scaling
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let k (x : X) := nonterminalDensity ord R.conjugate (CoveredRegularSpacetime.nativePoint x).val
    ∃ (G : SmoothRiemannianMetric J X) (Z : (p : X) → TangentSpace J p),
      CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)) ∧
      (∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1) ∧
      (∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2)) ∧
      ∀ (x : X) (r : ℝ), r ∈ maximalIntegralCurveInterval Z x →
        let y := maximalIntegralCurve Z x r
        CoveredSpacetime.clock y = CoveredSpacetime.clock x + r ∧ F y = F x ∧
        k x =
          (Real.sqrt ((0-CoveredSpacetime.clock y)/(0-CoveredSpacetime.clock x))) ^ n * k y := by
  intro R ord n A X J c F k
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have sF := covered_distinguished_potential_joint_smooth R ord A n c inter_subset_left W
  obtain ⟨G,Z,metric,smooth,unit,physical⟩ :=
    CoveredRegularSpacetime.exists_smooth_physical_characteristic (A := A) (n := n) c ord
      (P.originalOpenPairs_nontrivial full none) F sF
  refine ⟨G,Z,metric,smooth,unit,physical,?_⟩
  intro x r alive y
  exact ⟨maximal_characteristic_physical_clock Z smooth _ (CoveredRegularSpacetime.contMDiff_clock
    c) unit x alive, P.original_maximal_characteristic_conserves_potential_and_scales_density
      full conc vanish good σ hσ K W Z smooth physical x r alive⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
