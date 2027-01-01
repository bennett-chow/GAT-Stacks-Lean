/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicConservation

/-! # Actual distinguished-density dilation on original surviving characteristics -/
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

/-- The distinguished inverse-square density law is produced by conservation
along the same original characteristic. The positive scale multiplies its
actual physical clock; no density-scaling hypothesis is supplied. -/
theorem original_maximal_characteristic_four_dimensional_density_dilation
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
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
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (x : X) (δ : ℝ) (_ : δ ∈ maximalIntegralCurveInterval Z x),
      let y := maximalIntegralCurve Z x δ
      ∀ (r : ℝ), 0 < r → CoveredSpacetime.clock y = r*CoveredSpacetime.clock x →
        k x = r^2*k y := by
  intro R ord n A X J c F k Z smooth chart x δ alive y r positive clock
  have original := (P.original_maximal_characteristic_conserves_potential_and_scales_density
    full conc vanish good σ hσ K W Z smooth chart x δ alive).2
  have age : 0 < 0-CoveredSpacetime.clock x :=
    sub_pos.mpr ((interior_subset x.property.1).1)
  have ratio : (0-CoveredSpacetime.clock y)/(0-CoveredSpacetime.clock x) = r := by
    apply (div_eq_iff age.ne').mpr
    rw [clock]
    ring
  have power : (Real.sqrt r)^4 = r^2 := by
    calc
      (Real.sqrt r)^4 = ((Real.sqrt r)^2)^2 := by ring
      _ = r^2 := by rw [Real.sq_sqrt positive.le]
  change k x = (Real.sqrt ((0-CoveredSpacetime.clock y)/
    (0-CoveredSpacetime.clock x)))^n*k y at original
  rw [ratio] at original
  simpa only [n, dim, power] using original

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
