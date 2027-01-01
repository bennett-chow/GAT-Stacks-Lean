/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedPotentialOnMovingOverlap

/-! # The actual fixed-model potential on the entire moving native overlap -/
noncomputable section
open Function Set Filter DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- A unit-slice trace of the actual distinguished potential determines its value
on every point of the moving open overlap. No spatial germ equality is assumed. -/
theorem actual_calibrated_potential_on_metric_overlap
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let ss := P.original_strict_past_setting full conc
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let pot := coveredDistinguishedPotential S ord A n W
    let b : S.times := ⟨-1,show (-1 : ℝ) < 0 by norm_num,full.ge (by norm_num)⟩
    let d := nonterminalDensity ord S.conjugate
    ∀ (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
      (_ : ∀ (φ : S.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => pot (e (p.1,y))) p.2))
      {M : Type*} (U : Set M) (j : U → S.flow.Slice b) (e : U → X)
      (_ : ∀ y, (CoveredRegularSpacetime.nativePoint (e y)).val = ⟨b,j y⟩)
      (f : M → ℝ)
      (_ : ∀ y : U, distinguishedUnitPotential (Q := Q) 4 full (j y) = f y.val)
      (φ : S.flow.RegularChart) {t : ℝ} (ht : t ∈ φ.times) (k : U → φ.Carrier)
      (_ : ∀ y, (CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (e y) (t - (-1)))).val = φ.toSpaceTime (k y,⟨t,ht⟩)),
      (fun y => -Real.log (pullFun φ id d (t,k y)) -
        (4 : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W) = fun y : U => f y.val - W := by
  intro S n A X J ss ord pot b d Z smooth field M U j e initial f trace φ t ht k endpoint
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated
    (ss.hConcentrated none)
  have identity := P.original_calibrated_potential_on_moving_native_overlap full conc vanish good
    σ mono K W Z smooth field j e initial φ ht k endpoint
  change (fun y : U => -Real.log (pullFun φ id d (t,k y)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W) =
      (fun y : U => distinguishedUnitPotential (Q := Q) n full (j y) - W) at identity
  have dimension : n = 4 := dim
  rw [dimension] at identity
  exact identity.trans (funext fun y => congrArg (fun r : ℝ => r-W) (trace y))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
