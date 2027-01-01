/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth
import RicciFlow.VolumeDichotomy.ClosedCalibratedPotentialSpatialLipschitz

/-! # Spatial control of the actual potential on the selected soliton chart -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- At ages at least one, the shifted square root of the actual calibrated potential
is Lipschitz in the intrinsic metric of every open piece of the selected regular chart.
The estimate permits arbitrary inner boundaries of that piece. -/
theorem tangent_regular_chart_spatial_potential_edist {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (age : 1 ≤ 0 - t) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    ∀ x y : V, edist (Real.sqrt (1 + (f x-W))) (Real.sqrt (1 + (f y-W))) ≤
      riemannianEDistOf g x y := by
  intro A hI v g f
  obtain ⟨sf,_,_⟩ := P.tangent_regular_chart_source_entropy_soliton hε hgood hW hb htimes
    σ hσ K V ht
  apply calibrated_potential_shifted_sqrt_edist_le g sf
  intro z
  have bound := (P.tangent_regular_chart_calibrated_potential_growth hε hgood hW hb htimes
    σ hσ K V ht z).2.2
  change (0-t) * normGradSqFun g (fun y => f y-W) z ≤ f z-W at bound
  exact (le_mul_of_one_le_left (normGradSqFun_nonneg g _ z) age).trans bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
