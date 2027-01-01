/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedTransport
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedCoveredPotentialCharacteristicDifferential
import RicciFlow.Geometry.Operator.Gradient.Affine
/-! # The physical characteristic annihilates the actual calibrated potential -/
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

set_option backward.isDefEq.respectTransparency false in
/-- In the actual covered spacetime, the differential of the distinguished calibrated
potential annihilates the physical characteristic at every point of every selected chart.
Only the almost-selfsimilar closed rows are used for the potential equation. -/
theorem original_covered_characteristic_potential_differential_zero (full : Q.times = Iic 0)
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
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (i : ι) (hn : (K i).lim.dim = n)
      (p : (K i).lim.toRegularPartChart.interiorTimeDomain × (K i).lim.Carrier),
      let φ := (K i).lim
      let e := φ.toCoveredRegularSpacetime (A := A) (mem_range_self i) hn
      let v := gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2
      mvfderiv (coveredSpacetimeModel n) F (e p)
        (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) e p (1,-v)) = 0 := by
  intro R ord n A F i hn p φ e v
  let c := (P.original_strict_past_setting full conc).hConcentrated none
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ χ ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible χ := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨χ,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent c.transitionsTimeIndependent
      χ
  have sF := covered_distinguished_potential_joint_smooth R ord A n c inter_subset_left W
  let k := pullFun φ id (nonterminalDensity ord R.conjugate)
  let f (r : ℝ) (y : φ.Carrier) := -Real.log (k (r,y)) - (n : ℝ)/2 * Real.log (4*Real.pi*(0-r))
  have actual (r : φ.toRegularPartChart.interiorTimeDomain) (y : φ.Carrier) :
      F (e (r,y)) = f r y - W := by
    have adm : (r : ℝ) ∈ φ.times := (interior_subset r.property).1
    change _ = -Real.log (pullFun φ id (nonterminalDensity ord R.conjugate) (r,y)) - _ - W
    rw [SmoothConvergence.pullFun, dite_eq_left adm]
    rfl
  have timeInside : (p.1 : ℝ) ∈ interior φ.times := interior_mono (fun _ h => h.1) p.1.property
  let V : Opens φ.Carrier := ⊤
  let : SecondCountableTopology φ.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin φ.dim)) _
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  let : SigmaCompactSpace V := inferInstance
  let x : V := ⟨p.2,mem_univ _⟩
  have law := P.ancient_chart_distinguished_potential_hasDerivAt full conc vanish good σ hσ
    (K i) V timeInside x
  have spatial : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f (p.1 : ℝ)) := by
    have se := φ.toRegularPartChart.contMDiff_toCoveredSpacetime compat
      (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn
    have ch : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞
        (fun y : φ.Carrier => (p.1,y)) := contMDiff_const.prodMk contMDiff_id
    have se' : ContMDiff (𝓡 φ.dim) (coveredSpacetimeModel n) ∞ (fun y => e (p.1,y)) :=
      se.comp ch
    convert ((sF.comp se').add (contMDiff_const (c := W))) using 1
    funext y
    change f p.1 y = F (e (p.1,y)) + W
    rw [actual, sub_add_cancel]
  have energy := normGradSqFun_localPull (φ.metric (p.1 : ℝ)) (Subtype.val : V → φ.Carrier)
    (isLocalDiffeomorph_subtype_val V) (f (p.1 : ℝ)) x (spatial.mdifferentiableAt (by simp))
  rw [localPullMetric_subtype_val] at energy
  change HasDerivAt (fun r => f r p.2)
    (normGradSqFun ((φ.metric (p.1 : ℝ)).restrictOpen V) (f (p.1 : ℝ) ∘ Subtype.val) x) p.1 at law
  rw [energy] at law
  apply φ.toRegularPartChart.potential_differential_zero_on_physical_characteristic compat
    (mem_image_of_mem _ (mem_range_self i : φ ∈ A)) hn sF p (fun r => f r p.2-W)
    (fun r => actual r p.2)
  have ident : (fun y => F (e (p.1,y))) = fun y => f p.1 y - W := funext (actual p.1)
  change HasDerivAt (fun r => f r p.2-W)
    (normGradSqFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2) p.1
  rw [ident,normGradSqFun_sub_const _ (spatial.mdifferentiableAt (by simp)) W]
  exact law.sub_const W

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
