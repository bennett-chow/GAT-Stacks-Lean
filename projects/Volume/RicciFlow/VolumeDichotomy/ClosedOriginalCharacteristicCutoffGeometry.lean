/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCharacteristicAuxiliaryMetricSpeed
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasIntrinsicRadius
/-! # The actual geometry needed by the positive-radius characteristic cutoff -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- On a prescribed family choose one global original radius and one native unit-clock
product metric. The canonical characteristic for this very metric obeys the potential
and speed identities needed to localize the radius cutoffs, at every covered point. -/
theorem exists_original_characteristic_cutoff_geometry
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let hC := (P.original_strict_past_setting full (hdim.symm ▸ conc)).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential R ord A n W
    ∃ (ρ : R.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      let Z := CoveredSpacetime.characteristic G F
      (∀ i (y : (K i).lim.Carrier) t, ρ ((K i).lim.toSpaceTime (y,t)) =
        P.originalAncientChartRadius σ (K i) t y) ∧
      CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)) ∧
      (∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1) ∧
      (∀ p, mvfderiv J F p (Z p) = 0) ∧
      ∀ p, (0 - CoveredSpacetime.clock p) * (G.inner p (Z p) (Z p) - 1) ≤ F p := by
  intro R ord n A X J hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  obtain ⟨ρ,identify,_⟩ := P.exists_original_radius_on_ancient_atlas σ K
  obtain ⟨G,met,bound⟩ := P.original_characteristic_auxiliary_metric_speed_bound hdim
    full pole conc h17 hthree hε good W anchor σ hσ K 1 zero_lt_one
  have prod : CoveredSpacetime.HasTimeProductMetric G := by
    rintro _ ⟨φ,hφ,rfl⟩ hn p v w
    have hm := met φ hφ hn p v w
    dsimp only [RegularChart.toCoveredRegularSpacetime] at hm
    rw [one_mul] at hm
    exact hm
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hC.transitionsTimeIndependent η
  have sF := covered_distinguished_potential_joint_smooth R ord A n hC inter_subset_left W
  let Z := CoveredSpacetime.characteristic G F
  have field (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
      (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier) :
      let e := φ.toCoveredRegularSpacetime hφ hn
      Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
        (1,-gradientFun (φ.metric p.1) (fun y => F (e (p.1,y))) p.2) :=
    SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G prod
      φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sF p
  refine ⟨ρ,G,identify,prod,CoveredSpacetime.contMDiff_characteristic compat G sF,
    CoveredSpacetime.characteristic_clock_derivative compat G prod F,?_,bound Z field⟩
  intro z
  obtain ⟨_,⟨i,rfl⟩,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  exact (congrArg (mvfderiv J F _) (field (K i).lim (mem_range_self i) hn p)).trans
    (P.original_covered_characteristic_potential_differential_zero
      full (hdim.symm ▸ conc) hε good σ hσ K W i hn p)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
