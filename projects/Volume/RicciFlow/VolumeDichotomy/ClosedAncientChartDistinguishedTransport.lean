/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientTangentShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedShrinkerOnDenseSlice
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedPotentialTransport
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalConvergenceChartDimension
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Physical potential transport on the original selected ancient charts -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- At every interior chart time the fixed-slice actual density is smooth and positive. -/
private theorem chart_slice_density_regular {I : Set ℝ} (R : MetricFlowPair.{u} I)
    (ord : R.times.OrdConnected) (φ : R.flow.RegularChart) {t : ℝ} (ht : t ∈ interior φ.times) :
    let v := pullFun φ id (nonterminalDensity ord R.conjugate)
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (fun y : φ.Carrier => v (t,y)) ∧ ∀ y, 0 < v (t,y) := by
  intro v
  have sm : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (fun y : φ.Carrier => v (t,y)) :=
    contMDiffOn_univ.mp ((closedRegularChart_density_smooth_on_interior ord R.conjugate φ).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ _ => ht))
  have pos (y : φ.Carrier) : 0 < v (t,y) := by
    let tm : t ∈ φ.openTimes := ⟨interior_subset ht,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    let z := φ.toSliceManifold tm rfl y
    have it : t ∈ interior R.times := interior_mono φ.times_subset ht
    have positive := (nativeSlice_distinguished_density_positive_and_smooth R ord it φ.dim).1 z
    change 0 < nonterminalDensity ord R.conjugate (φ.toSpaceTime (y,⟨t,interior_subset ht⟩))
      at positive
    simpa only [v, SmoothConvergence.pullFun, dite_eq_left (interior_subset ht), id_eq]
      using positive
  exact ⟨sm,pos⟩

/-- The spatial potential of the actual distinguished law is a gradient soliton potential
on every open part of the prescribed chart, with its original age. -/
theorem ancient_chart_distinguished_gradient_soliton (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) [SigmaCompactSpace U] {t : ℝ} (ht : t ∈ interior K.lim.times)
    :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let v := pullFun K.lim id (nonterminalDensity ord R.conjugate)
    let g := (K.lim.metric t).restrictOpen U
    let f (r : ℝ) (y : U) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
    ∃ sf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (f t), gradientRicciSoliton g ⟨f t,sf⟩ (1/(0-t)) := by
  intro R ord v g f
  let φ := K.lim
  obtain ⟨sm,pos⟩ := chart_slice_density_regular R ord φ ht
  have sf : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f t) := fun y =>
    (((Real.contDiffAt_log.mpr (pos y.val).ne').comp_contMDiffAt
      (f := fun z : U => v (t,z.val)) ((sm.comp contMDiff_subtype_val) y)).neg).sub
        contMDiffAt_const
  have sol : gradientRicciSoliton g ⟨f t,sf⟩ (1/(0-t)) :=
    gradientRicciSoliton_of_dense_tensor_equation g ⟨f t,sf⟩ (0-t) dense_univ
      (fun y _ => P.ancient_tangent_chart_shrinker_equation full conc vanish good σ hσ K U ht y)
  exact ⟨sf,sol⟩

/-- On each strict-past comparison chart the potential formed from the actual
distinguished density obeys the physical transport equation at every time. -/
theorem ancient_chart_distinguished_potential_hasDerivAt (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) [SigmaCompactSpace U] {t : ℝ} (ht : t ∈ interior K.lim.times)
    (x : U) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let v := pullFun K.lim id (nonterminalDensity ord R.conjugate)
    let g := (K.lim.metric t).restrictOpen U
    let f (r : ℝ) (y : U) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r))
    HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t := by
  intro R ord v g f
  let φ := K.lim
  let n := Module.finrank ℝ E
  have dim := P.original_strict_past_chart_dimension σ K (interior_subset ht) x.val
  obtain ⟨sf,sol⟩ :=
    P.ancient_chart_distinguished_gradient_soliton full conc vanish good σ hσ K U ht
  obtain ⟨sm,pos⟩ := chart_slice_density_regular R ord φ ht
  have trace := gradientRicciSoliton_trace sol x
  apply closedTangent_potential_transport_of_conjugate_trace g n (fun r (z : U) => v (r,z.val))
    (φ.times_subset (interior_subset ht)).1 (sm.comp contMDiff_subtype_val) (fun z => pos z.val) x
  · have pde := closedRegularChart_actual_density_conjugate_equation ord R.conjugate φ ht x.val
    dsimp only [g]
    rw [laplacian_restrictOpen (φ.metric t) U (fun y => v (t,y)) sm x,
      CheegerGromovCompactness.metricScalarAt_restrictOpen]
    exact pde
  · change metricScalarAt g x + laplacian (LeviCivita g) g (f t) x = _
    rw [laplacian_levi_eq g sf x]
    refine trace.trans ?_
    rw [finrank_euclideanSpace_fin,dim]
    dsimp only [n]
    ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
