/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFullParabolicTubeOnSelectedRows
import RicciFlow.VolumeDichotomy.ClosedOriginalHighRadiusSliceClosure

/-! # A common two-sided clock tube for the actual atlas-radius superlevel -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1700000 in
-- The subsequence may depend on the point, while the scale is fixed on the entire band.
/-- One positive radius works simultaneously for every original chart coordinate of
radius greater than a fixed floor on a stable selection. The full native two-sided
tube stays in that selection's smooth locus, even when different points realize
their original radius limsup on different subsequences. -/
theorem uniform_full_tube_on_original_chart_radius_superlevel
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {b l : ℝ} (bh : b < 0) (hl : 0 < l) :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let A := P.original_strict_past_setting full cc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∃ r > 0, ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full cc (σ ∘ κ) = P.originalSelectedSmoothLocus full cc σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅) (x : K.lim.Carrier)
      (t : K.lim.times), (t : ℝ) ≤ b → ENNReal.ofReal l < P.originalAncientChartRadius σ K t x →
      let z := K.lim.toSpaceTime (x, t)
      ∃ reg : z ∈ (P.originalOpenPairs none).flow.regularPart,
        let p := (⟨z, reg⟩ : (P.originalOpenPairs none).flow.regularPart)
        Subtype.val '' S.openParabolicNbhd p r (r ^ 2) (r ^ 2) ⊆
          P.originalSelectedSmoothLocus full cc σ ∧ S.IsOpenUnscathed p r (r ^ 2) (r ^ 2) ∧
        S.RmBoundedOn (S.openParabolicNbhd p r (r ^ 2) (r ^ 2)) (r ^ 2)⁻¹ := by
  intro cc A S
  obtain ⟨ρ,hp,small,testAge,window⟩ := exists_buffered_original_chart_scale
    (show b-1 < b by linarith) bh (sq_pos_of_pos (by norm_num : (0 : ℝ) < 1/2))
    hl (Module.finrank ℝ E)
  have cap : b + ρ ^ 2 < 0 := (window (right_mem_Icc.mpr (by linarith [sq_nonneg ρ]))).2
  refine ⟨ρ/2,half_pos hp,?_⟩
  intro σ mono stable K x t tb large z
  obtain ⟨xs,conv,_,identify⟩ := P.original_chart_radius_open_representatives full σ mono K x t
  let rad i := P.rowCurvatureRadius (σ i) (P.originalOpenPoint (some (σ i)) (xs i))
  have above : ENNReal.ofReal l < limsup rad atTop := large.trans_eq identify.symm
  obtain ⟨κ,m,limit⟩ := (MapClusterPt.limsup (u := rad) (f := atTop)).tendsto_subseq
  have high := (limit.eventually (Ioi_mem_nhds above)).mono fun i hi => le_of_lt hi
  let X := extend (P := fun o => P.originalOpenPairs (o.map (σ ∘ κ))) z (fun i => xs (κ i))
  have points := pointConvergesWithin_reindex_comp (C := P.originalOpenComparison) m conv
  obtain ⟨reg,covered,safe,curv⟩ := P.full_tube_at_prescribed_scale_on_selected_rows hdim full
    pole conc h17 hthree hε good W anchor hl hp small testAge cap (σ ∘ κ) (mono.comp m)
    X points tb high
  exact ⟨reg,(stable κ m) ▸ covered,safe,curv⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
