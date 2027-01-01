/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalWindowPotentialJets
import RicciFlow.VolumeDichotomy.ClosedCompactSeedDriftLaplacian
import RicciFlow.VolumeDichotomy.ClosedPhysicalHeatSeedContraction

/-! # Propagation of the actual weighted-Laplacian seed on the prescribed original maps -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- The true earlier weighted Laplacian and the transplant of its limit give
uniformly close values after heat evolution at every later physical pole. The
maps are fixed before the compact test and the required accuracy are chosen. -/
theorem original_window_evolved_compact_drift_laplacian {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] [Nonempty V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let m := (K.lim.metric t).restrictOpen V
    let c := (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let f (y : V) := -Real.log (v (t,y.val)) - c
    ∃ o : ℕ, ∃ admit : ∀ i : ℕ, t ∈ (K.chart (i+o)).times,
      let e (i : ℕ) (y : V) : N :=
        ((K.chart (i+o)).slice ⟨t,admit i⟩ (K.toCarrier (i+o) y.val)).val
      let F i := kernelPotential (P.metric (σ (i+o))) (P.originalKernel (σ (i+o)))
        t 0 (P.pole (σ (i+o)))
      ∀ φ : V → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        let u i := (e i).extend φ 0
        let S i (x : N) := (0-t)*(sliceLaplacian (P.metric (σ (i+o))) t (u i) x -
          (P.metric (σ (i+o)) t).inner x (gradientFun (P.metric (σ (i+o)) t) (F i) x)
            (gradientFun (P.metric (σ (i+o)) t) (u i) x))
        let l (x : V) := (0-t)*(laplacian (LeviCivita m) m φ x -
          m.inner x (gradientFun m f x) (gradientFun m φ x))
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ r ∈ Icc t 0, ∀ z,
          |kernelEvolution (P.metric (σ (i+o))) (P.originalKernel (σ (i+o))) t (S i) r z -
            kernelEvolution (P.metric (σ (i+o))) (P.originalKernel (σ (i+o))) t
              ((e i).extend l 0) r z| < ε := by
  intro R hI v m c f
  obtain ⟨o,admit,hd,hin,hg,hf,reg,jets⟩ :=
    P.original_window_slice_metric_and_potential_jets hb htimes σ hσ K V ht
  refine ⟨o,admit,?_⟩
  intro e F φ smooth compact u S l
  let j (i : ℕ) := σ (i+o)
  have strict : StrictMono j := hσ.comp (fun _ _ h => Nat.add_lt_add_right h o)
  have age : 0 < 0-t :=
    sub_pos.mpr (((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb)
  have ls : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ l := contMDiff_const.mul
    ((contMDiff_laplacian_leviCivita m smooth).sub (contMDiff_g_inner_of_smooth_sections m
      ⟨_,gradientFun_smooth m hf⟩ ⟨_,gradientFun_smooth m smooth⟩))
  have lc : HasCompactSupport l := by
    apply HasCompactSupport.intro' compact (isClosed_tsupport φ)
    intro x hx
    obtain ⟨lap,grad⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita m) m
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    simp only [l,lap,grad,map_zero,sub_zero,mul_zero]
  apply P.original_heat_evolutions_of_uniformly_close_seeds j strict.tendsto_atTop t
  · filter_upwards [reg] with i regular
    let G := P.metric (j i) t
    have su := closedLine_compact_chart_seed_smooth (e i) (hd i) (hin i) smooth compact
    refine ⟨?_,(closedLine_compact_chart_seed_smooth (e i) (hd i) (hin i) ls lc).continuous⟩
    have sS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (S i) :=
      contMDiff_const.mul ((contMDiff_laplacian_leviCivita G su).sub
      (contMDiff_g_inner_of_smooth_sections G ⟨_,gradientFun_smooth G regular⟩
        ⟨_,gradientFun_smooth G su⟩))
    exact sS.continuous
  · intro ε pos
    exact closedTangent_compact_seed_weighted_laplacian_comparison
      (fun i => P.metric (j i) t) m e hd hin hg F f φ reg hf smooth compact jets age pos

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
