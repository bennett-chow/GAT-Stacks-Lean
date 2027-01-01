/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientRigidCoordinate
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientSliceCommutation
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientBandSliceJets
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalHeatTimeWindowAfter
import RicciFlow.VolumeDichotomy.ClosedSignedChartHeatCommutation

import RicciFlow.VolumeDichotomy.ClosedSliceJetsOnWholeChart

/-! # Physical jets of the selected signed height on arbitrary whole-chart rows -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Use the same logical height and physical subsubsequence to obtain signed spatial jets
on every prescribed whole earlier chart. Finite seed families may choose a further tail. -/
theorem closedStrongLine_entire_chart_jets_of_prescribed_height
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ι : Type*) [Countable ι]
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
      let D (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ) ×ˢ (univ : Set (K k.1).lim.Carrier)
      let F (k : A) i := pullFun ((K k.1).chart i) ((K k.1).toCarrier i)
        (fun z => y (X.seq (σ i)) 0 z.time z.point.val)
      let S (k : A) := {p : (K k.1).lim.Carrier × (K k.1).lim.times | ((p.2 : ℝ), p.1) ∈ D k}
      ∀ (τ : ℕ → ℕ) (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ)
        (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ), StrictMono τ →
        (∀ k, ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
          TendstoLocallyUniformlyOn (fun i => F k (τ i)) (v k) atTop (D k) ∧
          (∀ c : OpenPartialHomeomorph (ℝ × (K k.1).lim.Carrier)
              (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
                (EuclideanSpace ℝ (Fin (K k.1).lim.dim))))),
            ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (K k.1).lim.dim)))))
              (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) ∞ c.symm c.target →
            MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D k)
              (fun i z => F k (τ i) (c.symm z)) (fun z => v k (c.symm z))) ∧
          ∀ p ∈ S k, u ((K k.1).lim.toSpaceTime p) = v k (p.2, p.1)) →
        ∀ (j : ι) (t : ℝ) (ht : t ∈ interior (K j).lim.times)
          (_p₀ : (K j).lim.Carrier) (κ : ℕ → ℕ), StrictMono κ →
          ∀ e : ℕ → (K j).lim.Carrier → N,
          (∀ᶠ i in atTop, ∃ hi : t ∈ ((K j).chart (τ (κ i))).times, ∀ x,
            e i x = (((K j).chart (τ (κ i))).slice ⟨t,hi⟩ ((K j).toCarrier (τ (κ i)) x)).val) →
          let f i := y (X.seq (σ (τ (κ i)))) 0 t
          let w x := u ((K j).lim.toSpaceTime (x,⟨t,interior_subset ht⟩))
          ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ w ∧
            (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i)) ∧
            ∀ x, MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K j).lim.dim) x).target
              (fun i => scalarOnE (I := 𝓡 (K j).lim.dim) x (f i ∘ e i))
              (scalarOnE (I := 𝓡 (K j).lim.dim) x w) := by
  classical
  intro H hy hN X P σ hσ ι _ K A D F S τ u v hτ bands j t ht p₀ κ hκ e he f w
  obtain ⟨W,hw⟩ := exists_originalChartTimeWindow (K j).lim p₀ ht
    ((K j).lim.times_subset (interior_subset ht)).1
  let k : A := ⟨j,W⟩
  have eqn : w = fun x => v k (t,x) := funext fun x =>
    (bands k).2.2.2 (x,⟨t,interior_subset ht⟩) ⟨hw,mem_univ _⟩
  rw [eqn]
  let a i := y (X.seq (σ i)) 0
  have whole := closedStrongLine_eventually_contains_physical_band
    (W.left_mem.1.trans W.left_mem.2).le W.before_pole hlim
  have hi := (X.seq_strict.comp hσ).tendsto_atTop
  have caloric : ∀ᶠ i in atTop,
      IsHeatOn (RealTimeInterval.closed W.outerLeft W.outerRight
        (W.left_mem.1.trans W.left_mem.2).le) (leviCivitaFamily (P.metric (σ i))) (a i) := by
    filter_upwards [hi.eventually hy,hi.eventually whole] with i hs hb
    exact strongSplitting_component_classical_on_subband (g (X.seq (σ i))) (p (X.seq (σ i)))
      hs 0 (W.left_mem.1.trans W.left_mem.2).le hb
  let U : Opens (K j).lim.Carrier := ⊤
  have vals : TendstoLocallyUniformlyOn (fun i => F k (τ (κ i))) (v k) atTop (D k) := by
    intro Z hZ x hx
    obtain ⟨O,hO,close⟩ := (bands k).2.1 Z hZ x hx
    exact ⟨O,hO,hκ.tendsto_atTop.eventually close⟩
  have smooth : ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ (fun x => v k (t,x)) :=
    contMDiffOn_univ.mp ((bands k).1.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨hw,mem_univ x⟩))
  obtain ⟨_,sf,jets⟩ := P.original_strict_past_signed_jets_on_slice_embeddings σ (K j)
    (τ ∘ κ) (hτ.comp hκ) U W.left_mem W.right_mem W.ordered W.in_chart a caloric (v k)
    (bands k).1 vals (fun c sc => ((bands k).2.2.1 c sc).comp_subseq hκ) t hw U le_rfl
    (fun i x => e i x.val) (he.mono fun i hit =>
      ⟨hit.choose,fun x => hit.choose_spec x.val⟩)
  exact ⟨smooth,sf,closedLine_whole_chart_jets_of_top_open_chart (fun i => f i ∘ e i) _ jets⟩

end RicciFlow.VolumeDichotomy
