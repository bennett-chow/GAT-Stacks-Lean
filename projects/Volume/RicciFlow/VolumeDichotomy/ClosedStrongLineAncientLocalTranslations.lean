/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientAtlasHeat
import RicciFlow.VolumeDichotomy.ClosedSignedKernelMetricSegments

/-! # The actual two-time kernel is invariant along the local signed translations

One height on the prescribed ancient atlas supplies both curves for every
ordered pair of interior points. These are local integral curves through the
specified points of the original limit.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Local simultaneous translations preserve the original limit heat kernel
at every ordered pair of interior chart points for one common signed coordinate. -/
theorem closedStrongLine_local_kernel_translations_on_original_ancient_atlas
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ι : Type*) [Countable ι]
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      ∃ u : (P.originalOpenPairs none).flow.SpaceTime → ℝ,
        ∀ i j (s : (K i).lim.times) (d : (K j).lim.times), (s : ℝ) ∈ interior (K i).lim.times →
          (d : ℝ) ∈ interior (K j).lim.times → (s : ℝ) < d →
          ∀ x : (K i).lim.Carrier, ∀ y : (K j).lim.Carrier,
          let f (z : (K i).lim.Carrier) := u ((K i).lim.toSpaceTime (z, s))
          let g (z : (K j).lim.Carrier) := u ((K j).lim.toSpaceTime (z, d))
          RegularChartLocalKernelTranslations (K i).lim (K j).lim s d f g x y ∧
            ∃ l r : ℝ, ∃ zero : 0 ∈ Ioo l r,
              ∃ α : Ioo l r → (K i).lim.Carrier, ∃ β : Ioo l r → (K j).lim.Carrier,
                α ⟨0, zero⟩ = x ∧ β ⟨0, zero⟩ = y ∧
                Isometry (fun t => (K i).lim.slice s (α t)) ∧
                Isometry (fun t => (K j).lim.slice d (β t)) ∧ ∀ t,
                  f (α t) = f x + t.val ∧ g (β t) = g y + t.val ∧
                  (P.originalOpenPairs none).flow.regularPartHeatKernel
                    ((K j).lim.toSpaceTime (β t, d)) ((K i).lim.toSpaceTime (α t, s)) =
                  (P.originalOpenPairs none).flow.regularPartHeatKernel
                    ((K j).lim.toSpaceTime (y, d)) ((K i).lim.toSpaceTime (x, s)) := by
  intro H split hN X P σ hσ ι _ K
  obtain ⟨_, _, heat⟩ := closedStrongLine_heat_commutes_on_original_ancient_atlas
    hh g hg p hδ hlim split
  obtain ⟨u,v,_,bands,commutes⟩ := heat hN X σ hσ ι K
  have slice (i : ι) (s : (K i).lim.times) (hs : (s : ℝ) ∈ interior (K i).lim.times)
      (x : (K i).lim.Carrier) :
      let f (a : (K i).lim.Carrier) := u ((K i).lim.toSpaceTime (a,s))
      ContMDiff (𝓡 (K i).lim.dim) 𝓘(ℝ) ∞ f ∧ ∀ z : (⊤ : Opens (K i).lim.Carrier),
        normGradSqFun (((K i).lim.metric s).restrictOpen ⊤) (f ∘ Subtype.val) z = 1 ∧
        hessTensorAt (((K i).lim.metric s).restrictOpen ⊤) (f ∘ Subtype.val) z = 0 := by
    intro f
    obtain ⟨w, hw⟩ := exists_originalChartTimeWindow (K i).lim x hs
      (show (s : ℝ) < h from ((K i).lim.times_subset s.property).1)
    let k : (i : ι) × OriginalChartTimeWindow (K i).lim h := ⟨i,w⟩
    have eqn : f = fun a => v k (s,a) := funext fun a => (bands k).2.1 (a,s) ⟨hw, mem_univ _⟩
    rw [eqn]
    refine ⟨contMDiffOn_univ.mp ((bands k).1.comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun a _ => ⟨hw, mem_univ a⟩)), ?_⟩
    intro z
    exact ⟨((bands k).2.2 s hw z).1, ((bands k).2.2 s hw z).2.1⟩
  have setting := P.original_strict_past_setting X.allTimes (X.bounds _ Subset.rfl).concentrated
  have ht : (P.originalOpenPairs none).times = Iio h := P.originalOpenPairs_times X.allTimes none
  have left (t : ℝ) (hs : t ∈ (P.originalOpenPairs none).times) :
      ∃ r ∈ (P.originalOpenPairs none).times, r < t :=
    ⟨t - 1, ht.ge ((sub_lt_self t one_pos).trans (ht.le hs)), sub_lt_self t one_pos⟩
  refine ⟨u, ?_⟩
  intro i j s d hs hd hsd x y f g
  have early := slice i s hs x
  have late := slice j d hd y
  have dim := P.original_strict_past_chart_dimension σ (K i) s.property x
  have pair : RegularChartLocalKernelTranslations (K i).lim (K j).lim s d f g x y := by
    apply closedRegularChart_kernel_translations_at_interior_points (K i).lim (K j).lim
      (dim.symm ▸ NeZero.pos (Module.finrank ℝ E)) (setting.ordConnected_times none)
      left s hs d hsd f g early.1 late.1 early.2 (fun z => (late.2 z).1) _ x y
    exact fun U hU => commutes i j hsd hs hd U ⊤ hU ⟨y,mem_univ _⟩
  exact ⟨pair, closedRegularChart_kernel_preserving_metric_segments (K i).lim (K j).lim s d
    f g early.1 late.1 early.2 late.2 x y pair⟩

end RicciFlow.VolumeDichotomy
