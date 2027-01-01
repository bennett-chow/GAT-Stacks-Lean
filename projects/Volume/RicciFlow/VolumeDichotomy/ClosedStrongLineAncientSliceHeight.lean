/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientAtlasHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # A common harmonic unit direction on whole atlas slices and their kernels -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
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

/-- The signed coordinate selected by the original closed rows is smooth,
unit and affine on the entire union of the prescribed charts on each slice.
The same coordinate satisfies the ordered two-chart heat identity. -/
theorem closedStrongLine_ancient_atlas_slice_height_and_heat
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
        (∀ (t : ℝ) (n : ℕ),
          let F := (P.originalOpenPairs none).flow
          let V := P.originalAtlasSliceDomain σ K t n
          let m := (SliceManifold.metric F t n).restrictOpen V
          let w (x : V) := u (x.val : F.regularPart)
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w ∧ ∀ x : V, normGradSqFun m w x = 1 ∧
            hessTensorAt m w x = 0 ∧ laplacian (LeviCivita m) m w x = 0) ∧
        ∀ i j {s d : ℝ}, s < d → ∀ (hs : s ∈ interior (K i).lim.times)
          (hd : d ∈ interior (K j).lim.times) (U : Opens (K i).lim.Carrier)
          (V : Opens (K j).lim.Carrier),
          (U : Set (K i).lim.Carrier).Nonempty → (V : Set (K j).lim.Carrier).Nonempty →
          RegularChartSignedHeatCommutation (K i).lim (K j).lim (interior_subset hs)
            (interior_subset hd) U V
            (fun x => u ((K i).lim.toSpaceTime (x, ⟨s, interior_subset hs⟩)))
            (fun x => u ((K j).lim.toSpaceTime (x, ⟨d, interior_subset hd⟩))) := by
  intro H split hN X P σ hσ ι _ K
  obtain ⟨_, _, common⟩ := closedStrongLine_heat_commutes_on_original_ancient_atlas
    hh g hg p hδ hlim split
  obtain ⟨u, v, _, bands, heat⟩ := common hN X σ hσ ι K
  refine ⟨u, ?_, heat⟩
  intro t n F V m w
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace
    ((P.original_strict_past_setting X.allTimes
      (X.bounds _ Subset.rfl).concentrated).ordConnected_times none)
    (P.originalOpenPairs_nontrivial X.allTimes none)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) V.isOpen)
  apply P.original_rigid_signed_height_on_atlas_slice σ K u t n
  intro i ht p₀ φ f
  obtain ⟨W, hw⟩ := exists_originalChartTimeWindow φ p₀ ht
    (show t < h from (φ.times_subset (interior_subset ht)).1)
  let k : (i : ι) × OriginalChartTimeWindow (K i).lim h := ⟨i,W⟩
  have val : f = fun x => v k (t,x) := funext fun x =>
    (bands k).2.1 (x,⟨t,interior_subset ht⟩) ⟨hw,mem_univ _⟩
  rw [val]
  refine ⟨contMDiffOn_univ.mp ((bands k).1.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨hw, mem_univ x⟩)), ?_⟩
  exact fun z => ⟨((bands k).2.2 t hw z).1, ((bands k).2.2 t hw z).2.1⟩

end RicciFlow.VolumeDichotomy
