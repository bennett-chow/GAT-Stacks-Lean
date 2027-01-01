/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientAtlasHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

import RicciFlow.VolumeDichotomy.ClosedStrongLineHeatAndGaussianOnGivenHeight

/-! # A single affine coordinate for the Gaussian law and ordered two-chart heat identity -/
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

/-- On the specified atlas, select one global height for the slice jets, the earlier
Gaussian transition laws and the ordered heat pairs. -/
theorem closedStrongLine_exists_joint_gaussian_and_commuting_slice_height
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
        (∀ b : ι, ∀ (t : (K b).lim.times), t.val ∈ interior (K b).lim.times →
          ∀ (q : (K b).lim.Carrier) (s : (P.originalOpenPairs none).times) (hst : s.val < t.val),
            let z := (K b).lim.toSpaceTime (q,t)
            let μ := (P.originalOpenPairs none).flow.kernel s z.time hst.le z.point
            μ (⋃ j : {i // s.val ∈ interior (K i).lim.times},
              range ((K j.val).lim.slice ⟨s.val,interior_subset j.property⟩)) = 1 →
              μ.map (fun y => u ⟨s,y⟩) = ProbabilityTheory.gaussianReal (u z)
                (2 * Real.toNNReal (t.val-s.val))) ∧
        ∀ i j {s d : ℝ}, s < d → ∀ (hs : s ∈ interior (K i).lim.times)
          (hd : d ∈ interior (K j).lim.times) (U : Opens (K i).lim.Carrier)
          (V : Opens (K j).lim.Carrier),
          (U : Set (K i).lim.Carrier).Nonempty → (V : Set (K j).lim.Carrier).Nonempty →
          RegularChartSignedHeatCommutation (K i).lim (K j).lim (interior_subset hs)
            (interior_subset hd) U V
            (fun x => u ((K i).lim.toSpaceTime (x, ⟨s, interior_subset hs⟩)))
            (fun x => u ((K j).lim.toSpaceTime (x, ⟨d, interior_subset hd⟩))) := by
  intro H split hN X P σ hσ ι _ K
  obtain ⟨y,hy,common⟩ := closedStrongLine_rigid_coordinate_on_original_ancient_atlas
    (L := L) hh g hg p hδ hlim split
  obtain ⟨τ,u,v,hτ,_,bands⟩ := common hN X σ hσ ι K
  have joint := closedStrongLine_gaussian_and_heat_for_prescribed_height hh g hg p hlim y hy
    hN X σ hσ ι K τ u v hτ (fun k => ⟨(bands k).1,(bands k).2.1,
      (bands k).2.2.1,(bands k).2.2.2.1⟩)
  refine ⟨u,?_,joint⟩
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
    (bands k).2.2.2.1 (x,⟨t,interior_subset ht⟩) ⟨hw,mem_univ _⟩
  rw [val]
  refine ⟨contMDiffOn_univ.mp ((bands k).1.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x _ => ⟨hw, mem_univ x⟩)), ?_⟩
  exact fun z => ⟨((bands k).2.2.2.2 t hw z).1, ((bands k).2.2.2.2 t hw z).2.1⟩

end RicciFlow.VolumeDichotomy
