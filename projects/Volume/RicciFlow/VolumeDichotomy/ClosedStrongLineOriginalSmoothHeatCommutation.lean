/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineOriginalAtlasHeatCommutation
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothAtlasTimeCover
import RicciFlow.VolumeDichotomy.ClosedSignedHeatOnAllOrderedSlices

/-! # Signed heat commutation at every ordered pair of original regular times -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] borelOf

attribute [local irreducible] RegularChartSignedHeatCommutation

set_option maxHeartbeats 1200000 in
-- Both atlas extractions keep the prescribed closed rows, signed fields, and pole.
/-- On one countable atlas covering the original smooth convergence locus,
one signed spacetime height commutes with every compact smooth heat test
between every two interior chart times in the prescribed window. -/
theorem closedStrongLine_heat_commutes_on_original_smooth_locus
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    ∀ {a b : ℝ}, a < b → b ≤ h →
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let P' := P.subsequence s hs.tendsto_atTop
      let R := restrictFamily P'.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := P'.poleRows) P'.comparison (Ioo a b)
      ∃ (hI : ∀ o, (R o).times.OrdConnected) (hIn : ∀ o, (R o).times.Nontrivial)
        (hc : RegularPartsCompatible R) (σ : ℕ → ℕ), StrictMono σ ∧
        ∃ (ι : Type) (_ : Countable ι) (K : ι → ConvergenceChart (fun o => R (o.map σ))
          (C.reindex (Option.map σ)) ∅),
          let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
          let W (k : A) : Opens (K k.1).lim.Carrier := ⊤
          let J (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ)
          (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
          (∀ i, TimewiseTendsto (K i)) ∧
          (∀ z ∈ smoothSet C ∅ hI hIn hc, ∃ k : A, ∃ x : (K k.1).lim.Carrier,
            ∃ ht : (z.time : ℝ) ∈ (K k.1).lim.times, (z.time : ℝ) ∈ J k ∧
              (K k.1).lim.toSpaceTime (x, ⟨_,ht⟩) = z) ∧
          ∃ (u : (R none).flow.SpaceTime → ℝ) (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ),
            (∀ k : A, ∀ t ∈ J k, ∀ x : W k, ∀ ht : t ∈ (K k.1).lim.times,
              u ((K k.1).lim.toSpaceTime (x.val, ⟨t,ht⟩)) = v k (t,x.val) ∧
              let m := ((K k.1).lim.metric t).restrictOpen (W k)
              let f (z : W k) := v k (t,z.val)
              normGradSqFun m f x = 1 ∧ hessTensorAt m f x = 0 ∧
                HasDerivAt (fun r => v k (r,x.val)) 0 t) ∧
            ∀ i j {q t : ℝ}, q < t → ∀ (hq : q ∈ interior (K i).lim.times)
              (ht : t ∈ interior (K j).lim.times)
              (U : Opens (K i).lim.Carrier) (V : Opens (K j).lim.Carrier),
              (U : Set (K i).lim.Carrier).Nonempty → (V : Set (K j).lim.Carrier).Nonempty →
              RegularChartSignedHeatCommutation (K i).lim (K j).lim
                (interior_subset hq) (interior_subset ht) U V
                (fun x => u ((K i).lim.toSpaceTime (x,⟨q,interior_subset hq⟩)))
                (fun z => u ((K j).lim.toSpaceTime (z,⟨t,interior_subset ht⟩))) := by
  classical
  intro H hsplit
  obtain ⟨y,hy,hfield⟩ :=
    closedStrongLine_compact_heat_commutes_on_original_atlas hh g hg p hδ hlim hsplit
  refine ⟨y, hy, ?_⟩
  intro hN X a b hab hbh P
  obtain ⟨s,hs,htimes,hI,hIn,hc,σ,hσ,ι,hι,K,hA,cover,trans,kernels,times⟩ :=
    P.exists_countable_time_bands_on_original_smooth_locus X.allTimes
      (X.bounds _ Subset.rfl).concentrated hab hbh
  refine ⟨s, hs, hI, hIn, hc, σ, hσ, ι, hι, K, trans, kernels, times, cover, ?_⟩
  let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
  let B (k : A) := K k.1
  let W (k : A) : Opens (B k).lim.Carrier := ⊤
  let : Countable A := hA
  let : ∀ k, Nonempty (W k) := fun k => ⟨⟨k.2.nonempty.some, mem_univ _⟩⟩
  let : ∀ k, SigmaCompactSpace (W k) := fun k => isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 (B k).lim.dim) (W k).isOpen)
  obtain ⟨v,rigid,overlap,comm⟩ := hfield hN X s hs hbh htimes σ hσ A B W
    (fun k => k.2.outerLeft) (fun k => k.2.outerRight) (fun k => k.2.left)
    (fun k => k.2.right) (fun k => k.2.left_mem) (fun k => k.2.right_mem)
    (fun k => k.2.ordered) (fun k => k.2.before_pole) (fun k => k.2.in_chart)
  let F := (restrictFamily (P.subsequence s hs.tendsto_atTop).poleRows (Ioo a b) none).flow
  let φ (i : ι) : F.RegularChart := (K i).lim
  obtain ⟨u,onChart,allHeat⟩ := regularChart_signed_heat_on_all_ordered_slices
    (F := F) (ι := ι) φ h v
    (fun i j t x z => overlap i j t ⟨x,mem_univ _⟩ ⟨z,mem_univ _⟩)
    (fun i j {_ _} hi hj hsep ht hd U V => comm i j hi hj hsep ht hd U V le_top le_top)
  refine ⟨u,v,?_,?_⟩
  · intro k t ht x hin
    exact ⟨onChart k ht hin x.val,rigid k t ht x⟩
  · intro i j q t hqt hq ht U V hU hV
    have hth := ((htimes none).le ((K j).lim.times_subset (interior_subset ht))).2.trans_le hbh
    exact allHeat i j hqt hth hq ht U V hU hV

end RicciFlow.VolumeDichotomy
