/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineOriginalAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothAtlasTimeCover
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasCoordinate

/-! # One signed splitting coordinate on the original smooth convergence locus -/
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

set_option maxHeartbeats 750000 in
-- Both atlas extractions keep the prescribed closed rows, signed fields, and pole.
/-- On any original time window the strongly split closed sequence produces
one continuous signed coordinate on its whole smooth convergence locus. On
each chart band it has unit gradient, zero Hessian and zero time derivative. -/
theorem closedStrongLine_signed_coordinate_on_original_smooth_locus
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
          let D (k : A) := J k ×ˢ (W k : Set (K k.1).lim.Carrier)
          (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
          (∀ i, TimewiseTendsto (K i)) ∧
          ∃ (τ : ℕ → ℕ) (u : (R none).flow.SpaceTime → ℝ)
            (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ), StrictMono τ ∧
            ContinuousOn u (smoothSet C ∅ hI hIn hc) ∧
            (∀ z ∈ smoothSet C ∅ hI hIn hc, ∃ k : A, ∃ x : (K k.1).lim.Carrier,
              ∃ ht : (z.time : ℝ) ∈ (K k.1).lim.times, (z.time : ℝ) ∈ J k ∧
                (K k.1).lim.toSpaceTime (x, ⟨_,ht⟩) = z) ∧
            ∀ k : A, let φ := (K k.1).lim
              ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
              TendstoLocallyUniformlyOn (fun i => pullFun ((K k.1).chart (τ i))
                ((K k.1).toCarrier (τ i)) (fun z => y (X.seq (s (σ (τ i)))) 0 z.time z.point.val))
                (v k) atTop (D k) ∧
              ∀ t ∈ J k, ∀ x : W k, ∀ ht : t ∈ φ.times,
                u (φ.toSpaceTime (x.val, ⟨t,ht⟩)) = v k (t,x.val) ∧
                let m := (φ.metric t).restrictOpen (W k)
                let f (q : W k) := v k (t,q.val)
                normGradSqFun m f x = 1 ∧ hessTensorAt m f x = 0 ∧
                  HasDerivAt (fun r => v k (r,x.val)) 0 t := by
  classical
  intro H hsplit
  obtain ⟨y,hy,hfield⟩ :=
    closedStrongLine_rigid_field_on_countable_original_atlas hh g hg p hδ hlim hsplit
  refine ⟨y, hy, ?_⟩
  intro hN X a b hab hbh P
  obtain ⟨s,hs,htimes,hI,hIn,hc,σ,hσ,ι,hι,K,hA,cover,trans,kernels,times⟩ :=
    P.exists_countable_time_bands_on_original_smooth_locus X.allTimes
      (X.bounds _ Subset.rfl).concentrated hab hbh
  refine ⟨s, hs, hI, hIn, hc, σ, hσ, ι, hι, K, trans, kernels, times, ?_⟩
  let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
  let B (k : A) := K k.1
  let W (k : A) : Opens (B k).lim.Carrier := ⊤
  let J (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ)
  let D (k : A) := J k ×ˢ (W k : Set (B k).lim.Carrier)
  let : Countable A := hA
  let : ∀ k, Nonempty (W k) := fun k => ⟨⟨k.2.nonempty.some, mem_univ _⟩⟩
  let : ∀ k, SigmaCompactSpace (W k) := fun k => isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 (B k).lim.dim) (W k).isOpen)
  obtain ⟨τ,v,hτ,hlocal,_⟩ := hfield hN X s hs hbh htimes σ hσ A B W
    (fun k => k.2.outerLeft) (fun k => k.2.outerRight) (fun k => k.2.left)
    (fun k => k.2.right) (fun k => k.2.left_mem) (fun k => k.2.right_mem)
    (fun k => k.2.ordered) (fun k => k.2.before_pole) (fun k => k.2.in_chart)
  obtain ⟨u,hu,hval,_⟩ := closedLine_signed_coordinate_on_chart_images B D
    (fun k => isOpen_Ioo.prod (W k).isOpen)
    (fun n z => y (X.seq (s (σ n))) 0 z.time z.point.val) hτ v
    (fun k => (hlocal k).1.continuousOn) (fun k => (hlocal k).2.1)
  refine ⟨τ, u, v, hτ, hu.mono ?_, cover, ?_⟩
  · intro z hz
    obtain ⟨k,x,ht,hin,hx⟩ := cover z hz
    exact mem_iUnion.mpr ⟨k,(x,⟨_,ht⟩),⟨hin,mem_univ _⟩,hx⟩
  · intro k
    refine ⟨(hlocal k).1, (hlocal k).2.1, ?_⟩
    intro t ht x htime
    exact ⟨hval k (x.val,⟨t,htime⟩) ⟨ht,x.property⟩,(hlocal k).2.2.2 t ht x⟩

end RicciFlow.VolumeDichotomy
