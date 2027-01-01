/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalHomothetiesOnFullMassAtlas
import RicciFlow.VolumeDichotomy.ClosedHeatTransportOnRegularHomotheties

/-! # Kernel covariance on the complete slices of the prescribed closed limit -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature Bamler Bamler.SmoothFlow Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One physical subsequence and atlas suffice for all regular dilations. Metric and
two-point density scaling on the chart imply both complete-slice homotheties and
transport of the ambient transition measures, even at poles outside the charts. -/
theorem exists_original_atlas_with_heat_covariant_regular_dilations
    (full : Q.times = Iic h) (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      let τ (s : Iio h) : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
      let F := (P.originalOpenPairs none).flow
      let V (s : Iio h) := P.originalAtlasSliceDomain σ K s 4
      let g (s : Iio h) := (SliceManifold.metric F s 4).restrictOpen (V s)
      let e (s : Iio h) (x : V s) : Q.flow.Slice (τ s) :=
        SliceManifold.toSlice (F := F) (show (s : ℝ) ∈ (P.originalOpenPairs none).times from
          ⟨s.2,(τ s).2⟩) x.val
      let openTime (s : Iio h) : (P.originalOpenPairs none).times := ⟨s,s.2,(τ s).2⟩
      ∀ (s t s' t' : Iio h) (st : s < t) (st' : s' < t') (c : ℝ≥0) (hc : 0 < c)
        (D : V s ≃ₘ⟮𝓡 4, 𝓡 4⟯ V s') (B : V t ≃ₘ⟮𝓡 4, 𝓡 4⟯ V t'),
        let a := (c : ℝ)^2
        let pos := sq_pos_of_pos (NNReal.coe_pos.mpr hc)
        Diffeomorph.pullbackMetricCross (g s') D = scaleMetric a pos (g s) →
        Diffeomorph.pullbackMetricCross (g t') B = scaleMetric a pos (g t) →
        (∀ (p : V t) (y : V s), F.regularPartHeatKernel ⟨openTime t,e t p⟩ (y.val : F.regularPart) =
          (c : ℝ)^4 * F.regularPartHeatKernel ⟨openTime t',e t' (B p)⟩
            ((D y).val : F.regularPart)) →
        ∃ (φ : Q.flow.Slice (τ s) → Q.flow.Slice (τ s'))
          (ψ : Q.flow.Slice (τ t) → Q.flow.Slice (τ t')),
          (∀ y, φ (e s y) = e s' (D y)) ∧ (∀ p, ψ (e t p) = e t' (B p)) ∧
          (∀ x y, dist (φ x) (φ y) = c * dist x y) ∧ (∀ x y, dist (ψ x) (ψ y) = c * dist x y) ∧
          Surjective φ ∧ Surjective ψ ∧
          ∀ p, (Q.flow.kernel (τ s) (τ t) st.le p).map φ =
            Q.flow.kernel (τ s') (τ t') st'.le (ψ p) := by
  obtain ⟨σ,hσ,ι,cnt,K,tr,hk,tw,data⟩ :=
    P.exists_original_full_mass_atlas_extending_regular_homotheties full dim pole conc
      future h17 hthree
  refine ⟨σ,hσ,ι,cnt,K,tr,hk,tw,?_⟩
  intro τ F V g e openTime s t s' t' st st' c hc D B a pos metric metric' density
  obtain ⟨φ,agree,sc,sur,_⟩ := data.2 s s' c hc D metric
  obtain ⟨ψ,agree',sc',sur',_⟩ := data.2 t t' c hc B metric'
  refine ⟨φ,ψ,agree,agree',sc,sc',sur,sur',?_⟩
  have ct : Continuous φ :=
    (LipschitzWith.of_dist_le_mul (K := c) fun x y => (sc x y).le).continuous
  have ct' : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := c) fun x y => (sc' x y).le).continuous
  have ord := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
  have non := P.originalOpenPairs_nontrivial full none
  have past : ∀ t ∈ (P.originalOpenPairs none).times,
      ∃ s ∈ (P.originalOpenPairs none).times, s < t := by
    rw [P.originalOpenPairs_times full none]
    intro z hz
    exact ⟨z-1,show z-1 < h by linarith only [show z < h from hz],by linarith⟩
  let count (r : Iio h) : SecondCountableTopology (SliceManifold F r 4) :=
    SliceManifold.secondCountableTopology ord non
  let localCompact (r : Iio h) : LocallyCompactSpace (V r) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) (V r)
  have transport := kernel_transport_of_regular_homothety_density (F := F) ord non past
    (openTime s) (openTime t) (openTime s') (openTime t') st st' 4 (V s) (V s') D
    (NNReal.coe_pos.mpr hc) metric φ ψ ct ct' (e t) (data.1 t).1 (funext agree)
    (fun p => (data.1 s).2.2 (τ t) st (e t p))
    (fun p => (data.1 s').2.2 (τ t') st' (ψ (e t p))) (fun p y => by
      rw [agree']
      exact density p y)
  exact transport

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
