/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineOriginalAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalBandSignedSliceJets

/-! # Signed splitting jets on prescribed slice embeddings of the atlas -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator Function
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

attribute [local instance] borelOf

set_option maxHeartbeats 700000 in
-- The common extraction precedes the choice of slice, comparison domain, and further tail.
/-- A single signed field and subsequence on the original bands give all spatial
jets on their prescribed slice embeddings. Every further common subsequence
retains them and the signed limits agree on chart overlaps. -/
theorem closedStrongLine_signed_slice_jets_on_original_atlas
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
    ∀ (s : ℕ → ℕ) (hs : StrictMono s),
    let P := (X.closedNoncollapsedPresentation hh g hg p L hN).subsequence s hs.tendsto_atTop
    ∀ {a b : ℝ}, b ≤ h →
      (∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b) →
      ∀ (σ : ℕ → ℕ), StrictMono σ →
      ∀ (ι : Type*) [Countable ι]
        (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅)
        (W : ∀ k, Opens (K k).lim.Carrier) [∀ k, Nonempty (W k)] [∀ k, SigmaCompactSpace (W k)]
        (l₀ r₀ l r : ι → ℝ), (∀ k, l k ∈ Ioo (l₀ k) (r₀ k)) → (∀ k, r k ∈ Ioo (l₀ k) (r₀ k)) →
        (∀ k, l k < r k) → (∀ k, r₀ k < h) → (∀ k, Ioo (l₀ k) (r₀ k) ⊆ (K k).lim.times) →
        ∃ (τ : ℕ → ℕ) (v : ∀ k, ℝ × (K k).lim.Carrier → ℝ), StrictMono τ ∧
          (∀ k (t : ℝ), t ∈ Ioo (l k) (r k) → ∀ (U : Opens (K k).lim.Carrier), U ≤ W k →
            ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ (e : ℕ → U → N),
            (∀ᶠ i in atTop, ∃ ht : t ∈ ((K k).chart (τ (θ i))).times, ∀ x : U,
              e i x = (((K k).chart (τ (θ i))).slice ⟨t,ht⟩
                ((K k).toCarrier (τ (θ i)) x.val)).val) →
            let f i := y (X.seq (s (σ (τ (θ i))))) 0 t
            let u (x : U) := v k (t,x.val)
            ContMDiff (𝓡 (K k).lim.dim) 𝓘(ℝ) ∞ u ∧
              (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i)) ∧
              ∀ x : U, MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K k).lim.dim) x).target
                (fun i => scalarOnE (I := 𝓡 (K k).lim.dim) x (f i ∘ e i))
                (scalarOnE (I := 𝓡 (K k).lim.dim) x u)) ∧
          (∀ k (t : ℝ), t ∈ Ioo (l k) (r k) → ∀ x : W k,
            let m := ((K k).lim.metric t).restrictOpen (W k)
            let u (z : W k) := v k (t,z.val)
            normGradSqFun m u x = 1 ∧ hessTensorAt m u x = 0 ∧
              HasDerivAt (fun q => v k (q,x.val)) 0 t) ∧
          ∀ i j t (x : W i) (z : W j), (t ∈ Ioo (l i) (r i)) → (t ∈ Ioo (l j) (r j)) →
            ∀ (hi : t ∈ (K i).lim.times) (hj : t ∈ (K j).lim.times),
              (K i).lim.toSpaceTime (x.val, ⟨t,hi⟩) = (K j).lim.toSpaceTime (z.val, ⟨t,hj⟩) →
                v i (t,x.val) = v j (t,z.val) := by
  classical
  intro H hsplit
  obtain ⟨y,hy,field⟩ := closedStrongLine_rigid_field_on_countable_original_atlas
    hh g hg p hδ hlim hsplit
  refine ⟨y,hy,?_⟩
  intro hN X s hs P a b hbh htimes σ hσ ι _ K W _ _ l₀ r₀ l r hl hr hlr hrh wide
  obtain ⟨τ,v,hτ,hlocal,overlap⟩ := field hN X s hs hbh htimes σ hσ ι K W l₀ r₀ l r
    hl hr hlr hrh wide
  refine ⟨τ,v,hτ,?_,fun k => (hlocal k).2.2.2,overlap⟩
  intro k t ht U hU θ hθ e he
  let idx := X.seq ∘ s ∘ σ
  have hi : StrictMono idx := X.seq_strict.comp (hs.comp hσ)
  let f (i : ℕ) := y (idx i) 0
  have hwhole := closedStrongLine_eventually_contains_physical_band
    ((hl k).1.trans (hl k).2).le (hrh k) hlim
  have hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed (l₀ k) (r₀ k)
      ((hl k).1.trans (hl k).2).le) (leviCivitaFamily (P.metric (σ i))) (f i) := by
    filter_upwards [hi.tendsto_atTop.eventually hy, hi.tendsto_atTop.eventually hwhole]
      with i hm hb
    exact strongSplitting_component_classical_on_subband (g (idx i)) (p (idx i)) hm 0
      ((hl k).1.trans (hl k).2).le hb
  refine P.original_band_signed_jets_on_slice_embeddings htimes σ (K k) (τ ∘ θ)
    (hτ.comp hθ) (W k) (hl k) (hr k) (hlr k) (wide k) f hf (v k) (hlocal k).1 ?_ ?_
    t ht U hU e he
  · intro Z hZ z hz
    obtain ⟨B,hB,hclose⟩ := (hlocal k).2.1 Z hZ z hz
    exact ⟨B,hB,hθ.tendsto_atTop.eventually hclose⟩
  · intro c hc
    exact ((hlocal k).2.2.1 c hc).comp_subseq hθ

end RicciFlow.VolumeDichotomy
