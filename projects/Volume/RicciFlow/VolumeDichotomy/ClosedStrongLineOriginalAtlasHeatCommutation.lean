/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineSignedSliceAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedStrongLineSignedHeatCommutation
import RicciFlow.VolumeDichotomy.ClosedSignedChartHeatCommutation

/-! # Commutation on every earlier and later band of the chosen signed atlas -/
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

set_option maxHeartbeats 850000 in
-- The signed functions, metric comparisons and kernels must use one physical row sequence.
/-- Choose a compatible signed coordinate on all the bands at once. Heat
commutes with that direction on every pair whose later estimation interval
starts at or after the earlier test time. -/
theorem closedStrongLine_compact_heat_commutes_on_original_atlas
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
        ∃ v : ∀ k, ℝ × (K k).lim.Carrier → ℝ,
          (∀ k (t : ℝ), t ∈ Ioo (l k) (r k) → ∀ x : W k,
            let m := ((K k).lim.metric t).restrictOpen (W k)
            let u (z : W k) := v k (t,z.val)
            normGradSqFun m u x = 1 ∧ hessTensorAt m u x = 0 ∧
              HasDerivAt (fun q => v k (q,x.val)) 0 t) ∧
          (∀ i j t (x : W i) (z : W j), (t ∈ Ioo (l i) (r i)) → (t ∈ Ioo (l j) (r j)) →
            ∀ (hi : t ∈ (K i).lim.times) (hj : t ∈ (K j).lim.times),
              (K i).lim.toSpaceTime (x.val, ⟨t,hi⟩) = (K j).lim.toSpaceTime (z.val, ⟨t,hj⟩) →
                v i (t,x.val) = v j (t,z.val)) ∧
          ∀ i j {t d : ℝ}, t ∈ Ioo (l i) (r i) → d ∈ Ioo (l j) (r j) → t ≤ l₀ j →
            ∀ (ht : t ∈ (K i).lim.times) (hd : d ∈ (K j).lim.times)
              (U : Opens (K i).lim.Carrier) (V : Opens (K j).lim.Carrier),
              U ≤ W i → V ≤ W j → (U : Set (K i).lim.Carrier).Nonempty →
                (V : Set (K j).lim.Carrier).Nonempty →
                RegularChartSignedHeatCommutation (K i).lim (K j).lim ht hd U V
                  (fun z => v i (t,z)) (fun z => v j (d,z)) := by
  classical
  intro H hsplit
  obtain ⟨y,hy,atlas⟩ := closedStrongLine_signed_slice_jets_on_original_atlas
    hh g hg p hδ hlim hsplit
  refine ⟨y,hy,?_⟩
  intro hN X s hs P a b hbh htimes σ hσ ι _ K W _ _ l₀ r₀ l r hl hr hlr hrh wide
  obtain ⟨τ,v,hτ,jets,rigid,overlap⟩ := atlas hN X s hs hbh htimes σ hσ ι K W l₀ r₀ l r
    hl hr hlr hrh wide
  refine ⟨v,rigid,overlap,?_⟩
  intro i j t d ht hd sep hti hdj U V hU hV hu hv
  have time (k : ι) {q : ℝ} (hq : q ∈ Ioo (l k) (r k)) : q ∈ interior (K k).lim.times :=
    (isOpen_Ioo.subset_interior_iff.mpr (wide k))
      ⟨(hl k).1.trans hq.1, hq.2.trans (hr k).2⟩
  let B := ![K i,K j]
  obtain ⟨o,cm⟩ := P.original_window_comparisons_on_fixed_subsequence hbh htimes σ hσ B
  obtain ⟨c,cu,cs,ce⟩ := cm τ hτ 0 t (time i ht) U ⟨hu.choose,hu.choose_spec⟩
  obtain ⟨c',cv,cs',ce'⟩ := cm τ hτ 1 d (time j hd) V ⟨hv.choose,hv.choose_spec⟩
  let θ (n : ℕ) := n+o
  have hθ : StrictMono θ := fun _ _ h => Nat.add_lt_add_right h o
  have hi := jets i t ht c.domain (cu.le.trans hU) θ hθ c.embed (.of_forall ce)
  have hj := jets j d hd c'.domain (cv.le.trans hV) θ hθ c'.embed (.of_forall ce')
  rw [← cu,← cv]
  intro a₀ ha hc
  have ht' : t < d := sep.trans_lt ((hl j).1.trans hd.1)
  have hd' : d < h := hd.2.trans ((hr j).2.trans (hrh j))
  have same : c'.seq = c.seq := cs'.trans cs.symm
  have der := closedStrongLine_signed_heat_commutation_on_original_slices
    hh g hg p hlim y ht' hd' L X hN hy s hs hbh htimes σ hσ (K i) (τ ∘ θ) (hτ.comp hθ)
    (time i ht) hu.choose c cs ce (K j) hv.choose (time j hd) c' same ce'
    (hl j) (hr j) (hlr j) sep (hrh j) hd (wide j) a₀ (fun z => v i (t,z.val)) ha hc hi.1
    (by simpa only [cs] using hi.2.1) (by simpa only [cs] using hi.2.2)
    (fun z => v j (d,z.val)) hj.1 (by simpa only [cs'] using hj.2.1)
    (by simpa only [cs'] using hj.2.2)
  exact der

end RicciFlow.VolumeDichotomy
