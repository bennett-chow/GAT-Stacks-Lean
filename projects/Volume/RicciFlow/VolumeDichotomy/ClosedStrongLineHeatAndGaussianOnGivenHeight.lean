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

import RicciFlow.VolumeDichotomy.ClosedStrongLineGaussianOnAncientAtlas

/-! # Heat commutation and Gaussian laws of a single extracted coordinate -/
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

set_option maxHeartbeats 1400000 in
-- The two prescribed comparison charts have different carriers and time windows.
/-- Obtain two-time Gaussian laws and signed heat commutation using the same prescribed
closed splitting coordinate, subsequence and chart limit. -/
theorem closedStrongLine_gaussian_and_heat_for_prescribed_height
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
        (∀ b : ι, ∀ (t : (K b).lim.times), t.val ∈ interior (K b).lim.times →
          ∀ (p₀ : (K b).lim.Carrier) (s : (P.originalOpenPairs none).times) (hst : s.val < t.val),
            let Q := P.originalOpenPairs none
            let z := (K b).lim.toSpaceTime (p₀,t)
            let μ := Q.flow.kernel s z.time hst.le z.point
            μ (⋃ j : {i // s.val ∈ interior (K i).lim.times},
              range ((K j.val).lim.slice ⟨s.val,interior_subset j.property⟩)) = 1 →
              μ.map (fun a => u ⟨s,a⟩) = ProbabilityTheory.gaussianReal (u z)
                (2 * Real.toNNReal (t.val - s.val))) ∧
        ∀ i j {s d : ℝ}, s < d → ∀ (hs : s ∈ interior (K i).lim.times)
          (hd : d ∈ interior (K j).lim.times) (U : Opens (K i).lim.Carrier)
          (V : Opens (K j).lim.Carrier),
          (U : Set (K i).lim.Carrier).Nonempty → (V : Set (K j).lim.Carrier).Nonempty →
          RegularChartSignedHeatCommutation (K i).lim (K j).lim (interior_subset hs)
            (interior_subset hd) U V
            (fun x => u ((K i).lim.toSpaceTime (x, ⟨s, interior_subset hs⟩)))
            (fun x => u ((K j).lim.toSpaceTime (x, ⟨d, interior_subset hd⟩))) := by
  classical
  intro H hy hN X P σ hσ ι _ K A D F S τ u v hτ bands
  refine ⟨closedStrongLine_gaussian_for_convergent_signed_height hh g hg p hlim y hy hN
    X σ hσ ι K τ hτ u v (fun k => ⟨(bands k).1.continuousOn,(bands k).2.1,(bands k).2.2.2⟩),?_⟩
  intro i j s d hsd hs hd U V hU hV
  have hdh : d < h := ((K j).lim.times_subset (interior_subset hd)).1
  obtain ⟨a, ha⟩ := exists_originalChartTimeWindow (K i).lim hU.choose hs (hsd.trans hdh)
  obtain ⟨b, hsep, hb⟩ := exists_originalChartTimeWindow_after (K j).lim hV.choose hsd hd hdh
  let k : A := ⟨i, a⟩
  let l : A := ⟨j, b⟩
  have eqs : (fun x => u ((K i).lim.toSpaceTime (x, ⟨s, interior_subset hs⟩))) =
      fun x => v k (s,x) := funext fun _ => (bands k).2.2.2 _ ⟨ha, mem_univ _⟩
  have eqd : (fun x => u ((K j).lim.toSpaceTime (x, ⟨d, interior_subset hd⟩))) =
      fun x => v l (d,x) := funext fun _ => (bands l).2.2.2 _ ⟨hb, mem_univ _⟩
  rw [eqs, eqd]
  let charts := ![K i, K j]
  obtain ⟨o, compare⟩ := P.original_strict_past_comparisons_on_fixed_subsequence
    X.allTimes (X.bounds _ Subset.rfl).concentrated σ hσ charts
  obtain ⟨c, cu, cs, ce⟩ := compare τ hτ 0 s hs U ⟨hU.choose, hU.choose_spec⟩
  obtain ⟨c', cv, cs', ce'⟩ := compare τ hτ 1 d hd V ⟨hV.choose, hV.choose_spec⟩
  let θ (i : ℕ) := i + o
  have hθ : StrictMono θ := fun _ _ lt => Nat.add_lt_add_right lt o
  let f (i : ℕ) := y (X.seq (σ i)) 0
  have slice (k : A) (t : ℝ) (ht : t ∈ Ioo (k.2.left : ℝ) (k.2.right : ℝ))
      (W : Opens (K k.1).lim.Carrier) (e : ℕ → W → N)
      (he : ∀ i, ∃ ht : t ∈ ((K k.1).chart (τ (θ i))).times, ∀ z : W,
        e i z = (((K k.1).chart (τ (θ i))).slice ⟨t, ht⟩ ((K k.1).toCarrier (τ (θ i)) z.val)).val) :
      ContMDiff (𝓡 (K k.1).lim.dim) 𝓘(ℝ) ∞ (fun x : W => v k (t,x.val)) ∧
        (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f (τ (θ i)) t)) ∧
        ∀ x : W, MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K k.1).lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 (K k.1).lim.dim) x (f (τ (θ i)) t ∘ e i))
          (scalarOnE (I := 𝓡 (K k.1).lim.dim) x (fun z : W => v k (t,z.val))) := by
    have whole := closedStrongLine_eventually_contains_physical_band
      (k.2.left_mem.1.trans k.2.left_mem.2).le k.2.before_pole hlim
    have hi := (X.seq_strict.comp hσ).tendsto_atTop
    have hf : ∀ᶠ i in atTop,
        IsHeatOn (RealTimeInterval.closed k.2.outerLeft k.2.outerRight
          (k.2.left_mem.1.trans k.2.left_mem.2).le) (leviCivitaFamily (P.metric (σ i))) (f i) := by
      filter_upwards [hi.eventually hy, hi.eventually whole] with i hmap hband
      exact strongSplitting_component_classical_on_subband (g (X.seq (σ i))) (p (X.seq (σ i)))
        hmap 0 (k.2.left_mem.1.trans k.2.left_mem.2).le hband
    refine P.original_strict_past_signed_jets_on_slice_embeddings σ (K k.1) (τ ∘ θ)
      (hτ.comp hθ) ⊤ k.2.left_mem k.2.right_mem k.2.ordered k.2.in_chart f hf (v k)
      (bands k).1 ?_ ?_ t ht W le_top e (.of_forall he)
    · intro Z hZ x hx
      obtain ⟨O, hO, hclose⟩ := (bands k).2.1 Z hZ x hx
      exact ⟨O, hO, hθ.tendsto_atTop.eventually hclose⟩
    · intro ψ hψ
      exact ((bands k).2.2.1 ψ hψ).comp_subseq hθ
  have early := slice k s ha c.domain c.embed ce
  have late := slice l d hb c'.domain c'.embed ce'
  rw [← cu, ← cv]
  intro test smooth compact
  exact closedStrongLine_signed_heat_commutation_on_ancient_slices hh g hg p hlim y hsd hdh L X
    hN hy σ hσ (K i) (τ ∘ θ) (hτ.comp hθ) hs hU.choose c cs ce (K j) hV.choose hd c'
    (cs'.trans cs.symm) ce' b.left_mem b.right_mem b.ordered hsep.le b.before_pole hb b.in_chart
    test (fun x => v k (s,x.val)) smooth compact early.1
    (by simpa only [cs, f] using early.2.1) (by simpa only [cs, f] using early.2.2)
    (fun x => v l (d,x.val)) late.1 (by simpa only [cs', f] using late.2.1)
    (by simpa only [cs', f] using late.2.2)

end RicciFlow.VolumeDichotomy
