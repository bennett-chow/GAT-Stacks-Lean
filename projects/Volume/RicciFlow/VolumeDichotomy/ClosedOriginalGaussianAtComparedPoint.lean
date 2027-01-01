/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianChartPoles
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingObservableLaw
import RicciFlow.VolumeDichotomy.ClosedGaussianLawFromGoodPoles

/-! # The actual two-time Gaussian marginal at a compared regular point -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open RicciFlow.Bamler.Entropy RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- At a later point of the prescribed chart the earlier physical transition
row pushes forward under the height to the Gaussian centered at its later
height. Both height limits must come from the same original splitting maps. -/
theorem closedStrongLine_gaussian_law_at_compared_regular_point
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier) (p : ℕ → N)
    {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ) (_ : StrictMono σ),
    let S o := P.originalOpenPairs (Option.map σ o)
    let maps := P.originalOpenComparison.reindex (Option.map σ)
    ∀ {ι : Type*} (K : ι → ConvergenceChart S maps ∅) (B : ConvergenceChart S maps ∅)
      (s : (S none).times) (hs : ∀ j, s.val ∈ interior (K j).lim.times)
      (t : B.lim.times) (_ht : t.val ∈ interior B.lim.times) (hst : s.val < t.val)
      (q : B.lim.Carrier),
    let Q := S none
    let e j := (K j).lim.slice ⟨s.val,interior_subset (hs j)⟩
    let b := B.lim.toSpaceTime (q,t)
    let μ := Q.flow.kernel s b.time hst.le b.point
    μ (⋃ j, range (e j)) = 1 →
    ∀ (w : Q.flow.Slice s → ℝ) (v : B.lim.Carrier → ℝ)
      (row : ∀ j, ℕ → (K j).lim.Carrier → N),
      (∀ j, ∀ᶠ i in atTop, ∃ h : s.val ∈ ((K j).chart i).times, ∀ z,
        row j i z = (((K j).chart i).slice ⟨s.val,h⟩ ((K j).toCarrier i z)).val) →
      (∀ j, Continuous (w ∘ e j)) →
      (∀ j, TendstoLocallyUniformly (fun i => y (X.seq (σ i)) 0 s.val ∘ row j i)
        (w ∘ e j) atTop) → Continuous v →
    ∀ c : RegularSliceComparison (B.lim.metric t.val) q (fun i => P.metric i t.val)
        (P.sliceKernel t.val)
        (fun A => (Q.conjugate.probability ⟨t.val,B.lim.times_subset t.property⟩ : Measure _).real
          (B.lim.slice t '' A)), c.seq = σ →
      (∀ i, ∃ hi : t.val ∈ (B.chart i).times, ∀ z : c.domain,
        c.embed i z = ((B.chart i).slice ⟨t.val,hi⟩ (B.toCarrier i z.val)).val) →
      TendstoLocallyUniformly (fun i => y (X.seq (σ i)) 0 t.val ∘ c.embed i)
        (v ∘ Subtype.val) atTop →
      μ.map w = ProbabilityTheory.gaussianReal (v q) (2 * Real.toNNReal (t.val-s.val)) := by
  classical
  intro H split hN X P σ hσ S maps ι K B s hs t ht hst q Q e b μ full w v row actual cw
    earlier cv c seq emb later
  let : BorelSpace N := ⟨rfl⟩
  have hQ := X.allTimes
  have conc := (X.bounds _ Subset.rfl).concentrated
  have hth : t.val < h := (B.lim.times_subset t.property).1
  have acc : IsLeftAccumulationTime Q.times t.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := t.val-1) (by linarith)
      (fun r hr => (P.originalOpenPairs_times hQ none).ge (hr.2.trans hth))
  obtain ⟨z,hz,good⟩ := closedStrongLine_exists_gaussian_poles_on_chart hh g hg p hlim y
    Q B.lim t acc hst hth q X.seq X.seq_strict.tendsto_atTop split c ⟨q,c.contains⟩
  let xs (i : ℕ) : (S (some i)).flow.SpaceTime :=
    (B.chart i).toSpaceTime (B.toCarrier i (z i).val,⟨t.val,(emb i).choose⟩)
  have point := (B.convergesIff_self q t xs).mpr
    ⟨fun i => ((z i).val,t.val),.of_forall (fun i => ⟨(emb i).choose,t.property,rfl⟩),
      (continuous_subtype_val.continuousAt.tendsto.comp hz).prodMk_nhds tendsto_const_nhds⟩
  have phy (i : ℕ) : c.embed i (z i) = (xs i).point.val := (emb i).choose_spec _
  have height := later.tendsto_comp (cv.comp continuous_subtype_val).continuousAt hz
  have band := closedStrongLine_eventually_contains_physical_band hst.le hth hlim
  have smooth : ∀ᶠ i in atTop, Continuous (y (X.seq (σ i)) 0 s.val) := by
    have late := (X.seq_strict.comp hσ).tendsto_atTop
    filter_upwards [late.eventually split,late.eventually band] with i hi inc
    apply continuousOn_univ.mp
    exact (hi.smooth 0).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨inc (left_mem_Icc.mpr hst.le),mem_univ _⟩)
  have tests := P.original_moving_pole_observable_law_on_full_atlas hQ conc σ hσ K s hs
    b xs ∅ point hst full row actual w (fun i => y (X.seq (σ i)) 0 s.val) cw smooth earlier
  let : IsProbabilityMeasure μ := (Q.flow.kernelProbability s b.time hst.le b.point).property
  refine closedLine_height_law_of_good_poles μ
    (fun i => conjugateKernelMeasure (g (X.seq (σ i))) (H (X.seq (σ i))) t.val
      (c.embed i (z i)) s.val) w (fun i => y (X.seq (σ i)) 0 s.val) tests.1 ?_ hst.le
    (fun i => y (X.seq (σ i)) 0 t.val (c.embed i (z i))) height ?_
  · intro ψ
    exact (tests.2 ψ).congr (fun i => by rw [phy i]; rfl)
  · intro k θ
    let err (n : ℕ) (b : N) := ENNReal.ofReal
      |(∫ a, Real.cos (k*a-θ) ∂ProbabilityTheory.gaussianReal (y n 0 t.val b)
        (2 * Real.toNNReal (t.val-s.val))) -
        ∫ x, Real.cos (k*y n 0 s.val x-θ) ∂conjugateKernelMeasure (g n) (H n) t.val b s.val|
    apply (good k θ).congr
    intro i
    exact congrArg (fun n => err (X.seq n) (c.embed i (z i))) (congrFun seq i)


end RicciFlow.VolumeDichotomy
