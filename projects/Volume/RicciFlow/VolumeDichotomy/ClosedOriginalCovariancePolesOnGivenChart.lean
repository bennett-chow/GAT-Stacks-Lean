/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianChartPoles
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingObservableLaw
import RicciFlow.VolumeDichotomy.ClosedGaussianLawFromGoodPoles

import RicciFlow.VolumeDichotomy.ClosedGaussianMixedLimitEstimate

/-! # A single original sequence of poles for compact mixed heat comparison -/

noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Bamler.Entropy RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Choose the physical poles on the prescribed later comparison chart before choosing
an earlier compact function, a Fourier mode or a finite chart tail. The bound uses the
same sequence in the actual metric-flow correspondence. -/
theorem closedStrongLine_mixed_covariance_poles_on_native_chart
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
    ∀ (B : ConvergenceChart S maps ∅) (s : (S none).times) (t : B.lim.times)
      (_hst : s.val < t.val) (q : B.lim.Carrier),
    let b := B.lim.toSpaceTime (q,t)
    ∀ (v : B.lim.Carrier → ℝ), Continuous v →
    ∀ c : RegularSliceComparison (B.lim.metric t.val) q (fun i => P.metric i t.val)
        (P.sliceKernel t.val)
        (fun A => ((S none).conjugate.probability ⟨t.val,B.lim.times_subset t.property⟩ :
          Measure _).real (B.lim.slice t '' A)),
      c.seq = σ →
      (∀ i, ∃ ht : t.val ∈ (B.chart i).times, ∀ z : c.domain,
        c.embed i z = ((B.chart i).slice ⟨t.val,ht⟩ (B.toCarrier i z.val)).val) →
      TendstoLocallyUniformly (fun i => y (X.seq (σ i)) 0 t.val ∘ c.embed i)
        (v ∘ Subtype.val) atTop →
      ∃ xs : ∀ i, (S (some i)).flow.SpaceTime,
        maps.PointConvergesWithin (fun o => (extend b xs o).time)
          (fun o => (extend b xs o).point) ∅ ∧ (∀ i, ((xs i).time : ℝ) = t.val) ∧
        ∀ off : ℕ, let n i := X.seq (σ (i+off))
        let ν i := conjugateKernelMeasure (g (n i)) (H (n i)) (xs (i+off)).time
          (xs (i+off)).point.val s
        ∀ (f : ℕ → N → ℝ) (B C k θ A M D : ℝ),
          (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i) ∧ ∀ w, |f i w| ≤ B) →
          (∀ᶠ i in atTop, (∫ w, normGradSqFun (g (n i) s) (f i) w ∂ν i) ≤ C) →
          Tendsto (fun i => ∫ w, f i w ∂ν i) atTop (𝓝 A) →
          Tendsto (fun i => ∫ w, f i w*Real.cos (k*y (n i) 0 s w-θ) ∂ν i) atTop (𝓝 M) →
          Tendsto (fun i => ∫ w, |(g (n i) s).inner w (gradientFun (g (n i) s) (y (n i) 0 s) w)
            (gradientFun (g (n i) s) (f i) w)| ∂ν i) atTop (𝓝 D) →
          |A * (∫ v', Real.cos (k*v'-θ) ∂ProbabilityTheory.gaussianReal (v q)
            (2 * Real.toNNReal (t.val-s.val))) - M| ≤ 2*|k| * ((t.val-s.val)*D) := by
  classical
  intro H split hN X P σ hσ S maps B s t hst q b v cv c seq emb later
  let Q := S none
  have hth : t.val < h := (B.lim.times_subset t.property).1
  have acc : IsLeftAccumulationTime Q.times t.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := t.val-1) (by linarith)
      (fun r hr => (P.originalOpenPairs_times X.allTimes none).ge (hr.2.trans hth))
  obtain ⟨z,hz,lim⟩ := closedStrongLine_regular_point_mixed_limit_estimate hh g hg p hlim
    y Q B.lim t acc hst hth q X.seq X.seq_strict.tendsto_atTop split c ⟨q,c.contains⟩
  let xs (i : ℕ) : (S (some i)).flow.SpaceTime :=
    (B.chart i).toSpaceTime (B.toCarrier i (z i).val,⟨t.val,(emb i).choose⟩)
  have point := (B.convergesIff_self q t xs).mpr
    ⟨fun i => ((z i).val,t.val),.of_forall (fun i => ⟨(emb i).choose,t.property,rfl⟩),
      (continuous_subtype_val.continuousAt.tendsto.comp hz).prodMk_nhds tendsto_const_nhds⟩
  have phy (i : ℕ) : c.embed i (z i) = (xs i).point.val := (emb i).choose_spec _
  have tm (i : ℕ) : ((xs i).time : ℝ) = t.val := rfl
  have height := later.tendsto_comp (cv.comp continuous_subtype_val).continuousAt hz
  refine ⟨xs,point,tm,?_⟩
  intro off n ν f B' C k θ A M D smooth energy plain mixed dir
  let f' i := f (i-off)
  have tail {R : ℕ → Prop} (hR : ∀ᶠ i in atTop, R (i+off)) : ∀ᶠ i in atTop, R i := by
    rw [← map_add_atTop_eq_nat off]
    exact hR
  apply lim f' B' C k θ A M D (v q)
  · apply tail
    simpa only [f',Nat.add_sub_cancel] using smooth
  · apply tail
    simpa only [f',Nat.add_sub_cancel,n,ν,← seq,phy,tm] using energy
  · apply (tendsto_add_atTop_iff_nat off).mp
    simpa only [f',Nat.add_sub_cancel,n,ν,← seq,phy,tm] using plain
  · apply (tendsto_add_atTop_iff_nat off).mp
    simpa only [f',Nat.add_sub_cancel,n,ν,← seq,phy,tm] using mixed
  · apply (tendsto_add_atTop_iff_nat off).mp
    simpa only [f',Nat.add_sub_cancel,n,ν,← seq,phy,tm] using dir
  · simp only [seq]
    exact height

end RicciFlow.VolumeDichotomy
