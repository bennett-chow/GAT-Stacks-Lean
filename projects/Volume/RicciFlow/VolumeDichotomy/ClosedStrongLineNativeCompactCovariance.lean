/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactMixedHeatLift
import RicciFlow.VolumeDichotomy.ClosedOriginalCovariancePolesOnGivenChart
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingObservableLaw
import RicciFlow.VolumeDichotomy.ClosedGaussianLawFromGoodPoles

import RicciFlow.VolumeDichotomy.ClosedGaussianMixedLimitEstimate

/-! # Directional covariance for arbitrary native compact tests at a compared pole -/

noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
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

/-- For the prescribed signed coordinate, every compact test in the native earlier atlas
satisfies the Fourier covariance inequality against the actual later regular pole. -/
theorem closedStrongLine_compact_covariance_at_compared_regular_pole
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
      (hst : s.val < t.val) (q : B.lim.Carrier),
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
      ∀ {ι : Type*} (K : ι → ConvergenceChart S maps ∅),
      let n := Module.finrank ℝ E
      let V := P.originalAtlasSliceDomain σ K s n
      let F := (S none).flow
      let e (x : V) := SliceManifold.toSlice (F := F) s.2 x.val
      let G := (SliceManifold.metric F s n).restrictOpen V
      let μ := F.kernel s b.time hst.le b.point
      let _ : MeasurableSpace V := borel V
      ∀ (u : F.Slice s → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (u ∘ e) →
      μ (range e) = 1 →
      (∀ (j : ι) (hj : s.val ∈ interior (K j).lim.times) (_q : (K j).lim.Carrier)
        (r : ℕ → ℕ), StrictMono r → ∀ a : ℕ → (K j).lim.Carrier → N,
        (∀ᶠ i in atTop, ∃ hi : s.val ∈ ((K j).chart (r i)).times, ∀ x,
          a i x = (((K j).chart (r i)).slice ⟨s,hi⟩ ((K j).toCarrier (r i) x)).val) →
        let b := u ∘ (K j).lim.slice ⟨s,interior_subset hj⟩
        ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ b ∧ ∀ x,
          MapCInfConvergenceOnCompacts (extChartAt (𝓡 (K j).lim.dim) x).target
            (fun i => scalarOnE (I := 𝓡 (K j).lim.dim) x (y (X.seq (σ (r i))) 0 s ∘ a i))
            (scalarOnE (I := 𝓡 (K j).lim.dim) x b)) →
      ∀ (f : V → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      ∀ k θ : ℝ, let η := μ.comap e
        |(∫ x, f x ∂η) * (∫ v', Real.cos (k*v'-θ) ∂ProbabilityTheory.gaussianReal (v q)
          (2 * Real.toNNReal (t.val-s.val))) - ∫ x, f x*Real.cos (k*u (e x)-θ) ∂η| ≤
          (2 * |k| * (t.val-s.val)) * ∫ x, |G.inner x (gradientFun G (u ∘ e) x)
            (gradientFun G f x)| ∂η := by
  classical
  intro H split hN X P σ hσ S maps B s t hst q b v cv c seq emb later ι K n V F e G μ _ u su
    mass jets f sf cf k θ η
  have conc := (X.bounds _ Subset.rfl).concentrated
  let : SigmaCompactSpace (SliceManifold (P.originalOpenPairs none).flow (s : ℝ) n) :=
    SliceManifold.sigmaCompactSpace
    ((P.original_strict_past_setting X.allTimes conc).ordConnected_times none)
    (P.originalOpenPairs_nontrivial X.allTimes none)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) V.isOpen)
  let : BorelSpace V := ⟨rfl⟩
  have en := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F) s.2
    (NeZero.ne (Module.finrank ℝ E))).comp V.isOpenEmbedding'
  have em : MeasurableEmbedding e := en.measurableEmbedding
  let : IsProbabilityMeasure μ := (F.kernelProbability s b.time hst.le b.point).property
  have mape : η.map e = μ := (em.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one em.measurableSet_range).mpr mass))
  have pull (a : V → ℝ) : (∫ z, e.extend a 0 z ∂μ) = ∫ z, a z ∂η := by
    rw [← mape,em.integral_map]
    simp only [em.injective.extend_apply]
  obtain ⟨xs,conv,_,est⟩ := closedStrongLine_mixed_covariance_poles_on_native_chart
    hh g hg p hlim y split hN X σ hσ B s t hst q v cv c seq emb later
  let Y i := y (X.seq (σ i)) 0 s
  have sy : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y i) := by
    have late := (X.seq_strict.comp hσ).tendsto_atTop
    filter_upwards [late.eventually split,late.eventually
      (closedStrongLine_eventually_contains_physical_band hst.le (B.lim.times_subset t.2).1 hlim)]
      with i row band
    exact contMDiffOn_univ.mp ((row.smooth 0).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun _ _ => ⟨band (left_mem_Icc.mpr hst.le),mem_univ _⟩))
  obtain ⟨off,ψ,B',C,smooth,bound,transport⟩ := P.original_compact_test_mixed_heat_and_directional
    X.allTimes conc σ hσ K s u Y su sy jets f sf cf
  let r (i : ℕ) := i + off
  have prob := P.original_moving_pole_transition_probability σ r hσ (strictMono_id.add_const off)
    s b xs ∅ conv hst
  obtain ⟨mixed,dir⟩ := transport b xs ∅ conv hst
  have plain := mixed (fun _ => (1 : ℝ)) uniformContinuous_const
  simp only [mul_one] at plain
  rw [pull f] at plain
  let χ (w : ℝ) := Real.cos (k*w-θ)
  have cχ : UniformContinuous χ := Real.lipschitzWith_cos.uniformContinuous.comp
    (((lipschitzWith_smul k (β := ℝ)).uniformContinuous).sub uniformContinuous_const)
  have mix := mixed χ cχ
  rw [pull] at mix dir
  rw [mul_assoc (2 * |k|)]
  exact est off ψ B' C k θ _ _ _ (.of_forall smooth)
    ((bound.and prob).mono fun _ hi => hi.1 _ hi.2) plain mix dir

end RicciFlow.VolumeDichotomy
