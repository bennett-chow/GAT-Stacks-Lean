/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedEmbeddedKernelCompactMoments
import RicciFlow.VolumeDichotomy.ClosedMovingTimeKernelObservations
import RicciFlow.VolumeDichotomy.ClosedMovingPolePotentialProfiles

/-! # Actual compact moments of the distinguished terminal potential

These are the distinguished conjugate probabilities of the original rows and
of the given limit pair. No regular pole at time zero or transition-kernel
replacement is chosen. The continuous weighted profiles also handle zero
density and compact tests with positive boundary mass.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Both moments of the actual unit-age terminal potential converge on every
prescribed compact chart image. Local integrability of both limiting moments
is proved against the same distinguished probability used by the compact mass
comparison. The source rows and maps are literal input comparisons. -/
theorem original_strict_past_distinguished_unit_potential_moments
    (full : Q.times = Iic 0)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (hs : (-1 : ℝ) ∈ interior K.lim.times)
    (w : K.lim.Carrier)
    (c : RegularSliceComparison (K.lim.metric (-1)) w (fun i => P.metric i (-1))
      (P.sliceKernel (-1)) (fun B =>
        let τ : (P.originalOpenPairs none).times := ⟨-1, K.lim.times_subset (interior_subset hs)⟩
        let μ : Measure ((P.originalOpenPairs none).flow.Slice τ) :=
          (P.originalOpenPairs none).conjugate.probability τ
        μ.real (K.lim.slice ⟨-1, interior_subset hs⟩ '' B)))
    (hseq : c.seq = σ ∘ θ)
    (hem : ∀ i, ∃ hi : (-1 : ℝ) ∈ (K.chart (θ i)).times, ∀ y : c.domain,
      c.embed i y = ((K.chart (θ i)).slice ⟨-1, hi⟩ (K.toCarrier (θ i) y.val)).val)
    (D : Set c.domain) (hD : IsCompact D) :
    let R := P.originalOpenPairs none
    let hI := (P.original_strict_past_setting full hH).ordConnected_times none
    let τ : R.times := ⟨-1, K.lim.times_subset (interior_subset hs)⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    let e := K.lim.slice ⟨-1, interior_subset hs⟩ ∘ (Subtype.val : c.domain → K.lim.Carrier)
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - (-1)))
    let F (y : R.flow.Slice τ) := -Real.log (nonterminalDensity hI R.conjugate ⟨τ,y⟩) - A
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let f i := kernelPotential (P.metric (c.seq i)) (H (c.seq i)) (-1) 0 (P.pole (c.seq i))
    let ν i := P.sliceKernel (-1) (c.seq i)
    IntegrableOn F (e '' D) μ ∧ IntegrableOn (fun y => F y ^ 2) (e '' D) μ ∧
      Tendsto (fun i => ∫ y in c.embed i '' D, f i y ∂ν i) atTop
        (𝓝 (∫ y in e '' D, F y ∂μ)) ∧
      Tendsto (fun i => ∫ y in c.embed i '' D, f i y ^ 2 ∂ν i) atTop
        (𝓝 (∫ y in e '' D, F y ^ 2 ∂μ)) := by
  classical
  intro R hI τ μ e A F H f ν
  let : BorelSpace K.lim.Carrier := ⟨rfl⟩
  let : MeasurableSpace c.domain := borel c.domain
  let : BorelSpace c.domain := ⟨rfl⟩
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  let m := regularChartOpenVolume K.lim (-1) c.domain
  let : IsFiniteMeasureOnCompacts m :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts ((K.lim.metric (-1)).restrictOpen c.domain)
  let k (y : R.flow.Slice τ) := nonterminalDensity hI R.conjugate ⟨τ,y⟩
  let v (y : K.lim.Carrier) := nonterminalDensity hI R.conjugate
    (K.lim.toSpaceTime (y, ⟨-1, interior_subset hs⟩))
  have hopen : (-1 : ℝ) ∈ K.lim.openTimes := ⟨interior_subset hs,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have hmax := P.originalOpenPairs_no_greatest full none (-1)
  have emb := K.lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset hs)
  have he : MeasurableEmbedding e := emb.comp
    (c.domain.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel c.domain))
  have cont : Continuous (k ∘ e) :=
    (continuous_nonterminalDensity hI R.conjugate K.lim hopen hmax).comp continuous_subtype_val
  have nonneg (y : c.domain) : 0 ≤ k (e y) := nonterminalDensity_nonneg hI R.conjugate _
  have density : μ.comap e = m.withDensity (fun y => ENNReal.ofReal (k (e y))) :=
    comap_chart_density_on_open (K.lim.metric (-1)) c.domain μ emb
      (fun y => ENNReal.ofReal (v y))
      (comap_eq_withDensity_nonterminalDensity hI R.conjugate K.lim hopen hmax)
  have profiles := closedKernel_first_and_second_potential_profiles (Module.finrank ℝ E) (-1)
  let G (T z : ℝ) := -Real.log z -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (T - (-1)))
  let w₁ (q : ℝ × ℝ) := Real.negMulLog q.2 -
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (q.1 - (-1)))) * q.2
  let w₂ (q : ℝ × ℝ) := (-2 * (Real.sqrt q.2 * Real.log (Real.sqrt q.2)) -
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (q.1 - (-1)))) * Real.sqrt q.2) ^ 2
  have first := closedKernel_compact_image_observation m μ e he k cont nonneg density
    (G 0) (fun z => w₁ (0,z)) (profiles.2.1 0).1
    (fun z hz => (profiles.2.2 0 z hz).1) D hD
  have second := closedKernel_compact_image_observation m μ e he k cont nonneg density
    (fun z => (G 0 z)^2) (fun z => w₂ (0,z)) (profiles.2.1 0).2
    (fun z hz => (profiles.2.2 0 z hz).2) D hD
  have dens := P.original_strict_past_actual_density_converges full hH σ hσ K
  have hlocal := tendstoLocallyUniformlyOn_univ.mp
    (dens.comp (fun y : c.domain => ((-1 : ℝ),y.val)) (fun _ _ => hs)
      (continuous_const.prodMk continuous_subtype_val).continuousOn)
  have converge : TendstoLocallyUniformly
      (fun i y => P.sliceKernelDensity (-1) (c.seq i) (c.embed i y))
      (fun y : c.domain => v y.val) atTop := by
    intro U hU y
    obtain ⟨B, hB, close⟩ := hlocal U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hθ.tendsto_atTop.eventually close] with i hi y' hy
    obtain ⟨htime, hemb⟩ := hem i
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left htime,
      dite_eq_left (interior_subset hs), id_eq, v, R, hI, Option.map_none, hseq, hemb]
      using hi y' hy
  have source : ∀ᶠ i in atTop, Continuous (fun y => H (c.seq i) (P.pole (c.seq i)) 0 y (-1)) ∧
      ∀ y, 0 ≤ H (c.seq i) (P.pole (c.seq i)) 0 y (-1) := by
    refine Eventually.of_forall fun i => ?_
    let q := -((P.depth (c.seq i) : ℝ) + 1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth (c.seq i))]
    have hleft : q ≤ (-1 : ℝ) := by
      dsimp only [q]
      linarith [Nat.cast_nonneg (α := ℝ) (P.depth (c.seq i))]
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (c.seq i))
      ordConnected_Icc (P.ricciFlow (c.seq i)).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    exact ⟨(hK.smooth.contMDiff_spatial hleft (by norm_num) le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id), fun y =>
      (hK.positive (-1) 0 hleft (by norm_num) le_rfl (P.pole (c.seq i)) y).le⟩
  have one := closedKernel_observation_on_moving_compact_chart (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) (by norm_num : (-1 : ℝ) < 0) (fun _ => 0) tendsto_const_nhds
    (fun i => P.pole (c.seq i)) c.embed c.localDiffeo c.injective _ c.metric
    (fun y : c.domain => v y.val) source converge G w₁
    (fun z => (profiles.1 0 (by norm_num) z).1) (fun T _ => (profiles.2.1 T).1)
    (fun T _ z hz => (profiles.2.2 T z hz).1) hD
  have two := closedKernel_observation_on_moving_compact_chart (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) (by norm_num : (-1 : ℝ) < 0) (fun _ => 0) tendsto_const_nhds
    (fun i => P.pole (c.seq i)) c.embed c.localDiffeo c.injective _ c.metric
    (fun y : c.domain => v y.val) source converge (fun T z => (G T z)^2) w₂
    (fun z => (profiles.1 0 (by norm_num) z).2) (fun T _ => (profiles.2.1 T).2)
    (fun T _ z hz => (profiles.2.2 T z hz).2) hD
  exact ⟨first.1, second.1, first.2.symm ▸ one, second.2.symm ▸ two⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
