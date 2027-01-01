/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChart
import RicciFlow.Analysis.Manifold.PulledBackGramDensity

/-! # The slice test convergence child, dimension `n`, over named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGluePotentialTestsGen_of_children` proves the frozen
`RowSliceGluePotentialTestsStatementGen E n k Δ` (`RowSliceGenGluePotentialChart.lean`) over
three named children:

* `ChartGramParamDensityStatement` (generic, `PulledBackMeasureTests.lean`): uniform convergence
  of the pulled back metrics on unit vectors in a chart gives uniform convergence of the
  parametric volume densities `√det((Fᵢ ∘ c⁻¹ ∘ e)^* gᵢ) → √det((c⁻¹)^* g₀) ∘ e`;
* `RowSliceGlueMetricStatementGen E n k Δ` (the slice metric child of
  `RowSliceGenRegularConvergenceGlue.lean`, already in the tree): the slices of the maps pull
  back the row metrics at `tᵢ + σ` to the slice metric, in every chart;
* `RowSliceGluePotentialTestsDensityStatementGen E n k Δ` (below): the row conjugate kernels at
  `tᵢ`, read along the slices `ψᵢ(·, -a)`, converge to `v^∞` uniformly on compacta of `ℛ_{-a}`.

*Proved here.* For `tᵢ < 0` the conjugate measure is `Kᵢ(·, tᵢ) dgᵢ(tᵢ)`
(`conjugateKernelMeasure_of_lt`). The slice domains `(Uᵢ)_{-a}` are open and exhaust `ℛ_{-a}`
(`exhausts`, `ℛ_{-a} ⊆ ℛ*`), the slices are smooth (`slice_smooth`) and injective (`injOn`),
hence measurable embeddings, and the kernels are continuous before the pole time
(`IsEvolvingHeatKernel.smooth`) once `tᵢ > b`. The metric child at `σ = 0`, `p = 0` gives
the Gram convergence on unit vectors, so the generic theorem
`tendsto_integral_pullback_withDensity` (partition of unity, area formula, uniform
convergence) applies with `ρ₀ = v^∞`, smooth on the slice (`contMDiff_sliceLimitDensityGen`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.PulledBackTests RicciFlow.Analysis.Manifold.ParamDensityTransfer
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **`C⁰` map convergence is uniform convergence.** -/
theorem tendstoUniformlyOn_of_mapCPConvergenceOn_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} {Φ : ℕ → V → ℝ} {Φ₀ : V → ℝ}
    (h : MapCPConvergenceOn K 0 Φ Φ₀) : TendstoUniformlyOn Φ Φ₀ atTop K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨k0, hk0⟩ := h (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨k0, fun k hk x hx => ?_⟩
  have h1 := hk0 k hk 0 le_rfl x hx
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at h1
  rw [dist_comm, dist_eq_norm]
  linarith

/-! ## The density child -/

variable (E) in
/-- **Child (uniform convergence of the slice densities, dimension `n`).** In the situation of
`RowSliceGluePotentialTestsStatementGen`, the row conjugate kernels `Kᵢ(pᵢ, 0; ·, tᵢ)` read
along the slices `ψᵢ(·, -a)` of the maps converge to `v^∞` uniformly on every compact subset of
`ℛ_{-a}`.

Why it is true (Bamler II Theorem 9.31(a), (f); Bamler III l.4552–4561): a compact
`K ⊆ ℛ_{-a}` is covered by finitely many compact pieces `ι_φ(c'⁻¹ Kⱼ)` of regular-chart
slices. On each piece, the `C⁰` parts of the two children of
`RowSliceGluePotentialRegularChartStatementGen` (`RowSliceGenGluePotentialChartProof.lean`)
give `Kᵢ(Fᵢ ·, tᵢ) - Kᵢ(Fᵢ ·, -a) → 0` (time variation; `tᵢ → -a` and the parabolic estimates
for `□* Kᵢ = 0`) and `Kᵢ(Fᵢ ·, -a) → v^∞` (`density_joint`, `density_eq`) uniformly. -/
def RowSliceGluePotentialTestsDensityStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), ∀ hR : R.times = Iic 0,
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ K : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K →
    TendstoUniformlyOn
      (fun i x => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
        (D.sliceChartGen a n i x) (t (φ (κ i))))
      (fun x => limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n x)) atTop K

/-! ## The parent -/

/-- **The slice test convergence child, dimension `n`, over its children.** -/
theorem rowSliceGluePotentialTestsGen_of_children {n k Δ : ℕ}
    (hgram : ChartGramParamDensityStatement.{uE, 0, u, u})
    (hmetric : RowSliceGlueMetricStatementGen.{u} E n k Δ)
    (hdens : RowSliceGluePotentialTestsDensityStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialTestsStatementGen.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem w hw0 hw1
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n) :=
    sliceManifold_sigmaCompactSpace_gen hR (-a) n
  let _ : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
  have _ : BorelSpace (MetricFlow.SliceManifold R.flow (-a) n) := ⟨rfl⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact hdim
  -- the conjugate measures
  have htlt : ∀ i, t i < (X i).time := fun i => by linarith [(hage i).1]
  have hmeas : ∀ i, conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
      (X (φ (κ i))).kernel (X (φ (κ i))).time (X (φ (κ i))).data.basepoint (t (φ (κ i))) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ (κ i))).data.M
        ((X (φ (κ i))).data.S.base.metric (t (φ (κ i))))).withDensity fun y =>
          ENNReal.ofReal ((X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint
            (X (φ (κ i))).time y (t (φ (κ i)))) :=
    fun i => conjugateKernelMeasure_of_lt _ _ (htlt _) _
  -- the slice domains and maps
  have hcont := (isEmbedding_sliceInclusionGen R.flow (-a) n).continuous
  have hopen : ∀ i, IsOpen (D.sliceDomainGen a n i) := fun i => (D.domain_open i).preimage hcont
  have htw : ∀ z : MetricFlow.SliceManifold R.flow (-a) n,
      ((sliceInclusionGen R.flow (-a) n z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hsmooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (D.sliceChartGen a n i)
      (D.sliceDomainGen a n i) := by
    intro i z hz
    have hta := z.mem_openTimes_regularChartAt
    have hdz := z.dim_regularChartAt
    have hU : IsOpen (z.regularChartAt.toSliceManifold hta hdz ⁻¹' D.sliceDomainGen a n i) :=
      (hopen i).preimage (z.regularChartAt.continuous_toSliceManifold hta hdz)
    have hpz : z.pointAt ∈
        z.regularChartAt.toSliceManifold hta hdz ⁻¹' D.sliceDomainGen a n i := by
      rw [mem_preimage, MetricFlow.SliceManifold.toSliceManifold_pointAt]
      exact hz
    have h2 : ContMDiffAt (𝓡 z.regularChartAt.dim) 𝓘(ℝ, E) ∞
        (D.sliceChartGen a n i ∘ z.regularChartAt.toSliceManifold hta hdz) z.pointAt :=
      ((D.slice_smooth z.regularChartAt i (-a) hta.1).mono fun _ hy => hy).contMDiffAt
        (hU.mem_nhds hpz)
    have h3 := MetricFlow.SliceManifold.contMDiffAt_of_comp_toSliceManifold _ hta hdz h2
    rw [MetricFlow.SliceManifold.toSliceManifold_pointAt] at h3
    exact h3.contMDiffWithinAt
  have hinj : ∀ i,
      Function.Injective ((D.sliceDomainGen a n i).domRestrict (D.sliceChartGen a n i)) := by
    rintro i ⟨z, hz⟩ ⟨w, hw⟩ h
    have he := D.injOn i _ hz _ hw ((htw z).trans (htw w).symm) h
    exact Subtype.ext ((isEmbedding_sliceInclusionGen R.flow (-a) n).injective he)
  have hemb : ∀ i,
      MeasurableEmbedding ((D.sliceDomainGen a n i).domRestrict (D.sliceChartGen a n i)) := by
    intro i
    have _ : SigmaCompactSpace (D.sliceDomainGen a n i) :=
      MetricFlow.SliceManifold.sigmaCompactSpace_opens (by rw [hR]; exact ordConnected_Iic)
        (by rw [hR]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
        ⟨_, hopen i⟩
    exact measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      (hsmooth i).continuousOn.domRestrict (hinj i)
  have hexh : ∀ K : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K →
      ∀ᶠ i in atTop, K ⊆ D.sliceDomainGen a n i := by
    intro K hK
    filter_upwards [D.exhausts _ (hK.image hcont) (by rintro _ ⟨z, -, rfl⟩; exact hmem z)]
      with i hi
    exact fun z hz => hi ⟨z, hz, rfl⟩
  -- continuity of the kernels before the pole time
  have hφκ : Tendsto (fun i => φ (κ i)) atTop atTop := (hφ.comp hκ).tendsto_atTop
  have htT : Tendsto (fun i => t (φ (κ i))) atTop (𝓝 (-a)) := by
    refine ((hA.comp hφκ).neg).congr fun i => ?_
    simp [htime]
  have hstart : ∀ i, M ≤ κ i → (X (φ (κ i))).kernelStart < b := by
    intro i hMi
    have h1 := hlt (κ i - M)
    rw [Nat.sub_add_cancel hMi, hrows.limitRow_shiftStart (htime _)] at h1
    exact h1
  have hκM : ∀ᶠ i in atTop, M ≤ κ i := hκ.tendsto_atTop.eventually (eventually_ge_atTop M)
  have htb : ∀ᶠ i in atTop, b < t (φ (κ i)) := htT.eventually (lt_mem_nhds hb)
  have hρ : ∀ᶠ i in atTop, Continuous fun y : (X (φ (κ i))).data.M =>
      (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time y
        (t (φ (κ i))) := by
    filter_upwards [hκM, htb] with i hiM hib
    have hks : (X (φ (κ i))).kernelStart ≤ t (φ (κ i)) := (hstart i hiM).le.trans hib.le
    exact (((X (φ (κ i))).isKernel.smooth.contMDiff_spatial hks (htlt _) le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id)).continuous
  -- the parametric densities
  have hjac : ∀ x₀ : MetricFlow.SliceManifold R.flow (-a) n,
      ∀ K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target, IsCompact K →
      TendstoUniformlyOn
        (fun i z => paramDensity (I := 𝓘(ℝ, E))
          ((X (φ (κ i))).data.S.base.metric (t (φ (κ i))))
          (D.sliceChartGen a n i ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm ∘
            modelEquiv hd) z)
        (fun z => paramDensity (I := 𝓡 n) (MetricFlow.SliceManifold.metric R.flow (-a) n)
          (chartAt (EuclideanSpace ℝ (Fin n)) x₀).symm (modelEquiv hd z))
        atTop (modelEquiv hd ⁻¹' K) := by
    intro x₀ K hKt hK
    obtain ⟨η, hη, hp⟩ := hmetric hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0
      C hCc hCs hconv t hage a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀) (chart_mem_atlas _ x₀) K hKt hK
    have h0 := tendstoUniformlyOn_of_mapCPConvergenceOn_zero (hp 0)
    have h1 := (h0.comp fun q => ((0 : ℝ), q)).mono
      (s' := K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
      fun q hq => ⟨⟨by linarith, by linarith⟩, hq⟩
    refine hgram E (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n)
      (fun i => (X (φ (κ i))).data.M) hd
      (fun i => (X (φ (κ i))).data.S.base.metric (t (φ (κ i)))) (D.sliceChartGen a n)
      (MetricFlow.SliceManifold.metric R.flow (-a) n) x₀ K hKt hK
      (h1.congr (Eventually.of_forall fun i q _ => ?_))
    simp only [Function.comp_apply, rowMetricCoord, add_zero]
  -- the generic theorem
  have key := tendsto_integral_pullback_withDensity hd
    (fun i => (X (φ (κ i))).data.S.base.metric (t (φ (κ i))))
    (fun i y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time y
      (t (φ (κ i))))
    (D.sliceDomainGen a n) (D.sliceChartGen a n)
    (MetricFlow.SliceManifold.metric R.flow (-a) n)
    (fun x => limitRowStarDensity R hR (sliceInclusionGen R.flow (-a) n x))
    (contMDiff_sliceLimitDensityGen R hR ha0 n).continuous hopen hemb
    (fun i => (hsmooth i).of_le (by simp)) hρ hexh
    (hdens hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem) hjac w w.continuous w.hasCompactSupport
  refine key.congr fun i => ?_
  rw [hmeas i]

/-- **The slice test convergence child over the metric and density children**, with the
generic Gram child proved (`chartGramParamDensity`). -/
theorem rowSliceGluePotentialTestsGen_of_metric_density {n k Δ : ℕ}
    (hmetric : RowSliceGlueMetricStatementGen.{u} E n k Δ)
    (hdens : RowSliceGluePotentialTestsDensityStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialTestsStatementGen.{u} E n k Δ :=
  rowSliceGluePotentialTestsGen_of_children chartGramParamDensity hmetric hdens

end RicciFlow.Bamler.Structure
