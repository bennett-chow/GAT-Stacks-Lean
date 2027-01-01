/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateMixture
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness

/-!
# Claims 9.23.4(c) and 9.23.8(a): the conjugate field of the limit map

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`). Claim numbers
count the claim environments in that proof: 9.23.4(c) (l.5641) gives, for every conjugate heat
flow `μ` of `X^∞` over a right-open `J' ⊆ I'`, a smooth solution `v` of the conjugate heat
equation of `g'` with `φ_{∞,t}^* μ_t = v_t dg'_t` at the times `t ∈ Q ∩ J'`; 9.23.8(a)
(`Cl_chi_chart`) gives it at every `t ∈ J'`, which is Definition 9.11(5) for `φ_∞`. Lane L6c,
steps S4 and S6 (scout S-L6C, route R2′; P-S3K's plan `the project notes` §5).

For a chart realization `D`, every kernel extension `X` of every limit map `Φ` satisfies Air's
frozen `KernelExtension.ConjugateField` (`conjugateField_of_isChartRealization`, the export to
lane L7-A), in nonzero dimension.

## Main results

* `Realization.hasDerivAt_of_forall_isConjugateHeatOn`,
  `Realization.isConjugateHeatOn_of_contMDiffOn`: between classical solutions of the conjugate
  heat equation of `g'|M'` on the compact subintervals of `(lo, T)` and the form of G3.
* `KernelExtension.exists_density_below_of_kernel` (generic `E`): for `T ∈ Q ∩ J'`, a density on
  `(lo, T)` representing `μ` at every time of `J'` below `T` (S4c steps 1 and 2).
* `KernelExtension.exists_density_of_conjugateHeatFlow_of_kernel` (generic `E`): the gluing over
  `T` (S4c step 3), given densities of the conjugate heat kernels as in S3K.
* `KernelExtension.exists_density_of_conjugateHeatFlow_forall` (chart realizations): S4 with the
  identity at every time of `J'`.
* `KernelExtension.exists_density_of_conjugateHeatFlow_of_mem_Q`: **S4**, the probe's statement
  (S-L6C `L6cProbe.lean` l.403) for chart realizations.
* `KernelExtension.conjugateField_of_isChartRealization`: **S6**, the frozen
  `KernelExtension.ConjugateField` for chart realizations (the export to Air's L7-A).

## Proof, and where it differs from the paper

The paper proves Claim 9.23.4(c) for conjugate heat kernels from Claim 9.23.4(a) and reaches
general conjugate heat flows by the reproduction formula and parabolic estimates; Claim 9.23.8(a)
then passes from `Q` to all times by a test-function argument. Here, after S-L6C's route R2′ and
P-S3K's plan §5:

* **Kernels** (S3K, `exists_kernel_density_forall`): densities at every time of `(lo, T)`.
* **Finite mixtures** (S4a, `LimitMapConjugateMixture`): linearity.
* **General flows at a fixed `T ∈ Q ∩ J'`** (S4c, steps 1 and 2): the time-`T` measure is the weak
  limit of finite mixtures of point masses (S4b, `ProbabilityMeasure.exists_tendsto_finite_mixture`,
  by simple-function approximation in place of the truncation and Lemma 2.4 of P-S3K's plan);
  their densities on `M'` have a smoothly convergent subsequence by fixed-flow parabolic
  compactness on `M'` (G3, `exists_conjugate_smooth_limit_of_fixed`, with the mass bound `1`),
  whose limit is identified with `φ_{∞,w}^* μ_w` at **every** time `w ∈ J'` below `T` by Q2's
  density identity (`comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding`) for the
  constant metric `g'_w|M'`: the vague convergence is the weak convergence of the mixtures tested
  against `x ↦ ∫ F dν_{x;w}`, bounded and continuous by the Feller property of the kernels
  (`continuous_kernelProbability`), and `μ_w = K(w, T) μ_T` (reproduction).
* **Gluing** (S4c, step 3): for `w ∈ J'` a time `T(w) ∈ Q ∩ J'` after `w` (density of `Q`,
  right-openness of `J'`); the densities from two such times represent the same measure at `w`,
  hence agree (`ofReal_eq_of_withDensity_eq`), and the glued density solves the equation on every
  `[c, d] ⊆ J'` by `IsConjugateHeatOn.congr` from the density of `T(d)`.
* **All times.** Step 2 identifies the density at every time of `J'`, so S4 and S6 need no
  passage from `Q` of their own; S5 (`comap_eq_withDensity_of_forall_mem_Q`) enters only through
  S3K, whose slab gluing (`exists_kernel_density_of_slab`) applies it to the kernel flows. The
  argument is chartwise (on `M' = D.spaceOpens` of a chart realization) and uses finite mixtures
  and the slab gluing of S3K.

## Labels

The two `Realization` lemmas are **P**; `exists_density_below_of_kernel` and
`exists_density_of_conjugateHeatFlow_of_kernel` are **P** given their hypothesis (densities of
the conjugate heat kernels in the form of S3K). The chart statements
(`exists_density_of_conjugateHeatFlow_forall`, `exists_density_of_conjugateHeatFlow_of_mem_Q`,
`conjugateField_of_isChartRealization`) are **C** on statement-level grounds only: they are stated
for `X`, on the corrected domain (the realization's window `(lo, hi)`, `M' = D.spaceOpens`), and
through `Φ`, which exists on `MassPos` (`Realization.exists_limitMap`). They are **P** given
`IsChartRealization`, `[NeZero n]` (from S3K and G3's mean-value bound; the dimension `0` is the
scout's S7) and the plain hypotheses `hb` (used only through S3K, for IC-77's `hS`) and `hwk`
(used only through S3K, for CP-M-b's stage densities). There is no new K and no
named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **The equation of G3 from classical solutions on compact subintervals**: a classical solution
of the conjugate heat equation of `g'|M'` on every `[c, d]`, `lo < c ≤ d < T ≤ hi`, solves
`∂_σ v = -(Δ v - R v)` at every `σ ∈ (lo, T)` (the Ricci flow form of the equation,
`IsRicciFlowOn.isConjugateHeatOn_iff`). -/
theorem Realization.hasDerivAt_of_forall_isConjugateHeatOn (D : Realization P C J H L τ xInf xs)
    {T : ℝ} (hT : T ≤ D.hi) {v : ℝ → D.spaceOpens → ℝ}
    (hv : ∀ c d, D.lo < c → c ≤ d → d < T →
      IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v)
    (σ : ℝ) (hσ : σ ∈ Ioo D.lo T) (x : D.spaceOpens) :
    HasDerivAt (fun σ' => v σ' x)
      (-(laplacian (LeviCivita ((D.limitMetric σ).restrictOpen D.spaceOpens))
          ((D.limitMetric σ).restrictOpen D.spaceOpens) (v σ) x -
        metricScalarAt ((D.limitMetric σ).restrictOpen D.spaceOpens) x * v σ x)) σ := by
  have hc : D.lo < (D.lo + σ) / 2 := by linarith [hσ.1]
  have hd : (σ + T) / 2 < T := by linarith [hσ.2]
  exact (((D.isRicciFlowOn_limitMetric_restrictOpen D.spaceOpens).isConjugateHeatOn_iff
    (Ioo_subset_Ioo hc.le (hd.le.trans hT))).1
    (hv _ _ hc (by linarith [hσ.1, hσ.2]) hd)).2.2.2 σ
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x

/-- **Classical solutions from the output of G3**: a function jointly smooth on `(lo, T) × M'`
solving `∂_σ V = -(Δ V - R V)` there, `T ≤ hi`, is a classical solution of the conjugate heat
equation of `g'|M'` on every `[c, d]` with `lo < c` and `d < T`. -/
theorem Realization.isConjugateHeatOn_of_contMDiffOn (D : Realization P C J H L τ xInf xs)
    {T : ℝ} (hT : T ≤ D.hi) {V : ℝ → D.spaceOpens → ℝ}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V)
      (Ioo D.lo T ×ˢ univ))
    (hpde : ∀ σ ∈ Ioo D.lo T, ∀ x, HasDerivAt (fun σ' => V σ' x)
      (-(laplacian (LeviCivita ((D.limitMetric σ).restrictOpen D.spaceOpens))
          ((D.limitMetric σ).restrictOpen D.spaceOpens) (V σ) x -
        metricScalarAt ((D.limitMetric σ).restrictOpen D.spaceOpens) x * V σ x)) σ)
    {c d : ℝ} (hc : D.lo < c) (hd : d < T) :
    IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d V := by
  rw [(D.isRicciFlowOn_limitMetric_restrictOpen D.spaceOpens).isConjugateHeatOn_iff
    (Ioo_subset_Ioo hc.le (hd.le.trans hT))]
  have hsub : Icc c d ⊆ Ioo D.lo T := Icc_subset_Ioo hc hd
  exact ⟨hV.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) subset_rfl),
    hV.continuousOn.mono (prod_mono hsub subset_rfl),
    fun σ hσ => hV.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun p => ⟨hsub hσ, mem_univ _⟩,
    fun σ hσ x => hpde σ (hsub (Ioo_subset_Icc_self hσ)) x⟩

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

/-- **Claim 9.23.4(c) below a time `T ∈ Q ∩ J'`** (S4c, steps 1 and 2, generic model space). Let
`μ` be a conjugate heat flow of `X^∞` over `J'` in the window and `T ∈ Q ∩ J'`, and suppose the
kernels from the points of `X^∞_T` have densities on `M'` as in S3K. Then there is a nonnegative
classical solution `V` of the conjugate heat equation of `g'|M'` on `(lo, T)` with
`φ_{∞,w}^* μ_w = V_w dg'_w` at every `w ∈ J'`, `w < T`. Proof: finite mixtures `m_j → μ_T`
weakly (S4b), their densities (S4a), a smoothly convergent subsequence by G3 on `M'` over
`(lo, T)` with the mass bound `1`, and Q2's density identity at `w` for the constant metric
`g'_w|M'`, with the vague convergence from the Feller continuity of `x ↦ ν_{x;w}` and
`μ_w = K(w, T) μ_T`. -/
theorem KernelExtension.exists_density_below_of_kernel [NeZero (Module.finrank ℝ E)]
    (X : KernelExtension Φ Cs) {T : ℝ} (hTQ : T ∈ Φ.Q)
    (hker : ∀ x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩,
      ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
        (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
          ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
              ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
              (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
            (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
              ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
              fun p => ENNReal.ofReal (v w p)) ∧
        (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
            D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
        ∀ c d, D.lo < c → c ≤ d → d < T →
          IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi) (hTJ : T ∈ J')
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow) :
    ∃ V : ℝ → D.spaceOpens → ℝ, (∀ w ∈ Ioo D.lo T, ∀ p, 0 ≤ V w p) ∧
      (∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d V) ∧
      ∀ (w : ℝ) (hw : w ∈ J'), w < T →
        Measure.comap (fun y : D.spaceOpens => X.map w (hJ hw) ⟨y.1, y.2⟩)
            (μ.probability ⟨w, hw⟩).toMeasure =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (V w y) := by
  classical
  have hT := (Φ.good T hTQ).1
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  -- S4b: finite mixtures of point masses converging weakly to `μ_T`
  let μT : ProbabilityMeasure ((P none).flow.Slice ⟨T, D.times_none hT⟩) := μ.probability ⟨T, hTJ⟩
  obtain ⟨F, a, m, ha, hm, hlim⟩ := ProbabilityMeasure.exists_tendsto_finite_mixture μT
  -- S4a: their densities on `M'`
  have hmix := fun j => X.exists_mixture_density_of_kernel hTQ hker (F j) (a j) (ha j)
  choose v hv0 hvid hvm hvpde using hmix
  -- G3 on `M'` over `(lo, T)`
  obtain ⟨φ, V, hφ, hVs, hVl, hVp, hV0⟩ := exists_conjugate_smooth_limit_of_fixed
    (N := D.spaceOpens) (h := fun w => (D.limitMetric w).restrictOpen D.spaceOpens) hT.1
    ((D.isRicciFlowOn_limitMetric_restrictOpen D.spaceOpens).mono (Ioo_subset_Ioo_right hT.2.le))
    v (M₀ := 1) (fun j => contMDiffOn_Ioo_of_forall_isConjugateHeatOn (hvpde j))
    (fun j => D.hasDerivAt_of_forall_isConjugateHeatOn hT.2.le (hvpde j))
    (fun j σ _ x => hv0 j σ x) fun j σ hσ => (hvm j σ hσ).trans_eq ENNReal.ofReal_one.symm
  refine ⟨V, fun w hw p => hV0 w hw p,
    fun c d hc _ hd => D.isConjugateHeatOn_of_contMDiffOn hT.2.le hVs hVp hc hd,
    fun w hw hwT => ?_⟩
  -- the identification at `w`: Q2 on the slice at `w`, with the constant metric `g'_w|M'`
  have hw' := hJ hw
  have hι := X.isOpenEmbedding_map_spaceOpens hw'
  let μw : ProbabilityMeasure ((P none).flow.Slice ⟨w, D.times_none hw'⟩) := μ.probability ⟨w, hw⟩
  set K := (P none).flow.kernel ⟨w, D.times_none hw'⟩ ⟨T, D.times_none hT⟩ hwT.le
  have hrep : μw.toMeasure = K ∘ₘ μT.toMeasure := μ.reproduction ⟨w, hw⟩ ⟨T, hTJ⟩ hwT.le
  change Measure.comap _ μw.toMeasure = _
  refine comap_eq_withDensity_of_tendsto_integral_of_isOpenEmbedding
    (hs := fun _ => (D.limitMetric w).restrictOpen D.spaceOpens)
    (hRef := (L.metric.restrictOpen L.domain).restrictOpen D.spaceOpens)
    (fun S hS => D.metricCPConvergenceOn_limitMetric_restrictOpen D.spaceOpens hw'
      (σs := fun _ => w) tendsto_const_nhds hS)
    (w := fun k p => v (φ k) w p)
    (fun k => ((hvpde (φ k) w w hw'.1 le_rfl hwT).sliceSmooth w ⟨le_rfl, le_rfl⟩).continuous)
    (tendstoLocallyUniformlyOn_univ.1 (hVl.comp (fun p : D.spaceOpens => (w, p))
      (fun p _ => ⟨⟨hw'.1, hwT⟩, mem_univ _⟩) (continuous_const.prodMk continuous_id).continuousOn))
    hι (fun k => K ∘ₘ (m (φ k)).toMeasure) _
    (fun k => by simp only [hm (φ k)]; exact hvid (φ k) w hw' hwT) fun Fc hFc hFcs _ _ => ?_
  -- the vague convergence: Feller continuity, weak convergence of the mixtures, reproduction
  obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support hFcs
  have hGc : Continuous fun x => ∫ z, Fc z ∂((P none).flow.kernelProbability
      ⟨w, D.times_none hw'⟩ ⟨T, D.times_none hT⟩ hwT.le x).toMeasure :=
    ProbabilityMeasure.continuous_iff_forall_continuous_integral.1
      ((P none).flow.continuous_kernelProbability _ _ hwT.le)
      (BoundedContinuousFunction.ofNormedAddCommGroup Fc hFc B hB)
  have hGb : ∀ x, ‖∫ z, Fc z ∂((P none).flow.kernelProbability
      ⟨w, D.times_none hw'⟩ ⟨T, D.times_none hT⟩ hwT.le x).toMeasure‖ ≤ B := fun x => by
    simpa using norm_integral_le_of_norm_le_const (μ := ((P none).flow.kernelProbability
      ⟨w, D.times_none hw'⟩ ⟨T, D.times_none hT⟩ hwT.le x).toMeasure)
      (Eventually.of_forall hB)
  let G := BoundedContinuousFunction.ofNormedAddCommGroup _ hGc B hGb
  have hint : ∀ ν : ProbabilityMeasure ((P none).flow.Slice ⟨T, D.times_none hT⟩),
      ∫ z, Fc z ∂(K ∘ₘ ν.toMeasure) = ∫ x, G x ∂ν.toMeasure := fun ν => by
    rw [Measure.integral_kernel_comp ν.toMeasure K Fc
      (hFc.integrable_of_hasCompactSupport hFcs)]
    rfl
  have e : ∫ z, Fc z ∂μw.toMeasure = ∫ x, G x ∂μT.toMeasure := by
    rw [hrep]
    exact hint μT
  rw [e]
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (hlim.comp hφ.tendsto_atTop)) G).congr fun k => (hint (m (φ k))).symm

/-- **Claims 9.23.4(c) and 9.23.8(a) from densities of the conjugate heat kernels** (S4c, step 3:
the gluing over `T ∈ Q`, generic model space). If the kernels from the points of `X^∞_T` have
densities on `M'` as in S3K for every `T ∈ Q`, then every conjugate heat flow `μ` of `X^∞` over a
right-open order-connected `J'` in the window has on `M'` a nonnegative density `v` solving the
conjugate heat equation of `g'|M'` on every `[c, d] ⊆ J'`, with `φ_{∞,t}^* μ_t = v_t dg'_t` at
**every** `t ∈ J'`. Proof: `v_t = V^{T(t)}_t` for a time `T(t) ∈ Q ∩ J'` after `t`
(`exists_density_below_of_kernel`); densities from two such times represent the same measure, so
they agree (`ofReal_eq_of_withDensity_eq`). -/
theorem KernelExtension.exists_density_of_conjugateHeatFlow_of_kernel
    [NeZero (Module.finrank ℝ E)] (X : KernelExtension Φ Cs)
    (hker : ∀ T (hTQ : T ∈ Φ.Q) (x : (P none).flow.Slice ⟨T, D.times_none (Φ.good T hTQ).1⟩),
      ∃ v : ℝ → D.spaceOpens → ℝ, (∀ w p, 0 ≤ v w p) ∧
        (∀ w (hw : w ∈ Ioo D.lo D.hi) (hwT : w < T),
          ((P none).flow.kernelProbability ⟨w, D.times_none hw⟩
              ⟨T, D.times_none (Φ.good T hTQ).1⟩ hwT.le x : Measure _).comap
              (fun p : D.spaceOpens => X.map w hw ⟨p.1, p.2⟩) =
            (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
              ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
              fun p => ENNReal.ofReal (v w p)) ∧
        (∀ w ∈ Ioo D.lo T, ∫⁻ p, ENNReal.ofReal (v w p) ∂riemannianVolumeMeasure 𝓘(ℝ, E)
            D.spaceOpens ((D.limitMetric w).restrictOpen D.spaceOpens) ≤ 1) ∧
        ∀ c d, D.lo < c → c ≤ d → d < T →
          IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi) (hJc : J'.OrdConnected)
    (hJr : ∀ s ∈ J', ∃ t ∈ J', s < t)
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ t ∈ J', ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J'),
        Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
            (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J', ∀ d ∈ J', c ≤ d →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v := by
  classical
  have : BorelSpace D.spaceOpens := borelSpace_borelOf _
  -- steps 1 and 2 at every `T ∈ Q ∩ J'`
  have hstep : ∀ T, T ∈ Φ.Q → T ∈ J' → ∃ V : ℝ → D.spaceOpens → ℝ,
      (∀ w ∈ Ioo D.lo T, ∀ p, 0 ≤ V w p) ∧
      (∀ c d, D.lo < c → c ≤ d → d < T →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d V) ∧
      ∀ (w : ℝ) (hw : w ∈ J'), w < T →
        Measure.comap (fun y : D.spaceOpens => X.map w (hJ hw) ⟨y.1, y.2⟩)
            (μ.probability ⟨w, hw⟩).toMeasure =
          (riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
            ((D.limitMetric w).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (V w y) := fun T hTQ hTJ =>
    X.exists_density_below_of_kernel hTQ (hker T hTQ) J' hJ hTJ μ
  choose! V hV0 hVpde hVid using hstep
  -- a time of `Q ∩ J'` after each time of `J'`
  have hTw : ∀ w ∈ J', ∃ T, T ∈ Φ.Q ∧ T ∈ J' ∧ w < T := by
    intro w hw
    obtain ⟨t', ht', hwt'⟩ := hJr w hw
    obtain ⟨σs, hσQ, hσ, -⟩ := Φ.exists_seq_right (hJ hw) hwt'
    exact ⟨σs 0, hσQ 0, hJc.out hw ht' ⟨(hσ 0).1.le, (hσ 0).2.le⟩, (hσ 0).1⟩
  choose! Tf hTfQ hTfJ hTfw using hTw
  -- uniqueness of the continuous densities
  have huniq : ∀ T₁ T₂, T₁ ∈ Φ.Q → T₁ ∈ J' → T₂ ∈ Φ.Q → T₂ ∈ J' → ∀ w ∈ J', w < T₁ →
      w < T₂ → V T₁ w = V T₂ w := by
    intro T₁ T₂ h₁Q h₁J h₂Q h₂J w hw hw₁ hw₂
    have hlo := (hJ hw).1
    have := riemannianVolumeMeasure_sigmaFinite (I := 𝓘(ℝ, E))
      ((D.limitMetric w).restrictOpen D.spaceOpens)
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, E))
      ((D.limitMetric w).restrictOpen D.spaceOpens)
    refine ofReal_eq_of_withDensity_eq (μ := riemannianVolumeMeasure 𝓘(ℝ, E) D.spaceOpens
      ((D.limitMetric w).restrictOpen D.spaceOpens))
      ((hVpde T₁ h₁Q h₁J w w hlo le_rfl hw₁).sliceSmooth w ⟨le_rfl, le_rfl⟩).continuous
      ((hVpde T₂ h₂Q h₂J w w hlo le_rfl hw₂).sliceSmooth w ⟨le_rfl, le_rfl⟩).continuous
      (hV0 T₁ h₁Q h₁J w ⟨hlo, hw₁⟩) (hV0 T₂ h₂Q h₂J w ⟨hlo, hw₂⟩) ?_
    rw [← hVid T₁ h₁Q h₁J w hw hw₁, ← hVid T₂ h₂Q h₂J w hw hw₂]
  refine ⟨fun w p => V (Tf w) w p,
    fun t ht p => hV0 _ (hTfQ t ht) (hTfJ t ht) t ⟨(hJ ht).1, hTfw t ht⟩ p,
    fun t ht => hVid _ (hTfQ t ht) (hTfJ t ht) t ht (hTfw t ht), fun c hc d hd hcd => ?_⟩
  refine (hVpde (Tf d) (hTfQ d hd) (hTfJ d hd) c d (hJ hc).1 hcd (hTfw d hd)).congr
    fun w hw => ?_
  have hwJ : w ∈ J' := hJc.out hc hd hw
  exact huniq _ _ (hTfQ d hd) (hTfJ d hd) (hTfQ w hwJ) (hTfJ w hwJ) w hwJ
    (hw.2.trans_lt (hTfw d hd)) (hTfw w hwJ)

end General

/-! ### Chart realizations -/

section Chart

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Claims 9.23.4(c) and 9.23.8(a) for chart realizations** (S4, strong form: the identity at
every time). For a chart realization `D` with the bounds of Definition 9.20 (`hb`) and the chart
windows (`hwk`), every conjugate heat flow `μ` of `X^∞` over a right-open order-connected `J'` in
the window has on `M'` a nonnegative density `v`, a classical solution of the conjugate heat
equation of `g'|M'` on every `[c, d] ⊆ J'`, with `φ_{∞,t}^* μ_t = v_t dg'_t` at every `t ∈ J'`:
`exists_density_of_conjugateHeatFlow_of_kernel` with S3K's kernel densities
(`exists_kernel_density_forall`). -/
theorem KernelExtension.exists_density_of_conjugateHeatFlow_forall [NeZero n] {α : ℝ}
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi) (hJc : J'.OrdConnected)
    (hJr : ∀ s ∈ J', ∃ t ∈ J', s < t)
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ t ∈ J', ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J'),
        Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
            (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
            ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J', ∀ d ∈ J', c ≤ d →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v := by
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
  exact X.exists_density_of_conjugateHeatFlow_of_kernel
    (fun T hTQ x => X.exists_kernel_density_forall h hb hwk hTQ x) J' hJ hJc hJr μ

/-- **S4: Claim 9.23.4(c) for chart realizations** (the scout's probe statement, S-L6C
`L6cProbe.lean` l.403, with P-S3K's plan §5 hypotheses `h`, `hb`, `hwk`): every conjugate heat
flow `μ` of `X^∞` over a right-open order-connected `J'` in the window has on `M'` a nonnegative
density `v` solving the conjugate heat equation of `g'|M'` on every `[c, d] ⊆ J'`, with
`φ_{∞,t}^* μ_t = v_t dg'_t` at every `t ∈ J' ∩ Q`. From
`exists_density_of_conjugateHeatFlow_forall`, which gives the identity at every `t ∈ J'`. -/
theorem KernelExtension.exists_density_of_conjugateHeatFlow_of_mem_Q [NeZero n] {α : ℝ}
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes)
    (J' : Set ℝ) (hJ : J' ⊆ Ioo D.lo D.hi) (hJc : J'.OrdConnected)
    (hJr : ∀ s ∈ J', ∃ t ∈ J', s < t)
    (μ : ((P none).flow.restrict (hJ.trans D.times_none)).ConjugateHeatFlow) :
    ∃ v : ℝ → D.spaceOpens → ℝ, (∀ t ∈ J', ∀ y, 0 ≤ v t y) ∧
      (∀ (t : ℝ) (ht : t ∈ J'), t ∈ Φ.Q →
        Measure.comap (fun y : D.spaceOpens => X.map t (hJ ht) ⟨y.1, y.2⟩)
            (μ.probability ⟨t, ht⟩).toMeasure =
          (riemannianVolumeMeasure (𝓡 n) D.spaceOpens
            ((D.limitMetric t).restrictOpen D.spaceOpens)).withDensity
            fun y => ENNReal.ofReal (v t y)) ∧
      ∀ c ∈ J', ∀ d ∈ J', c ≤ d →
        IsConjugateHeatOn (fun w => (D.limitMetric w).restrictOpen D.spaceOpens) c d v :=
  (X.exists_density_of_conjugateHeatFlow_forall h hb hwk J' hJ hJc hJr μ).imp fun _v hv =>
    ⟨hv.1, fun t ht _ => hv.2.1 t ht, hv.2.2⟩

/-- **S6: Claim 9.23.8(a) for chart realizations** (Definition 9.11(5) for `φ_∞` on `M'`; the
export to Air's lane L7-A, mirroring L6b's `heatField_of_isChartRealization`): for a chart
realization `D` of chart flows with the bounds of Definition 9.20 (`hb`) and chart windows in the
open chart times (`hwk`), every kernel extension `X` of every limit map of `D` satisfies the frozen
`KernelExtension.ConjugateField`, in nonzero dimension. It is
`exists_density_of_conjugateHeatFlow_forall` (S4 with the identity at every time; S5 enters
only through S3K). The chart flow limit `L` is arbitrary: its radii `r₁, R₁` and `rc`, `hrc` are
implicit variables, so the statement applies to CP-M-c's realization and to Air's uniform
realization alike. Route: S-L6C (R2′) and P-S3K's plan §5; the paper's Claims 9.23.4(c) and
9.23.8(a) are proved here chartwise, through finite mixtures (S4a, S4b) and the slab gluing of
S3K. -/
theorem KernelExtension.conjugateField_of_isChartRealization [NeZero n] {α : ℝ}
    {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs) (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.ConjugateField := by
  intro J' hJ hJc hJr μ
  exact X.exists_density_of_conjugateHeatFlow_forall h hb hwk J' hJ hJc hJr μ

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
