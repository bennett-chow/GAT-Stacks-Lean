module

public import GenericTypeI.Statements.Section05Early
public import GenericTypeI.Blackbox.BamEntropy
public import GenericTypeI.Blackbox.Perelman
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Basic

/-!
# Weighted entropy tails at regular poles and terminal kernels (Section 5)

This file formalizes the analytic inputs of Lemma `lem:br-entropy-tail-regular` and Lemma
`lem:br-entropy-tail` of `paper/generic-type-i.tex:1116--1245`.  The headline statements are
`LemBrEntropyTailStatement` and `LemBrEntropyTailRegularStatement` in
`GenericTypeI/Statements/Section05Early.lean`.

## What is proved here

* `exists_conjHeatKernelPotential_lower_bound`: Bamler's pointwise lower bound on the conjugate
  heat kernel potential at a regular pole, `f ≥ -Y - F` with `F` depending only on the dimension,
  the constant `C₀(3)` of Bamler's Theorem 7.1 and the scaled scalar-curvature lower bound `Kc`.
  This is the sentence "Bamler's pointwise heat-kernel bound [Theorem 7.1], applied first at
  regular poles ... gives `f ≥ -C(Y,K)`" in the manuscript's proof.

* `gaussianTail_of_expMoment`: the Chernoff-bound step of the same proof
  (`paper/generic-type-i.tex:1130--1140`): an exponential moment bound
  `∫ e^{λD} dν ≤ e^{λ² + λm}` for all `λ ≥ 0` implies
  `ν{D ≥ b} ≤ e^{-(b-m)_+²/4}`.  Applied with `m = √(H_3 τ)` this is exactly the displayed
  Gaussian concentration.  The exponential moment bound itself is the output of the heat
  semigroup argument (Bochner identity and maximum principle), which is not formalized here.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 5, lines 1116--1245.
* R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
  arXiv:2008.07093v3, Theorem 7.1 (`Thm_HK_Linfty_bound`, v3 line 1297).
* G. Perelman, arXiv:math/0211159v1, Corollary 9.3 and inequality (9.2).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology ENNReal
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open GenericTypeI.PendingPreview
open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

section TimeRestriction

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
/-- Restriction of the tensor-continuity predicate `tensor0SFamilyContinuousOnSet` to a smaller
time set.  This is a general DG tool, recorded here because the target module is self-contained. -/
theorem tensor0SFamilyContinuousOnSet_restrict {s : ℕ} {K K' : Set ℝ} (h : K' ⊆ K)
    {A : (t : ℝ) → (x : M) →
      DifferentialGeometry.Tensor0SBundle.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K' A := by
  have hval : Continuous (fun q : {t : ℝ // t ∈ K'} =>
      (⟨q.1, h q.2⟩ : {t : ℝ // t ∈ K})) :=
    continuous_subtype_val.subtype_mk _
  have hφ : Continuous (fun q : {t : ℝ // t ∈ K'} × M =>
      ((⟨q.1.1, h q.1.2⟩ : {t : ℝ // t ∈ K}), q.2)) :=
    hval.comp continuous_fst |>.prodMk continuous_snd
  exact hA.comp hφ

/-- Restriction of a metric-connection family to a smaller time interval (the stored data are
functions of the real time, independent of the interval). -/
def metricConnectionFamilyOn_restrict {D D' : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) (h : D'.carrier ⊆ D.carrier) :
    MetricConnectionFamilyOn (I := I) (M := M) D' where
  metric := G.metric
  connection := G.connection
  metricCompatible t := G.metricCompatible ⟨t.1, h t.2⟩

omit [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
/-- Restriction of `MetricFamilySmoothOn` to a smaller time interval. -/
theorem metricFamilySmoothOn_restrict {D D' : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hcar : D'.carrier ⊆ D.carrier)
    (hreg : D'.regular ⊆ D.regular)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g) :
    MetricFamilySmoothOn (I := I) (M := M) D' g where
  coeff x X Y := (hG.coeff x X Y).mono hreg
  coeff_cont x X Y := (hG.coeff_cont x X Y).mono hcar
  metricTensor_cont := tensor0SFamilyContinuousOnSet_restrict hcar hG.metricTensor_cont
  frameCompSmooth := fun {Idx} [Fintype Idx] frame {_u} hframe i j =>
    (hG.frameCompSmooth (Idx := Idx) frame hframe i j).mono
      (Set.prod_mono hreg Set.Subset.rfl)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M]
  [T2Space M] in
/-- Restriction of `ConnectionFamilySmoothOn` to a smaller time interval. -/
theorem connectionFamilySmoothOn_restrict {D D' : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D} (hcar : D'.carrier ⊆ D.carrier)
    (hG : DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn
      (I := I) (M := M) G) :
    DifferentialGeometry.Geometry.Connection.ConnectionFamilySmoothOn (I := I) (M := M)
      (metricConnectionFamilyOn_restrict (I := I) (M := M) (D' := D') G hcar) := by
  intro t
  exact hG ⟨t.1, hcar t.2⟩

/-- Restriction of a Ricci-flow solution to a smaller time interval.  `SolutionOn` stores only
`base`, a family of metrics/connections independent of the time interval. -/
def solutionOnRestrictTime {D D' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : SolutionOn (I := I) (M := M) D' :=
  ⟨S.base⟩

omit [SigmaCompactSpace M] in
/-- `IsSolutionOn` is preserved by restriction to a smaller time interval.  This is the
time-restriction API needed to apply Perelman's Corollary 9.3 at a regular pole `t < T`
(`D' = closed 0 t`, `D = closedOpen 0 T`). -/
theorem isSolutionOn_restrictTime {D D' : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn (I := I) S)
    (hcar : D'.carrier ⊆ D.carrier) (hreg : D'.regular ⊆ D.regular) :
    IsSolutionOn (I := I) (solutionOnRestrictTime (I := I) (M := M) (D' := D') S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [solutionOnRestrictTime, SolutionOn.family, metricConnectionFamilyOn_restrict]
      using metricFamilySmoothOn_restrict hcar hreg hS.smoothMetric
  · have h := connectionFamilySmoothOn_restrict hcar hS.smoothConnection
    simpa only [solutionOnRestrictTime, SolutionOn.family, metricConnectionFamilyOn_restrict]
      using h
  · intro t x X Y
    have htD : (t : ℝ) ∈ D.regular := hreg t.2
    have hderiv := (hS.equation ⟨t.1, htD⟩ x X Y).hasDerivAt (D.regular_mem_nhds htD)
    exact hderiv.hasDerivWithinAt
  · exact hS.scalarCont.mono (Set.prod_mono hcar Set.Subset.rfl)
  · intro K t ht hK x
    exact hS.scalarTime ht (hK.trans hcar) x
  · simpa only [solutionOnRestrictTime, SolutionOn.ricci] using
      tensor0SFamilyContinuousOnSet_restrict hcar hS.ricciCont
  · simpa only [solutionOnRestrictTime, SolutionOn.base] using
      tensor0SFamilyContinuousOnSet_restrict hcar hS.rm04Cont
  · intro t ht x
    exact hS.ricciNormSpace t (hcar ht) x
  · intro t ht x
    exact hS.ricciNormGrad t (hcar ht) x
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] in
/-- Smoothness in time of the Perelman density prefactor `(4π(t-s))^{-3/2}` on `s < t`. -/
theorem prefactor_jointSmooth {t : ℝ} :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => perelmanDensityPrefactor 3 (t - q.1))
      ((Set.Ioo 0 t) ×ˢ Set.univ) := by
  have hg : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => perelmanDensityPrefactor 3 (t - s)) (Set.Ioo 0 t) := by
    rw [contMDiffOn_iff_contDiffOn]
    have hbase : ContDiffOn ℝ ∞ (fun s : ℝ => 4 * Real.pi * (t - s)) (Set.Ioo 0 t) := by
      fun_prop
    have hne : ∀ s ∈ Set.Ioo 0 t, 4 * Real.pi * (t - s) ≠ 0 := by
      intro s hs
      exact ne_of_gt (by have := hs.2; positivity)
    have h := hbase.rpow_const_of_ne (p := (-(3 : ℝ) / 2)) hne
    convert h using 2
    · simp only [perelmanDensityPrefactor, Real.rpow_eq_pow]
      norm_num
  have hproj : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => q.1) ((Set.Ioo 0 t) ×ˢ Set.univ) :=
    contMDiff_fst.contMDiffOn
  exact hg.comp hproj (fun q hq => hq.1)

/-- Joint smoothness of the conjugate heat potential `(s,y) ↦ conjHeatKernelPotential K x t y s`
on `s < t`.  This is the `hfjoint` input of `perelmanV_nonpos_of_regular`; it follows from the
joint smoothness of the heat kernel, positivity, and smoothness of `log` and of the prefactor. -/
theorem conjHeatKernelPotential_jointSmooth
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3)
    {x : M} {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => conjHeatKernelPotential (E := E) K x t q.2 q.1)
      ((Set.Ioo 0 t) ×ˢ Set.univ) := by
  have htT : t < T := ht.2
  have hset : (RealTimeInterval.closedOpen 0 T hT).regular ∩ Set.Iio t = Set.Ioo 0 t := by
    ext s
    constructor
    · intro hs; exact ⟨hs.1.1, hs.2⟩
    · intro hs; exact ⟨⟨hs.1, lt_trans hs.2 htT⟩, hs.2⟩
  have hK : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K x t q.2 q.1) ((Set.Ioo 0 t) ×ˢ Set.univ) := by
    have := h.2.2.2.1.jointSmooth_right x t ht
    simpa only [hset] using this
  have hpos : ∀ q ∈ (Set.Ioo 0 t) ×ˢ (Set.univ : Set M), 0 < K x t q.2 q.1 := by
    intro q hq
    exact h.2.2.2.2.1 x t ht q.2 q.1 ⟨le_of_lt hq.1.1, lt_trans hq.1.2 htT⟩ hq.1.2
  have hpref := prefactor_jointSmooth (I := I) (M := M) (t := t)
  have hdiv : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => K x t q.2 q.1 / perelmanDensityPrefactor 3 (t - q.1))
      ((Set.Ioo 0 t) ×ˢ Set.univ) :=
    hK.div₀ hpref (fun q hq => (prefactor_pos 3 (sub_pos.mpr hq.1.2)).ne')
  have hlog : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Real.log : ℝ → ℝ) {0}ᶜ := by
    rw [contMDiffOn_iff_contDiffOn]
    exact Real.contDiffOn_log
  have hcomp : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        Real.log (K x t q.2 q.1 / perelmanDensityPrefactor (Module.finrank ℝ E) (t - q.1)))
      ((Set.Ioo 0 t) ×ˢ Set.univ) := by
    rw [hn]
    exact hlog.comp hdiv (fun q hq => (div_pos (hpos q hq)
      (prefactor_pos 3 (sub_pos.mpr hq.1.2))).ne')
  refine hcomp.neg.congr (fun q hq => ?_)
  simp only [conjHeatKernelPotential, perelmanPotential]


/-- **Perelman's pointwise inequality `v ≤ 0` at a regular pole `0 < s < t`**, obtained by
applying the pending declaration `Pending.perelman_cor9_3` to the time restriction
`D' = closed (s/2) t` of the flow.  This uses `isSolutionOn_restrictTime` and identifies the
conjugate heat kernel with its potential via `density_potential`.

The restriction makes `D'.carrier ∩ Iio t = Ico (s/2) t ⊆ Ioo 0 t`, so
`conjHeatKernelPotential_jointSmooth` supplies the Corollary 9.3 joint-smoothness hypothesis;
there is no `hfjoint` argument.  The endpoint `s = 0` is not covered by this theorem. -/
theorem perelmanV_nonpos_of_regular
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3)
    {x : M} {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 T) (hst : s < t) (y : M) :
    GenericTypeI.PendingPreview.perelmanV (I := I) S 3 t
      (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) s y ≤ 0 := by
  classical
  have hbd : BoundarylessManifold I M := h.1
  have htpos : 0 < t := lt_of_lt_of_le hs.1 hst.le
  set s0 : ℝ := s / 2 with hs0
  have hs0pos : 0 < s0 := by rw [hs0]; linarith [hs.1]
  have hs0s : s0 < s := by rw [hs0]; linarith [hs.1]
  have hs0t : s0 < t := lt_trans hs0s hst
  let D' : RealTimeInterval := RealTimeInterval.closed s0 t hs0t.le
  let S' : SolutionOn (I := I) (M := M) D' :=
    solutionOnRestrictTime (I := I) (M := M) (D' := D') S
  have hcar : D'.carrier ⊆ (RealTimeInterval.closedOpen 0 T hT).carrier := by
    intro r hr
    exact ⟨le_of_lt (lt_of_lt_of_le hs0pos hr.1), lt_of_le_of_lt hr.2 ht.2⟩
  have hreg : D'.regular ⊆ (RealTimeInterval.closedOpen 0 T hT).regular := by
    intro r hr
    exact ⟨lt_of_lt_of_le hs0pos hr.1.le, lt_of_lt_of_le hr.2 ht.2.le⟩
  have hS' : IsSolutionOn (I := I) S' := isSolutionOn_restrictTime h.2.1 hcar hreg
  have hD' : D'.IsGenuine := RealTimeInterval.closed_isGenuine hs0t
  have hfjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => conjHeatKernelPotential (E := E) K x t q.2 q.1)
      ((D'.carrier ∩ Set.Iio t) ×ˢ Set.univ) := by
    have h := conjHeatKernelPotential_jointSmooth (S := S) (K := K) (x := x) h hn ht
    refine h.mono (Set.prod_mono ?_ Set.Subset.rfl)
    intro r hr
    exact ⟨lt_of_lt_of_le hs0pos hr.1.1, hr.2⟩
  have hUK : ∀ r ∈ Set.Ico 0 T, r < t → ∀ y' : M,
      GenericTypeI.PendingPreview.perelmanU (M := M) 3 t
        (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r y' = K x t y' r := by
    intro r hr hrt y'
    have hpos : ∀ y'' : M, 0 < K x t y'' r := fun y'' => h.2.2.2.2.1 x t ht y'' r hr hrt
    have hdens := density_potential (M := M) 3 (fun y'' => K x t y'' r) (sub_pos.mpr hrt) hpos
    simpa only [GenericTypeI.PendingPreview.perelmanU, perelmanDensity, conjHeatKernelPotential,
      perelmanDensityPrefactor, hn] using congrFun hdens y'
  have hUK' : ∀ r ∈ Set.Ico 0 T, r < t → ∀ y' : M,
      GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
        (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r y' = K x t y' r := by
    intro r hr hrt y'
    rw [hn]
    exact hUK r hr hrt y'
  have hu : ∀ r ∈ D'.regular, r < t → ∀ y' : M,
      conjHeatOp (I := I) S' (GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
        (fun r y' => conjHeatKernelPotential (E := E) K x t y' r)) r y' = 0 := by
    intro r hr hrt y'
    have hrD : r ∈ Set.Ico 0 T := hcar (D'.regular_subset hr)
    have hrpos : 0 < r := lt_trans hs0pos hr.1
    have hev : (fun r' : ℝ => GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
        (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r' y') =ᶠ[𝓝 r]
        fun r' => K x t y' r' := by
      filter_upwards [isOpen_Iio.mem_nhds hrt, isOpen_Ioi.mem_nhds hrpos] with r' hrt' hrp'
      exact hUK' r' ⟨le_of_lt hrp', lt_of_lt_of_le hrt' ht.2.le⟩ hrt' y'
    have hslice : GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
        (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r = fun z => K x t z r := by
      funext z
      exact hUK' r hrD hrt z
    unfold conjHeatOp
    rw [hev.deriv_eq, hslice]
    exact h.2.2.1.conjHeatOp_eq_zero x ht (hreg hr) hrt y'
  have hdelta : ∀ φ : M → ℝ, Continuous φ →
      Tendsto
        (fun r : ℝ => ∫ y' , φ y' *
          GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
            (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r y'
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r))
        (nhdsWithin t (D'.carrier ∩ Set.Iio t)) (𝓝 (φ x)) := by
    intro φ hφ
    have hbase : Tendsto
        (fun r : ℝ => ∫ y' , φ y' * K x t y' r
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r))
        (nhdsWithin t ((RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iio t))
        (𝓝 (φ x)) :=
      h.2.2.1.conj_heat_terminal x t ht φ hφ
    have hsub : D'.carrier ∩ Set.Iio t ⊆
        (RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iio t := by
      intro r hr
      exact ⟨hcar hr.1, hr.2⟩
    have hbase' := hbase.mono_left (nhdsWithin_mono t hsub)
    have hfun : (fun r : ℝ => ∫ y' , φ y' * K x t y' r
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r))
        =ᶠ[nhdsWithin t (D'.carrier ∩ Set.Iio t)]
        (fun r : ℝ => ∫ y' , φ y' *
          GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
            (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r y'
          ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
      simp only
      rw [hUK' r (hcar hr.1) hr.2 y']
    exact hbase'.congr' hfun
  have hv := GenericTypeI.Blackbox.perelman_cor9_3 (E := E) (H := H) (I := I) (M := M)
    D' hD' S' hS' x t ⟨hs0t.le, le_rfl⟩
    (fun r hr => le_of_lt (lt_of_lt_of_le hs0pos hr.1)) (fun r hr => hr.2)
    (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) hfjoint hu hdelta
  have hv_s := hv s ⟨le_of_lt hs0s, hst.le⟩ hst y
  simp only [GenericTypeI.PendingPreview.perelmanV, GenericTypeI.PendingPreview.perelmanU,
    hn, S', solutionOnRestrictTime] at hv_s ⊢
  exact hv_s


/-- The conjugate heat kernel is recovered from its potential:
`perelmanU (finrank) t (conjHeatKernelPotential K x t ·) r y = K x t y r` for `r < t`. -/
theorem perelmanU_conjHeatKernel_eq
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3)
    {x : M} {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    {r : ℝ} (hr : r ∈ Set.Ico 0 T) (hrt : r < t) (y : M) :
    GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
      (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) r y = K x t y r := by
  have hpos : ∀ y' : M, 0 < K x t y' r := fun y' => h.2.2.2.2.1 x t ht y' r hr hrt
  have hdens := density_potential (M := M) 3 (fun y' => K x t y' r) (sub_pos.mpr hrt) hpos
  simpa only [GenericTypeI.PendingPreview.perelmanU, perelmanDensity, conjHeatKernelPotential,
    perelmanDensityPrefactor, hn] using congrFun hdens y

/-- Positivity of the conjugate heat kernel potential factor at a regular pole. -/
theorem perelmanU_pos_of_regular
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3)
    {x : M} {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    {s : ℝ} (hs : s ∈ Set.Ico 0 T) (hst : s < t) (y : M) :
    0 < GenericTypeI.PendingPreview.perelmanU (M := M) (Module.finrank ℝ E) t
      (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) s y := by
  rw [perelmanU_conjHeatKernel_eq h hn ht hs hst y]
  exact h.2.2.2.2.1 x t ht y s hs hst

/-- **Perelman's pointwise inequality `w ≤ 0`** at a regular pole:
`(t-s)(2Δf - |∇f|² + R) + f - 3 ≤ 0` for the conjugate heat potential `f`, for every `0 < s < t`.
This is the divided form of `perelmanV_nonpos_of_regular`, using positivity of the heat kernel. -/
theorem perelmanW_nonpos_of_regular
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3)
    {x : M} {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 T) (hst : s < t) (y : M) :
    (t - s) * (2 * laplacianAt (I := I) (flowG (I := I) S) s
          (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y -
        (S.base.metric s).inner y
          (gradientFun (I := I) (S.base.metric s)
            (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y)
          (gradientFun (I := I) (S.base.metric s)
            (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y) +
        S.scalar s y) + conjHeatKernelPotential (E := E) K x t y s - 3 ≤ 0 := by
  have hv := perelmanV_nonpos_of_regular (x := x) h hn ht hs hst y
  have hu := perelmanU_pos_of_regular (x := x) h hn ht ⟨le_of_lt hs.1, hs.2⟩ hst y
  have hmul : ((t - s) * (2 * laplacianAt (I := I) (flowG (I := I) S) s
          (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y -
        (S.base.metric s).inner y
          (gradientFun (I := I) (S.base.metric s)
            (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y)
          (gradientFun (I := I) (S.base.metric s)
            (fun y' => conjHeatKernelPotential (E := E) K x t y' s) y) +
        S.scalar s y) + conjHeatKernelPotential (E := E) K x t y s - 3) *
        GenericTypeI.PendingPreview.perelmanU (M := M) 3 t
          (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) s y ≤ 0 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
    simpa only [GenericTypeI.PendingPreview.perelmanV] using hv
  have hu3 : 0 < GenericTypeI.PendingPreview.perelmanU (M := M) 3 t
      (fun r y' => conjHeatKernelPotential (E := E) K x t y' r) s y := by
    simpa only [hn] using hu
  exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hmul) hu3


end TimeRestriction


/-- Bamler's Theorem 7.1 with `n = 3` gives, at a regular pole `(x,t)` of a closed flow and for
any earlier slice `s < t`, the pointwise bound
`K(x,t;y,s) ≤ C₀ ((3 - R_min τ)/τ)^{3/2} e^{-N}` whenever `R ≥ R_min` on the slab and
`R_min τ ≤ 3`.  Composing this with the definition `K = (4πτ)^{-3/2} e^{-f}` of the conjugate
heat kernel potential and with `N ≥ -Y` yields the lower bound `f ≥ -Y - F`, with `F` depending
only on `C₀(3)`, the dimension and the scaled lower bound `Kc` for the scalar curvature.

This is the sentence "Bamler's pointwise heat-kernel bound [Theorem 7.1], applied first at
regular poles and then in the limit on the fixed slice, gives `f ≥ -C(Y,K)`" of
`paper/generic-type-i.tex:1145--1147`.  For terminal kernels the passage to the limit is the
separate content of `lem:br-terminal-measures`; see `the project notes`. -/
theorem exists_conjHeatKernelPotential_lower_bound
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3) (Kc : ℝ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ (Y : ℝ) (x : M) (t s : ℝ) (_ht : t ∈ Set.Ico 0 T) (_hs : s ∈ Set.Ico 0 T),
        s < t →
        -Y ≤ pointedNashEntropy (I := I) S K x t (t - s) →
        (∀ u ∈ Set.Icc s t, ∀ y : M, -Kc ≤ (t - s) * S.scalar u y) →
        ∀ y : M,
          -Y - F ≤ conjHeatKernelPotential (E := E) K x t y s := by
  classical
  have hbd : BoundarylessManifold I M := h.1
  obtain ⟨C₀, hC₀pos, hbody⟩ := GenericTypeI.Blackbox.bamEntropy_thm7_1 3
  refine ⟨max 0 (Real.log (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2))),
    le_max_left _ _, ?_⟩
  intro Y x t s ht hs hst hN hR y
  have hτpos : 0 < t - s := sub_pos.mpr hst
  have hdim : (Module.finrank ℝ E : ℝ) = 3 := by rw [hn]; norm_num
  have hposK : ∀ y' : M, 0 < K x t y' s := fun y' =>
    h.2.2.2.2.1 x t ht y' s hs hst
  have hRm : ∀ u ∈ (RealTimeInterval.closedOpen 0 T hT).carrier, s ≤ u → u ≤ t → ∀ z : M,
      min (-(Kc) / (t - s)) 0 ≤ S.scalar u z := by
    intro u hu hsu hut z
    have hmem : u ∈ Set.Icc s t := ⟨hsu, hut⟩
    have h1 : -(Kc) / (t - s) ≤ S.scalar u z := by
      have := hR u hmem z
      rw [div_le_iff₀ hτpos]
      linarith
    exact le_trans (min_le_left _ _) h1
  have hnn : 0 ≤ (Module.finrank ℝ E : ℝ) - min (-(Kc) / (t - s)) 0 * (t - s) := by
    rw [hdim]
    have hmin0 : min (-(Kc) / (t - s)) 0 ≤ 0 := min_le_right _ _
    nlinarith
  have hKbound :
      K x t y s ≤ C₀ * Real.rpow (3 - min (-(Kc) / (t - s)) 0 * (t - s)) ((3 : ℝ) / 2) /
        Real.rpow (t - s) ((3 : ℝ) / 2) *
        Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
    have hb := hbody (E := E) (H := H) (I := I) (M := M) hn
      (RealTimeInterval.closedOpen 0 T hT) (RealTimeInterval.closedOpen_isGenuine hT)
      S h.2.1 K h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 x t ht y s hs hst
      (min (-(Kc) / (t - s)) 0) hRm hnn
    simpa only [hdim, ← Real.rpow_eq_pow] using hb
  have hdens := congrFun
    (perelmanDensity_conjHeatKernelPotential (E := E) K x hst hposK) y
  have hdens' : perelmanDensityPrefactor (Module.finrank ℝ E) (t - s) *
      Real.exp (-(conjHeatKernelPotential (E := E) K x t y s)) = K x t y s := by
    simpa only [perelmanDensity] using hdens
  have hfpos : 0 < perelmanDensityPrefactor (Module.finrank ℝ E) (t - s) :=
    prefactor_pos _ hτpos
  have hpref_eq : perelmanDensityPrefactor (Module.finrank ℝ E) (t - s) =
      Real.rpow (4 * Real.pi * (t - s)) (-(3 : ℝ) / 2) := by
    rw [perelmanDensityPrefactor, hdim]
  have h3 : 3 - min (-(Kc) / (t - s)) 0 * (t - s) = 3 + max Kc 0 := by
    rcases le_total Kc 0 with hKc | hKc
    · have hle : 0 ≤ -(Kc) / (t - s) := div_nonneg (by linarith) hτpos.le
      rw [min_eq_right hle, max_eq_right hKc]
      field_simp
      ring
    · have hle : -(Kc) / (t - s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hτpos.le
      rw [min_eq_left hle, max_eq_left hKc]
      field_simp
      ring
  have hexp_le :
      Real.exp (-(conjHeatKernelPotential (E := E) K x t y s)) ≤
        (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
    have hdiv : Real.exp (-(conjHeatKernelPotential (E := E) K x t y s)) =
        K x t y s / perelmanDensityPrefactor (Module.finrank ℝ E) (t - s) := by
      rw [← hdens']
      field_simp [hfpos.ne']
    rw [hdiv]
    refine le_trans (div_le_div_of_nonneg_right hKbound hfpos.le) ?_
    have hpref_inv : Real.rpow (4 * Real.pi * (t - s)) (-(3 : ℝ) / 2) =
        (Real.rpow (4 * Real.pi * (t - s)) ((3 : ℝ) / 2))⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(3 / 2) by norm_num]
      simpa only [← Real.rpow_eq_pow] using
        Real.rpow_neg (x := 4 * Real.pi * (t - s)) (by positivity) ((3 : ℝ) / 2)
    have hsplit : Real.rpow (4 * Real.pi * (t - s)) ((3 : ℝ) / 2) =
        Real.rpow (4 * Real.pi) ((3 : ℝ) / 2) * Real.rpow (t - s) ((3 : ℝ) / 2) := by
      have h := Real.mul_rpow (x := 4 * Real.pi) (y := t - s) (z := (3 : ℝ) / 2)
        (by positivity) hτpos.le
      rw [← Real.rpow_eq_pow] at h
      rw [show 4 * Real.pi * (t - s) = 4 * Real.pi * (t - s) by ring]
      exact h
    have hτpow_ne : Real.rpow (t - s) ((3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hτpos _).ne'
    have hkey : C₀ * Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2) /
        Real.rpow (t - s) ((3 : ℝ) / 2) *
        Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) *
        Real.rpow (4 * Real.pi * (t - s)) ((3 : ℝ) / 2) =
        (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
      have hmul : Real.rpow ((4 * Real.pi) * (3 + max Kc 0)) ((3 : ℝ) / 2) =
          Real.rpow (4 * Real.pi) ((3 : ℝ) / 2) *
            Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2) := by
        simpa only [← Real.rpow_eq_pow] using Real.mul_rpow (x := 4 * Real.pi)
          (y := 3 + max Kc 0) (z := (3 : ℝ) / 2) (by positivity) (by positivity)
      have hτdiv : Real.rpow (t - s) ((3 : ℝ) / 2) / Real.rpow (t - s) ((3 : ℝ) / 2) = 1 :=
        div_self hτpow_ne
      calc
        C₀ * Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2) /
              Real.rpow (t - s) ((3 : ℝ) / 2) *
              Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) *
              Real.rpow (4 * Real.pi * (t - s)) ((3 : ℝ) / 2)
            = C₀ * Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2) *
                Real.rpow (4 * Real.pi) ((3 : ℝ) / 2) *
                Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) *
                (Real.rpow (t - s) ((3 : ℝ) / 2) /
                  Real.rpow (t - s) ((3 : ℝ) / 2)) := by
              rw [hsplit]
              field_simp [hτpow_ne]
        _ = C₀ * Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2) *
                Real.rpow (4 * Real.pi) ((3 : ℝ) / 2) *
                Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
              rw [hτdiv, mul_one]
        _ = C₀ * (Real.rpow (4 * Real.pi) ((3 : ℝ) / 2) *
                Real.rpow (3 + max Kc 0) ((3 : ℝ) / 2)) *
                Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
              ring
        _ = (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) *
                Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) := by
              rw [show 4 * Real.pi * (3 + max Kc 0) = (4 * Real.pi) * (3 + max Kc 0) by ring,
                ← hmul]
    rw [hpref_eq, hpref_inv, div_inv_eq_mul, h3]
    exact hkey.le
  have hApos : 0 < C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2) :=
    mul_pos hC₀pos (Real.rpow_pos_of_pos (by positivity) _)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  have hlogmul : Real.log ((C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) *
      Real.exp (-pointedNashEntropy (I := I) S K x t (t - s))) =
      Real.log (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) -
        pointedNashEntropy (I := I) S K x t (t - s) := by
    rw [Real.log_mul hApos.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [hlogmul] at hlog
  have hF : Real.log (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2)) ≤
      max 0 (Real.log (C₀ * Real.rpow (4 * Real.pi * (3 + max Kc 0)) ((3 : ℝ) / 2))) :=
    le_max_right _ _
  linarith


/-- The Chernoff-bound (optimization over `lam`) step of the proof of `lem:br-entropy-tail`
(`paper/generic-type-i.tex:1135--1140`), in its measure-theoretic `ℝ≥0∞` form.

If a probability measure `ν` on a measurable space satisfies the exponential moment bound
`∫ e^{lam D} dν ≤ e^{lam² + lam m}` for every `lam ≥ 0`, then
`ν{D ≥ b} ≤ e^{-(b-m)_+²/4}`.  The manuscript obtains this with `m = √(H_3)` in units `tau = 1`,
i.e. `m = √(H_3 tau)` in general; the exponential moment bound itself comes from the Bochner
identity and the maximum principle for the heat semigroup (`P_{s,u}`), which is not formalized
here.  The `ℝ≥0∞` formulation allows an infinite exponential moment and needs no integrability
side condition; `ENNReal.ofReal_integral_eq_lintegral_ofReal` converts a finite real-valued
moment bound into this hypothesis. -/
theorem gaussianTail_of_expMoment
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {D : X → ℝ} (hD : Measurable D) {m b : ℝ}
    (hmoment : ∀ lam : ℝ, 0 ≤ lam →
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * D x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (lam ^ 2 + lam * m))) :
    ν {x | b ≤ D x} ≤ ENNReal.ofReal (Real.exp (-(max 0 (b - m)) ^ 2 / 4)) := by
  rcases lt_or_ge b m with hbm | hbm
  · have h1 : ν {x | b ≤ D x} ≤ 1 := prob_le_one
    have h2 : max 0 (b - m) = 0 :=
      le_antisymm (max_le (le_refl 0) (by linarith)) (le_max_left _ _)
    rw [h2]
    simpa using h1
  · have hb0 : 0 ≤ b - m := by linarith
    have hmax : max 0 (b - m) = b - m :=
      le_antisymm (max_le hb0 le_rfl) (le_max_right _ _)
    set lam : ℝ := (b - m) / 2 with hlam
    have hlampos : 0 ≤ lam := by rw [hlam]; linarith
    have hset : MeasurableSet {x | b ≤ D x} := hD measurableSet_Ici
    have hstep1 : ν {x | b ≤ D x} ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (D x - b))) ∂ν := by
      calc
        ν {x | b ≤ D x}
            = ∫⁻ x, ({x | b ≤ D x}).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν :=
              (lintegral_indicator_one hset).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (D x - b))) ∂ν := by
              apply lintegral_mono
              intro x
              by_cases hx : x ∈ {x | b ≤ D x}
              · have hxb : b ≤ D x := hx
                rw [Set.indicator_of_mem hx, one_le_ofReal]
                exact Real.one_le_exp (mul_nonneg hlampos (by linarith))
              · rw [Set.indicator_of_notMem hx]
                positivity
    have hstep2 : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (D x - b))) ∂ν =
        ENNReal.ofReal (Real.exp (-(lam * b))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (lam * D x)) ∂ν := by
      have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (lam * D x))) :=
        ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul hD))
      rw [← lintegral_const_mul (ENNReal.ofReal (Real.exp (-(lam * b)))) hmeas]
      apply lintegral_congr
      intro x
      rw [show lam * (D x - b) = -(lam * b) + lam * D x by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hstep3 : ENNReal.ofReal (Real.exp (-(lam * b))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (lam * D x)) ∂ν ≤
        ENNReal.ofReal (Real.exp (-(max 0 (b - m)) ^ 2 / 4)) := by
      have hm := hmoment lam hlampos
      have hmul : ENNReal.ofReal (Real.exp (-(lam * b))) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (lam * D x)) ∂ν) ≤
          ENNReal.ofReal (Real.exp (-(lam * b))) *
            ENNReal.ofReal (Real.exp (lam ^ 2 + lam * m)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      refine le_trans hmul (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      rw [← Real.exp_add]
      congr 1
      rw [hmax, hlam]
      field_simp
      ring
    exact le_trans hstep1 (le_trans (le_of_eq hstep2) hstep3)

/-- The smooth-density conclusion of `lem:br-terminal-measures` yields the smooth positive
potential used in `lem:br-entropy-tail`.

This closes the statement-layer issue recorded in `the project notes` *conditionally* on the manuscript's
Lemma `lem:br-terminal-measures` (`LemBrTerminalMeasuresStatement`, stated as a `Prop` in
`GenericTypeI/Statements/Section05Early.lean`): if that lemma is granted, every terminal kernel
`z` has a smooth positive density on every slice, so `terminalKernelDensity z s` is the genuine
density `(4πτ)^{-3/2}e^{-f}` and `terminalKernelPotential z s` is the manuscript's `f`.  Neither
`LemBrTerminalMeasuresStatement` nor this consequence is among the five inputs named by the
packet. -/
theorem hasSmoothDensity_of_lemBrTerminalMeasures
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (hn : Module.finrank ℝ E = 3)
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hTM : LemBrTerminalMeasuresStatement (S := S) (K := K))
    (z : TerminalKernel S K) :
    HasSmoothDensity (S := S) (K := K) z := by
  obtain ⟨-, hconv, -⟩ := hTM hn h
  obtain ⟨x, t, _ht, _hlim, ρ, hρ, _hdens⟩ := hconv z
  intro s hs
  refine ⟨ρ s, hρ.1 s hs, hρ.2.1 s hs, ?_⟩
  rw [TerminalKernel.measureVal_of_mem z hs]
  exact hρ.2.2 s hs

/-- Bamler's Theorem 7.2 (`bamEntropy_thm7_2`), instantiated at dimension `3`: the pointwise
Gaussian upper bound at an `H_3`-center `z` of the conjugate heat kernel probability
`ν_{x,t;s}`,
`K(x,t;y,s) ≤ C ((3 - R_min τ)/τ)^{3/2} e^{-N} e^{-d_{g(s)}(z,y)²/((8+ε)τ)}`,
with `C = Cfun (R_min τ) ε`.  Taking `R_min = min (-Kc/τ) 0` makes `R_min τ = min (-Kc) 0`,
so the constant depends only on `Kc` and `ε` (and the dimension, fixed to `3`), not on the flow,
the pole, or the slice.

This is the pointwise bound used in the proof of `lem:br-entropy-tail`
(`paper/generic-type-i.tex:1146`, "Bamler's pointwise heat-kernel bound ... applied first at
regular poles").  It is a pointwise *density* bound; on its own it does not bound the
`ν`-measure of a tail uniformly (see the discussion in `the project notes` §5.1), which is why the
exponential moment bound of the heat semigroup is a separate input. -/
theorem exists_heatKernelGaussianBound_of_bamler
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (h : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hn : Module.finrank ℝ E = 3) (Kc ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s t : ℝ} (hs : s ∈ Set.Ico 0 T) (ht : t ∈ Set.Ico 0 T)
      (hst : s < t) (_hR : ∀ u ∈ Set.Icc s t, ∀ y : M, -Kc ≤ (t - s) * S.scalar u y),
      ∀ {x z : M},
      GenericTypeI.PendingPreview.IsHnCenter (I := I) S K h.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2.1 x t z s hs ht hst.le →
      ∀ y : M,
        K x t y s ≤
          C * Real.exp (-pointedNashEntropy (I := I) S K x t (t - s)) /
            Real.rpow (t - s) ((3 : ℝ) / 2) *
            Real.exp (-((riemannianEDistOf (I := I) (S.base.metric s) z y).toReal) ^ 2 /
              ((8 + ε) * (t - s))) := by
  classical
  have hbd : BoundarylessManifold I M := h.1
  obtain ⟨Cfun, hCfunpos, hCfun⟩ := GenericTypeI.Blackbox.bamEntropy_thm7_2 3
  refine ⟨Cfun (min (-Kc) 0) ε, hCfunpos _ _, ?_⟩
  intro s t hs ht hst hR x z hz y
  have hτpos : 0 < t - s := sub_pos.mpr hst
  have hdim : (Module.finrank ℝ E : ℝ) = 3 := by rw [hn]; norm_num
  have hRm : ∀ u ∈ (RealTimeInterval.closedOpen 0 T hT).carrier, s ≤ u → u ≤ t → ∀ w : M,
      min (-(Kc) / (t - s)) 0 ≤ S.scalar u w := by
    intro u hu hsu hut w
    have hmem : u ∈ Set.Icc s t := ⟨hsu, hut⟩
    have h1 : -(Kc) / (t - s) ≤ S.scalar u w := by
      have := hR u hmem w
      rw [div_le_iff₀ hτpos]
      linarith
    exact le_trans (min_le_left _ _) h1
  have hprod : min (-(Kc) / (t - s)) 0 * (t - s) = min (-Kc) 0 := by
    rcases le_total Kc 0 with hKc | hKc
    · have hle : 0 ≤ -(Kc) / (t - s) := div_nonneg (by linarith) hτpos.le
      rw [min_eq_right hle, zero_mul, min_eq_right (by linarith)]
    · have hle : -(Kc) / (t - s) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hτpos.le
      rw [min_eq_left hle, min_eq_left (by linarith)]
      field_simp
  have h72 := hCfun (E := E) (H := H) (I := I) (M := M) hn
    (RealTimeInterval.closedOpen 0 T hT) (RealTimeInterval.closedOpen_isGenuine hT)
    S h.2.1 K h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 s hs t ht hst
    (min (-(Kc) / (t - s)) 0) hRm
  have hmain := ((h72 ε hε).1 x y y z hz).1
  rw [hprod] at hmain
  simpa only [heatKernelGaussianBound, riemannianDistReal, hdim] using hmain

/-- The exponential moment bound for the distance `D = d_g(p,·)`, which is the output of the
heat-semigroup argument in the proof of `lem:br-entropy-tail`
(`paper/generic-type-i.tex:1129--1140`).

This is stated as a `Prop`.  No headline theorem is present; the only current users are the
conditional terminal-tail lemmas below.  It is the exact analytic input that is missing from the
formal library: the Bochner identity for
`|∇P_{s,u}D|²`, the maximum-principle comparison for `exp(λ²(u-s)+λP_{s,u}D)`, and the resulting
`log ∫ e^{λD} dν ≤ λ² + λ∫D dν`.  `terminalKernel_gaussianTail_of_expMoment` below shows that this
declaration *suffices* for the Gaussian tail of the conjugate heat measure; no proof of it is
given here. -/
def ExpMomentBound
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M) (ν : Measure M) (p : M) (m : ℝ) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    ∫⁻ y, ENNReal.ofReal
        (Real.exp (lam * (riemannianEDistOf (I := I) g p y).toReal)) ∂ν ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 + lam * m))

section TerminalMeasureInstances

local instance entropyTailLocalInst1 : MeasurableSpace M := borel M

local instance entropyTailLocalInst2 : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- **Instantiation of the Chernoff lemma for the actual terminal-kernel measure.**  If the
conjugate heat measure `ν_{z;s}` of a terminal kernel satisfies the exponential moment bound
`ExpMomentBound (S.base.metric s) (z.measureVal s) p m`, then its `p`-distance tail is Gaussian:
`ν_{z;s}{d_{g(s)}(p,y) ≥ b} ≤ e^{-(b-m)_+²/4}`.

This connects `gaussianTail_of_expMoment` to the actual measure `z.measureVal s` and the actual
Riemannian distance `(riemannianEDistOf (S.base.metric s) p ·).toReal`, and closes the
measurability side condition through joint continuity of the Riemannian distance.  The remaining
input `ExpMomentBound` is exactly the missing heat-semigroup estimate. -/
theorem terminalKernel_gaussianTail_of_expMoment
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (z : TerminalKernel S K) {s : ℝ} (hs : s ∈ Set.Ico 0 T) {p : M} {m b : ℝ}
    (hmoment : ExpMomentBound (I := I) (S.base.metric s) (z.measureVal s : Measure M) p m) :
    (z.measureVal s : Measure M)
        {y : M | b ≤ (riemannianEDistOf (I := I) (S.base.metric s) p y).toReal} ≤
      ENNReal.ofReal (Real.exp (-(max 0 (b - m)) ^ 2 / 4)) := by
  have hprob : IsProbabilityMeasure ((z.measureVal s : ProbabilityMeasure M) : Measure M) := by
    rw [TerminalKernel.measureVal_of_mem z hs]
    infer_instance
  have hcont : Continuous
      (fun y : M => (riemannianEDistOf (I := I) (S.base.metric s) p y).toReal) :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric s)).comp
      (continuous_const.prodMk continuous_id)
  exact @gaussianTail_of_expMoment M (inferInstance : MeasurableSpace M)
    ((z.measureVal s : ProbabilityMeasure M) : Measure M) hprob
    (fun y : M => (riemannianEDistOf (I := I) (S.base.metric s) p y).toReal)
    hcont.measurable m b hmoment

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- The terminal-kernel Gaussian tail in the exact form displayed in the manuscript's proof
(`paper/generic-type-i.tex:1140`): with `m = √(H_3 τ)`, `τ = T - s`,
`ν_{z;s}{d_{g(s)}(p,y) ≥ b} ≤ exp(-(b - √(H_3 τ))_+²/4)`, conditional on the exponential moment
bound `ExpMomentBound ... (√(H_3 (T-s)))`. -/
theorem terminalKernel_gaussianTail_sqrt_H3
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    [CompactSpace M] [ConnectedSpace M]
    (z : TerminalKernel S K) {s : ℝ} (hs : s ∈ Set.Ico 0 T) {p : M} {b : ℝ}
    (hmoment : ExpMomentBound (I := I) (S.base.metric s) (z.measureVal s : Measure M) p
      (Real.sqrt (H3Const * (T - s)))) :
    (z.measureVal s : Measure M)
        {y : M | b ≤ (riemannianEDistOf (I := I) (S.base.metric s) p y).toReal} ≤
      ENNReal.ofReal (Real.exp (-(max 0 (b - Real.sqrt (H3Const * (T - s)))) ^ 2 / 4)) :=
  terminalKernel_gaussianTail_of_expMoment (S := S) (K := K) z hs hmoment


end TerminalMeasureInstances

end FixedManifold

end GenericTypeI
