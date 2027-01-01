/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryTemporalBootstrap
import DifferentialGeometry.Analysis.Sobolev.Euclidean.SliceWkp
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeUniqueness
import Mathlib.Topology.Bases

/-! # Finite mixed weak jets on the original Ricci-flow cylinder -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal BigOperators InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Time is `none`; actual Euclidean chart coordinates are `some i`. -/
abbrev JetDirection (n : ℕ) := Option (Fin n)

/-- Literal directions in the original product normed space. -/
def jetDirection {n : ℕ} : JetDirection n → ℝ × EuclideanSpace ℝ (Fin n)
  | none => (1, 0)
  | some i => (0, EuclideanSpace.single i 1)

/-- Transparent distributional derivative on the original restricted product measure.
No new Sobolev carrier, quotient, norm or topology is introduced. -/
def HasProductWeakDerivative {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (v u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (d : JetDirection n) : Prop :=
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Integrable (fun p => u p * fderiv ℝ φ p (jetDirection d)) μ ∧
      Integrable (fun p => v p * φ p) μ ∧
      (∫ p, u p * fderiv ℝ φ p (jetDirection d) ∂μ) = -∫ p, v p * φ p ∂μ

/-- Finite weak derivative family in the existing scalar product-L² space.
Index lists are outermost-derivative first; entries above order m are unused. -/
def HasProductWeakJet {n : ℕ} (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) : Prop :=
  (J [] =ᵐ[μ] u) ∧ ∀ w, w.length < m → ∀ d,
    HasProductWeakDerivative μ Ω (J (d :: w)) (J w) d

/-- Finite sum on the genuine native L² norm, counting ordered derivative words. -/
def productJetNormSq {n : ℕ} (m : ℕ)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n, ‖J (List.ofFn w)‖ ^ 2

/-- Classical coefficient derivative, on the original product carrier. -/
def coefficientJet {n : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    List (JetDirection n) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ
  | [] => f
  | d :: w => fun p => fderiv ℝ (coefficientJet f w) p (jetDirection d)

/-- Ordered subword selected by positions, retaining all multiplicities. -/
def jetSubword {n : ℕ} (w : List (JetDirection n))
    (s : Finset (Fin w.length)) : List (JetDirection n) :=
  ((List.finRange w.length).filter (fun i => i ∈ s)).map (fun i => w.get i)

/-- The actual mixed-jet conclusion and exact coefficient Leibniz recurrence.
The outer H jet is read on the inner measure; no pointwise representative convention
or change of product carrier is assumed. -/
def ProductJetConclusion {n : ℕ} (m : ℕ) (N Vnorm Fnorm : ℝ)
    (lo hi c d : ℝ) (O O₀ : Set (EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (DU : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (HJ : List (JetDirection n) → Lp ℝ 2
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (J : List (JetDirection n) → Lp ℝ 2
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀))) : Prop :=
  let ν₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
  let Ω₀ := Ioo c d ×ˢ O₀
  HasProductWeakJet (m + 1) ν₀ Ω₀ U J ∧
  (∀ i, J [some i] =ᵐ[ν₀] DU i) ∧
  (∀ w₁ w₂, w₁.length ≤ m + 1 → w₂.length ≤ m + 1 →
    w₁.Perm w₂ → J w₁ = J w₂) ∧
  (∀ w, w.length ≤ m → ∀ i j,
    HasProductWeakDerivative ν₀ Ω₀ (Hess w i j) (J (some i :: w)) (some j)) ∧
  (∀ w, w.length ≤ m → ∀ i, ∀ᵐ t ∂volume.restrict (Icc c d),
    _root_.DeGiorgi.HasWeakPartialDeriv i
      (fun y => J (some i :: w) (t,y)) (fun y => J w (t,y)) O₀) ∧
  (∀ w, w.length ≤ m → ∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
    _root_.DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess w i j (t,y)) (fun y => J (some i :: w) (t,y)) O₀) ∧
  (∀ w, w.length ≤ m → J (none :: w) =ᵐ[ν₀] fun p =>
    (∑ i, ∑ j, B i j p * Hess w i j p) +
    (∑ i, b i p * J (some i :: w) p) + HJ w p +
    ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
      ((∑ i, ∑ j, coefficientJet (B i j) (jetSubword w s) p *
          Hess (jetSubword w sᶜ) i j p) +
       ∑ i, coefficientJet (b i) (jetSubword w s) p *
          J (some i :: jetSubword w sᶜ) p)) ∧
  productJetNormSq (m + 1) J +
    (∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n,
      ∑ i, ∑ j, ‖Hess (List.ofFn w) i j‖ ^ 2) ≤
        N * (Vnorm ^ 2 + Fnorm ^ 2 + productJetNormSq m HJ)

open DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Tensor.Coordinates
open scoped NNReal Matrix

/- Private native cutoff-lift mechanisms reused verbatim from frozen #736.
The dependency-closed span and immutable input are recorded in PRIVATE-REUSE-PLAN.json. -/
private lemma integral_sq_eq_norm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx]

private lemma smooth_grad_length_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := gradG g ⟨f, hf⟩
  have hc : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hn
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset g f hne)
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  simp only [hz, map_zero, Real.sqrt_zero]

private def compactScalar (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) : TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩

private lemma compactScalar_coe (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (scalarH1ToL2 g (compactScalar g hf hfc) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f := by
  rw [compactScalar, scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hfc) 2).coeFn_toLp

private lemma compactScalar_norm_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ‖compactScalar g hf hfc‖ ≤
      (eLpNorm f 2 (riemannianVolumeMeasure I M g)).toReal +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)).toReal := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    hf.continuous.memLp_of_hasCompactSupport hfc
  have hG := smooth_grad_length_memLp g hf hfc
  have hsq : ‖compactScalar g hf hfc‖ ^ 2 =
      (eLpNorm f 2 (riemannianVolumeMeasure I M g)).toReal ^ 2 +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)).toReal ^ 2 := by
    rw [compactScalar, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
      ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy,
      SmoothCcTensor.scalar0_ofScalar, ← integral_sq_eq_norm_sq hfm,
      ← integral_sq_eq_norm_sq hG]
    congr 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => (pow_two (f x)).symm
    · apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g f x))).symm
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 (riemannianVolumeMeasure I M g)),
    ENNReal.toReal_nonneg (a := eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)), norm_nonneg (compactScalar g hf hfc)]

private lemma smooth_chartPullback_norm_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Eucl → ℝ) (_hψ : ContDiff ℝ ∞ ψ)
      (_hψc : HasCompactSupport ψ) (_hψs : tsupport ψ ⊆ O),
      ∃ (hv : ContMDiff I 𝓘(ℝ) ∞ (Chart.chartPullback I α ψ))
        (hvc : HasCompactSupport (Chart.chartPullback I α ψ)),
        ‖compactScalar g hv hvc‖ ≤ C * (iteratedWeakSobolevNorm 1 2 ψ O).toReal := by
  obtain ⟨C, hC, hb⟩ := IntrinsicLp.exists_chartPullback_metricL2_error_bound g α hO hOc hOs
  refine ⟨2 * C, mul_nonneg (by norm_num) (zero_le_one.trans hC), ?_⟩
  intro ψ hψ hψc hψs
  have h0 : MemLp (fun x : M => Real.sqrt (g.inner x (0 : TangentSpace I x) 0)) 2
      (riemannianVolumeMeasure I M g) := by simp
  obtain ⟨hv, hvc, _, hscalar, hgrad⟩ := hb 0 0
    (IntrinsicLp.HasWeakRiemannianGradLp.zero g) MemLp.zero h0 (by simp)
    (Eventually.of_forall fun _ _ => rfl) ψ hψ hψc hψs
  have hW := MemWkp_of_smooth_compactSupport hO hψ hψc hψs (by norm_num : (1 : ℝ≥0∞) ≤ 2) 1
  have hneg : iteratedWeakSobolevNorm 1 2 (fun z => Chart.chartPushedRaw I α 0 z - ψ z) O =
      iteratedWeakSobolevNorm 1 2 ψ O := by
    have he : (fun z => Chart.chartPushedRaw I α 0 z - ψ z) = (-1 : ℝ) • ψ := by
      funext z
      simp [Chart.chartPushedRaw]
    rw [he]
    change iteratedWeakSobolevNorm 1 2 (fun z => (-1 : ℝ) * ψ z) O = _
    rw [wkpNorm_const_smul (by norm_num) hO hW (-1)]
    norm_num
  simp only [Pi.zero_apply, sub_zero, hneg] at hscalar hgrad
  have hfinite : ENNReal.ofReal C * iteratedWeakSobolevNorm 1 2 ψ O ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpNorm_lt_top_of_memWkp hW).ne
  have hs := ENNReal.toReal_mono hfinite hscalar
  have hg := ENNReal.toReal_mono hfinite hgrad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC)] at hs hg
  refine ⟨hv, hvc, (compactScalar_norm_le g hv hvc).trans ?_⟩
  nlinarith

omit [FiniteDimensional ℝ E] in
private lemma sobolev_sub_comm {O : Set Eucl} (hO : IsOpen O)
    {f h : Eucl → ℝ} (hf : MemWkp 1 2 f O) (hh : MemWkp 1 2 h O) :
    iteratedWeakSobolevNorm 1 2 (fun x => f x - h x) O =
      iteratedWeakSobolevNorm 1 2 (fun x => h x - f x) O := by
  simpa only [neg_one_mul, neg_sub, enorm_neg, enorm_one, one_mul] using
    wkpNorm_const_smul (by norm_num) hO (hh.sub (by norm_num) hO hf) (-1)

private lemma ae_zero_of_tendsto_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : ℕ → Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (ht : Tendsto f atTop (𝓝 v)) (hz : ∀ n, ∀ᵐ x ∂μ, x ∈ s → f n x = 0) :
    ∀ᵐ x ∂μ, x ∈ s → v x = 0 := by
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  have hJ (n) : J (f n) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) (f n),
      ae_restrict_of_ae (hz n), ae_restrict_mem hs,
      Lp.coeFn_zero ℝ 2 (μ.restrict s)] with x hx hh hxs hzero
    exact hx.trans ((hh hxs).trans hzero.symm)
  have hJv : J v = 0 := by
    apply tendsto_nhds_unique (J.continuous.tendsto v |>.comp ht)
    simpa only [Function.comp_def, hJ] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (μ.restrict s))) atTop (𝓝 0))
  have he : ∀ᵐ x ∂μ.restrict s, v x = 0 := by
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) v,
      Lp.coeFn_zero ℝ 2 (μ.restrict s)] with x hx hz
    rw [show Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) v = 0 from hJv] at hx
    exact hx.symm.trans hz
  exact (ae_restrict_iff' hs).mp he

private lemma exists_native_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Eucl → ℝ), MemWkp 1 2 f O → tsupport f ⊆ O →
      ∃ w : TensorH1Compl g 0 0,
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
          =ᵐ[volume.restrict O] f ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M g,
          x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
            scalarH1ToL2 g w x = 0) ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f O).toReal := by
  classical
  obtain ⟨C, hC, hb⟩ := smooth_chartPullback_norm_bound g α hO hOc hOs
  refine ⟨C, hC, ?_⟩
  intro f hf hfs
  have hfc : HasCompactSupport f :=
    hOc.of_isClosed_subset (isClosed_tsupport _) (hfs.trans subset_closure)
  let ε := fun j : ℕ => (1 : ℝ) / (j + 1)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs herr using fun j =>
    hf.exists_smooth_compactSupport_approx hO 1 2 (by norm_num) (by norm_num) hfc hfs (ε j) (hε j)
  choose hv hvc hbound using fun j => hb (φ j) (hφ j) (hφc j) (hφs j)
  let v := fun j => compactScalar g (hv j) (hvc j)
  have hφW : ∀ j, MemWkp 1 2 (φ j) O := fun j =>
    MemWkp_of_smooth_compactSupport hO (hφ j) (hφc j) (hφs j) (by norm_num) 1
  have hd (j k : ℕ) : dist (v j) (v k) ≤ C * (ε j + ε k) := by
    have hs : tsupport (fun x => φ j x - φ k x) ⊆ O :=
      (tsupport_sub _ _).trans (union_subset (hφs j) (hφs k))
    obtain ⟨hvd, hvdc, hbd⟩ := hb _ ((hφ j).sub (hφ k)) ((hφc j).sub (hφc k)) hs
    have hdiff : iteratedWeakSobolevNorm 1 2 (fun x => φ j x - φ k x) O ≤
        ENNReal.ofReal (ε j + ε k) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO
        ((hφW j).sub (by norm_num) hO hf) (hf.sub (by norm_num) hO (hφW k))
      simp only [sub_add_sub_cancel] at ht
      rw [sobolev_sub_comm hO (hφW j) hf] at ht
      exact ht.trans ((add_le_add (herr j) (herr k)).trans_eq
        (ENNReal.ofReal_add (hε j).le (hε k).le).symm)
    have hr := ENNReal.toReal_mono (by simp) hdiff
    rw [ENNReal.toReal_ofReal (add_nonneg (hε j).le (hε k).le)] at hr
    have he : Chart.chartPullback I α (fun z => φ j z - φ k z) =
        Chart.chartPullback I α (φ j) - Chart.chartPullback I α (φ k) := by
      funext x
      simp only [Pi.sub_apply, Chart.chartPullback]
      split_ifs <;> simp
    have hec : compactScalar g hvd hvdc = v j - v k := by
      apply scalarH1ToL2_injective g
      apply Lp.ext
      rw [map_sub]
      filter_upwards [compactScalar_coe g hvd hvdc, compactScalar_coe g (hv j) (hvc j),
        compactScalar_coe g (hv k) (hvc k),
        Lp.coeFn_sub (scalarH1ToL2 g (v j)) (scalarH1ToL2 g (v k))] with x hx hj hk hsub
      rw [hx, hsub, Pi.sub_apply]
      change _ = scalarH1ToL2 g (compactScalar g (hv j) (hvc j)) x -
        scalarH1ToL2 g (compactScalar g (hv k) (hvc k)) x
      rw [hj, hk]
      exact congrFun he x
    rw [dist_eq_norm, ← hec]
    exact hbd.trans (mul_le_mul_of_nonneg_left hr hC)
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have ht : Tendsto (fun j => C * (ε j + ε j)) atTop (𝓝 0) := by
      simpa only [zero_add, mul_zero] using (hεt.add hεt).const_mul C
    obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    exact ⟨n, fun j hj k hk => (hd j k).trans_lt (by have := hn j hj; have := hn k hk; nlinarith)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  have hR (j) : R (v j) = (hφW j).memLp.toLp (φ j) := by
    apply Lp.ext
    have ha := Chart.ae_chartInverse_eq_of_chartPullback g α hO.measurableSet hOc hOs
      (compactScalar_coe g (hv j) (hvc j))
    exact (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g (v j))).trans (ha.trans ((hφW j).memLp.coeFn_toLp).symm)
  have hRt : Tendsto (fun j => R (v j)) atTop (𝓝 (hf.memLp.toLp f)) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hεt.eventually (gt_mem_nhds hδ))
    refine ⟨n, fun j hj => ?_⟩
    rw [hR, dist_comm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have he := (eLpNorm_le_wkpNorm 1 2 O _).trans (herr j)
    have hr := ENNReal.toReal_mono (by simp) he
    rw [ENNReal.toReal_ofReal (hε j).le] at hr
    exact hr.trans_lt (hn j hj)
  have hRw : R w = hf.memLp.toLp f :=
    tendsto_nhds_unique (R.continuous.tendsto w |>.comp hw) hRt
  refine ⟨w, ?_, ?_, ?_⟩
  · change (R w : Eucl → ℝ) =ᵐ[volume.restrict O] f
    rw [hRw]
    exact hf.memLp.coeFn_toLp
  · have hW : IsOpen ((chartAt H α).source ∩
        (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O) := by
      have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
          (chartAt H α).source := by
        simpa only [extChartAt_source, Function.comp_def] using
          (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
      exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
    apply ae_zero_of_tendsto_Lp hW.measurableSet.compl (fun j => scalarH1ToL2 g (v j))
      ((scalarH1ToL2 g).continuous.tendsto w |>.comp hw)
    intro j
    filter_upwards [compactScalar_coe g (hv j) (hvc j)] with x hx hxW
    rw [hx]
    by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α _ hxs]
      exact image_eq_zero_of_notMem_tsupport fun hz => hxW ⟨hxs, hφs j hz⟩
    · exact Chart.chartPullback_apply_of_notMem α _ hxs
  · have hn (j : ℕ) : ‖v j‖ ≤ C * ((iteratedWeakSobolevNorm 1 2 f O).toReal + ε j) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO hf
        ((hφW j).sub (by norm_num) hO hf)
      simp only [add_sub_cancel] at ht
      rw [sobolev_sub_comm hO (hφW j) hf] at ht
      have he := ht.trans (add_le_add le_rfl (herr j))
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(wkpNorm_lt_top_of_memWkp hf).ne, by simp⟩) he
      rw [ENNReal.toReal_add (wkpNorm_lt_top_of_memWkp hf).ne (by simp),
        ENNReal.toReal_ofReal (hε j).le] at hr
      exact (hbound j).trans (mul_le_mul_of_nonneg_left hr hC)
    have hr : Tendsto (fun j => C * ((iteratedWeakSobolevNorm 1 2 f O).toReal + ε j))
        atTop (𝓝 (C * (iteratedWeakSobolevNorm 1 2 f O).toReal)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hεt).const_mul C
    exact le_of_tendsto_of_tendsto' (continuous_norm.tendsto w |>.comp hw) hr hn
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma ae_map_chartInverse_iff (α : M) (μ : Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I α).target) {P : M → Prop} :
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
  let T := (extChartAt I α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I α x, (extChartAt I α).map_source hx⟩,
          (extChartAt I α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I α).symm μ := by
    have ht : AEMeasurable (extChartAt I α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔ ∀ᵐ y ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (μ := η) (p := fun y => P ((extChartAt I α).symm y))).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma ae_chartLocalMeasure_of_ae (g : SmoothRiemannianMetric I M) (α : M)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂(modelHaar (E := E)).restrict (extChartAt I α).target,
      P ((extChartAt I α).symm y)) : ∀ᵐ x ∂chartLocalMeasure g α, P x := by
  let ν := (modelHaar (E := E)).restrict (extChartAt I α).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  have htarget : ∀ᵐ y ∂ν.withDensity d, y ∈ (extChartAt I α).target :=
    (withDensity_absolutelyContinuous ν d).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target (I := I) α))
  exact (ae_map_chartInverse_iff α (ν.withDensity d) htarget).mpr
    ((withDensity_absolutelyContinuous ν d).ae_le hP)


omit [I.Boundaryless] in
private lemma ae_on_chart_of_ae_inverse (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {W : Set M} (hW : MeasurableSet W) (hWs : W ⊆ (extChartAt I α).source)
    (hWO : ∀ x ∈ W, toEuclidean (extChartAt I α x) ∈ O) {P : M → Prop}
    (hP : ∀ᵐ z ∂volume.restrict O,
      P ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W, P x := by
  have ht : (toEuclidean (E := E)).symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' closure O)
  have hK : IsCompact K :=
    (hOc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (ht hy)
  have hWK : W ⊆ K := by
    intro x hx
    refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv (hWs hx)⟩
    exact ⟨toEuclidean (extChartAt I α x), subset_closure (hWO x hx),
      ContinuousLinearEquiv.symm_apply_apply _ _⟩
  have hEucl := (ae_restrict_iff' hO).mp hP
  have hemb : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E), hemb.ae_map_iff] at hEucl
  have hlocal : ∀ᵐ x ∂chartLocalMeasure g α, x ∈ W → P x := by
    apply ae_chartLocalMeasure_of_ae g α
    filter_upwards [ae_restrict_of_ae hEucl,
      ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy hyt hxW
    have hz := hWO _ hxW
    rw [(extChartAt I α).right_inv hyt] at hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy hz
  have hKae : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict K, x ∈ W → P x := by
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs]
    exact ae_restrict_of_ae hlocal
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWK hKae, ae_restrict_mem hW]
    with x hx hxW
  exact hx hxW


private lemma chart_pullback_eq_of_restriction (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (w : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hfs : tsupport f ⊆ O)
    (he : (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
      =ᵐ[volume.restrict O] f)
    (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g w x = 0) :
    (scalarH1ToL2 g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f := by
  let W := (chartAt H α).source ∩ (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
        (chartAt H α).source := by
      simpa only [extChartAt_source, Function.comp_def] using
        (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
    exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
  have heW : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
      scalarH1ToL2 g w x = Chart.chartPullback I α f x := by
    apply ae_on_chart_of_ae_inverse g α hO.measurableSet hOc hOs hW.measurableSet
      (by simpa only [extChartAt_source] using (inter_subset_left : W ⊆ _))
      (fun _ hx => hx.2)
    filter_upwards [he, chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g w), ae_restrict_mem hO.measurableSet] with z hz hr hzo
    rw [← hr, hz]
    have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      obtain ⟨y, hy, rfl⟩ := hOs (subset_closure hzo)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
    have hxs : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
        (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hzt
    rw [Chart.chartPullback_apply_of_mem α f hxs, (extChartAt I α).right_inv hzt,
      ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [(ae_restrict_iff' hW.measurableSet).mp heW, hz] with x hx hz
  by_cases hxW : x ∈ W
  · exact hx hxW
  · rw [hz hxW]
    symm
    by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α f hxs]
      exact image_eq_zero_of_notMem_tsupport fun hs => hxW ⟨hxs, hfs hs⟩
    · exact Chart.chartPullback_apply_of_notMem α f hxs

private lemma exists_chartPullback_native (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Eucl → ℝ), MemWkp 1 2 f O → tsupport f ⊆ O →
      ∃ w : TensorH1Compl g 0 0,
        (scalarH1ToL2 g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α f ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f O).toReal := by
  obtain ⟨C, hC, hb⟩ := exists_native_chartPullback g α hO hOc hOs
  refine ⟨C, hC, ?_⟩
  intro f hf hfs
  obtain ⟨w, hw, hz, hn⟩ := hb f hf hfs
  exact ⟨w, chart_pullback_eq_of_restriction g α hO hOc hOs w hfs hw hz, hn⟩

private lemma exists_measurable_native_lift
    {X L Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace Y] {ν : Measure Y}
    (J : X →L[ℝ] L) (hJ : Injective J) (f : Lp L 2 ν) (h : Lp ℝ 2 ν)
    (hr : ∀ᵐ t ∂ν, ∃ a : X, J a = f t ∧ ‖a‖ ≤ h t) :
    ∃ w : Lp X 2 ν, J.compLpL 2 ν w = f ∧ ‖w‖ ≤ ‖h‖ := by
  let e := J.continuous.measurableEmbedding hJ
  let w := fun t => e.invFun (f t)
  have hm : AEStronglyMeasurable w ν := by
    have hme := e.measurable_invFun.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable
    exact hme.aestronglyMeasurable
  have hw : ∀ᵐ t ∂ν, J (w t) = f t ∧ ‖w t‖ ≤ h t := by
    filter_upwards [hr] with t ht
    obtain ⟨a, ha, hn⟩ := ht
    have he : w t = a := by
      dsimp only [w]
      rw [← ha]
      exact e.leftInverse_invFun a
    rw [he]
    exact ⟨ha, hn⟩
  have hmem : MemLp w 2 ν := (Lp.memLp h).mono' hm (hw.mono fun _ ht => ht.2)
  refine ⟨hmem.toLp w, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL J (hmem.toLp w),
      hmem.coeFn_toLp, hw] with t ht hw' hwt
    exact ht.trans ((congrArg J hw').trans hwt.1)
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmem.coeFn_toLp, hw] with t ht hwt
    rw [ht]
    exact hwt.2.trans (le_abs_self _)

omit [I.Boundaryless] in
private lemma volume_restrict_chart_domain
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) =
      (((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' O)).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))).map (extChartAt I α).symm := by
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := (extChartAt I α).symm '' (e.symm '' closure O)
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hDs : e.symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hK : IsCompact K :=
    (hOc.image e.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono hDs)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (hDs hy)
  have hW : IsOpen W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact hc.isOpen_inter_preimage (chartAt H α).open_source (hO.preimage e.continuous)
  have hWK : W ⊆ K := by
    rintro x ⟨hx, hxo⟩
    refine ⟨extChartAt I α x, ⟨e (extChartAt I α x), subset_closure hxo, ?_⟩, ?_⟩
    · exact e.symm_apply_apply _
    · exact (extChartAt I α).left_inv (by simpa only [extChartAt_source_eq_chartAt_source] using hx)
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      (chartLocalMeasure g α).restrict W := by
    rw [← Measure.restrict_restrict_of_subset hWK,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs,
      Measure.restrict_restrict_of_subset hWK]
  have hm : AEMeasurable (extChartAt I α).symm
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hset : (extChartAt I α).symm ⁻¹' W ∩ (extChartAt I α).target = A := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      change (extChartAt I α).symm y ∈ (chartAt H α).source ∧
        extChartAt I α ((extChartAt I α).symm y) ∈ A at hy
      simpa only [(extChartAt I α).right_inv hyt] using hy.2
    · intro hy
      have hyt := hAs hy
      refine ⟨⟨?_, ?_⟩, hyt⟩
      · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
      · change extChartAt I α ((extChartAt I α).symm y) ∈ A
        rwa [(extChartAt I α).right_inv hyt]
  change (riemannianVolumeMeasure I M g).restrict W = _
  rw [hvol, chartLocalMeasure_def]
  change (Measure.map (extChartAt I α).symm
    (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
      (fun y => ENNReal.ofReal (chartDensityOnE g α y)))).restrict W = _
  rw [Measure.restrict_map_of_aemeasurable hm hW.measurableSet,
    restrict_withDensity', Measure.restrict_restrict'
      (measurableSet_extChartAt_target (I := I) α), hset]

omit [I.Boundaryless] in
private lemma exists_raw_chart_pullback_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Eucl → ℝ), Measurable f → tsupport f ⊆ O →
      eLpNorm (Chart.chartPullback I α f) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict O) := by
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := e.symm '' closure O
  have hK : IsCompact K := hOc.image e.symm.continuous
  have hKs : K ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hA : MeasurableSet A := (hO.preimage e.continuous).measurableSet
  have hW : MeasurableSet W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact (hc.isOpen_inter_preimage (chartAt H α).open_source
      (hO.preimage e.continuous)).measurableSet
  obtain ⟨D, hD⟩ := hK.bddAbove_image
    ((chartDensityOnE_contDiffOn g α).continuousOn.mono hKs)
  let L : ℝ := max D 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right D 1)
  refine ⟨max 1 (L ^ (1 / 2 : ℝ)), le_max_left _ _, ?_⟩
  intro f hfm hfs
  let v := Chart.chartPullback I α f
  have hvm : Measurable v := Chart.measurable_chartPullback α hfm
  let ν := ((modelHaar (E := E)).restrict A).withDensity
    (fun y => ENNReal.ofReal (chartDensityOnE g α y))
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      ν.map (extChartAt I α).symm := volume_restrict_chart_domain g α hO hOc hOs
  have hinv : AEMeasurable (extChartAt I α).symm ν :=
    ((aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_measure
      (Measure.restrict_mono hAs le_rfl)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : AEStronglyMeasurable v (ν.map (extChartAt I α).symm) :=
    hvm.aestronglyMeasurable
  have heq : W.indicator v = v := by
    funext x
    by_cases hxW : x ∈ W
    · exact Set.indicator_of_mem hxW v
    · rw [Set.indicator_of_notMem hxW]
      symm
      change Chart.chartPullback I α f x = 0
      by_cases hxs : x ∈ (chartAt H α).source
      · rw [Chart.chartPullback_apply_of_mem α f hxs]
        exact image_eq_zero_of_notMem_tsupport fun hx => hxW ⟨hxs, hfs hx⟩
      · exact Chart.chartPullback_apply_of_notMem α f hxs
  have hν : ν ≤ ENNReal.ofReal L • (modelHaar (E := E)).restrict A := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact (hD ⟨y, ⟨e y, subset_closure hy, e.symm_apply_apply y⟩, rfl⟩).trans
      (le_max_left D 1)
  have hcoord : eLpNorm (v ∘ (extChartAt I α).symm) 2
      ((modelHaar (E := E)).restrict A) = eLpNorm f 2 (volume.restrict O) := by
    have heqf : v ∘ (extChartAt I α).symm =ᵐ[(modelHaar (E := E)).restrict A] f ∘ e := by
      filter_upwards [ae_restrict_mem hA] with y hy
      have hyt := hAs hy
      have hxs : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        simpa only [extChartAt_source] using (extChartAt I α).map_target hyt
      simp only [Function.comp_apply, v, Chart.chartPullback_apply_of_mem α f hxs,
        (extChartAt I α).right_inv hyt, e]
    rw [eLpNorm_congr_ae heqf]
    exact eLpNorm_comp_measurePreserving hfm.aestronglyMeasurable
      ((show MeasurePreserving e (modelHaar (E := E)) volume from
        ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩).restrict_preimage
          hO.measurableSet)
  calc
    eLpNorm v 2 (riemannianVolumeMeasure I M g) =
        eLpNorm v 2 ((riemannianVolumeMeasure I M g).restrict W) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, heq]
    _ = eLpNorm (v ∘ (extChartAt I α).symm) 2 ν := by
      rw [hvol, eLpNorm_map_measure hmap hinv]
    _ ≤ (ENNReal.ofReal L) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (v ∘ (extChartAt I α).symm) 2 ((modelHaar (E := E)).restrict A) :=
      eLpNorm_le_of_measure_le_smul hν
    _ ≤ _ := by
      rw [hcoord]
      apply mul_le_mul_of_nonneg_right ?_ zero_le
      norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_pos hL]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

omit [I.Boundaryless] in
private lemma raw_chart_pullback_congr
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f h : Eucl → ℝ} (hfs : tsupport f ⊆ O) (hhs : tsupport h ⊆ O)
    (he : f =ᵐ[volume.restrict O] h) :
    Chart.chartPullback I α f =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α h := by
  let W := (chartAt H α).source ∩ (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
        (chartAt H α).source := by
      simpa only [extChartAt_source, Function.comp_def] using
        (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
    exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
  have hlocal : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
      Chart.chartPullback I α f x = Chart.chartPullback I α h x := by
    apply ae_on_chart_of_ae_inverse g α hO.measurableSet hOc hOs hW.measurableSet
      (by simpa only [extChartAt_source] using (inter_subset_left : W ⊆ _))
      (fun _ hx => hx.2)
    filter_upwards [he, ae_restrict_mem hO.measurableSet] with z hz hzo
    have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      obtain ⟨y, hy, rfl⟩ := hOs (subset_closure hzo)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
    have hxs : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
        (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hzt
    simpa only [Chart.chartPullback_apply_of_mem α f hxs,
      Chart.chartPullback_apply_of_mem α h hxs, (extChartAt I α).right_inv hzt,
      ContinuousLinearEquiv.apply_symm_apply] using hz
  filter_upwards [(ae_restrict_iff' hW.measurableSet).mp hlocal] with x hx
  by_cases hxW : x ∈ W
  · exact hx hxW
  · by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α f hxs, Chart.chartPullback_apply_of_mem α h hxs]
      rw [image_eq_zero_of_notMem_tsupport (fun hz => hxW ⟨hxs, hfs hz⟩),
        image_eq_zero_of_notMem_tsupport (fun hz => hxW ⟨hxs, hhs hz⟩)]
    · rw [Chart.chartPullback_apply_of_notMem α f hxs,
        Chart.chartPullback_apply_of_notMem α h hxs]

omit [I.Boundaryless] in
private lemma exists_local_scalar_pullback
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ J : Lp ℝ 2 (volume.restrict O) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ f, (J f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * f y) := by
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ
  obtain ⟨D, hD, hb⟩ := exists_raw_chart_pullback_bound g α hO hOc hOs
  have hχf (f : Lp ℝ 2 (volume.restrict O)) :
      MemLp (fun y => χ y * f y) 2 (volume.restrict O) := by
    exact (Lp.memLp f).of_le_mul (c := C)
      (hχ.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hC y) (norm_nonneg (f y)))
  have hm (f : Lp ℝ 2 (volume.restrict O)) :
      MemLp (Chart.chartPullback I α (fun y => χ y * f y)) 2
        (riemannianVolumeMeasure I M g) := by
    exact (hb _ (hχ.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)).trans_lt
        (ENNReal.mul_lt_top (by simp) (hχf f))
  let F : Lp ℝ 2 (volume.restrict O) → Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    fun f => (hm f).toLp _
  have hF (f) : (F f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α (fun y => χ y * f y) := (hm f).coeFn_toLp
  have hc (f h : Eucl → ℝ) (he : f =ᵐ[volume.restrict O] h) :
      Chart.chartPullback I α (fun y => χ y * f y) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * h y) :=
    raw_chart_pullback_congr g α hO hOc hOs
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
      ((tsupport_mul_subset_left (f := χ) (g := h)).trans hχs)
      (he.mono fun y hy => congrArg (fun z : ℝ => χ y * z) hy)
  let J : Lp ℝ 2 (volume.restrict O) →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [hF (f+h), hF f, hF h, Lp.coeFn_add (F f) (F h),
          hc _ _ (Lp.coeFn_add f h)] with x hsum hf hh hcoe hraw
        rw [hsum, hcoe, Pi.add_apply, hf, hh, hraw]
        rw [show (fun y => χ y * ((f : Eucl → ℝ) + h) y) =
          (fun y => χ y * f y + χ y * h y) by funext y; simp; ring,
          Chart.chartPullback_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f),
          hc _ _ (Lp.coeFn_smul c f)] with x hcf hf hcoe hraw
        change (F (c • f) : M → ℝ) x = (c • F f : Lp ℝ 2 _) x
        rw [hcf, hcoe, Pi.smul_apply, hf, hraw]
        change Chart.chartPullback I α (fun y => χ y * (c * f y)) x =
          c * Chart.chartPullback I α (fun y => χ y * f y) x
        rw [show (fun y => χ y * (c * f y)) =
          (fun y => c * (χ y * f y)) by funext y; ring, Chart.chartPullback_const_smul] }
  have hn (f : Lp ℝ 2 (volume.restrict O)) : ‖J f‖ ≤ D * max C 0 * ‖f‖ := by
    have hbound := hb _ (hχ.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
    have hmul : eLpNorm (fun y => χ y * f y) 2 (volume.restrict O) ≤
        ENNReal.ofReal (max C 0) * eLpNorm f 2 (volume.restrict O) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hχf f).aestronglyMeasurable
      filter_upwards [] with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (norm_nonneg _)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (Lp.memLp f).ne))
      (hbound.trans (mul_le_mul' le_rfl hmul))
    change ‖(hm f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hD),
      ENNReal.toReal_ofReal (le_max_right C 0), Lp.norm_def, mul_assoc, Pi.mul_def] using hr
  exact ⟨J.mkContinuous (D * max C 0) hn, hF⟩

private def lpNormCurve {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : Lp ℝ 2 ν :=
  (Lp.memLp f).norm.toLp (fun t => ‖f t‖)

private lemma lpNormCurve_coeFn {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : lpNormCurve f =ᵐ[ν] fun t => ‖f t‖ :=
  (Lp.memLp f).norm.coeFn_toLp

private lemma lpNormCurve_norm {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : ‖lpNormCurve f‖ = ‖f‖ := by
  rw [lpNormCurve, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def]

omit [FiniteDimensional ℝ E] in
private lemma coordinate_first_order_norm {O : Set Eucl} (hO : IsOpen O)
    (f : Lp ℝ 2 (volume.restrict O)) (W : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 (volume.restrict O))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (W i) f O) :
    MemWkp 1 2 f O ∧ (iteratedWeakSobolevNorm 1 2 f O).toReal = ‖f‖ + ∑ i, ‖W i‖ := by
  have hf : MemWkp 1 2 f O := MemWkp.one_iff_memW1p.mpr
    ⟨Lp.memLp f, fun i => ⟨W i, Lp.memLp _, hw i⟩⟩
  refine ⟨hf, ?_⟩
  have hpart (i) : chosenWeakPartialOrZero 2 i f O =ᵐ[volume.restrict O] W i :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hO
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hf.memW1p i) (hw i)
      ((chosenWeakPartialOrZero_memLp_of_mem hf.memW1p i).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0 2 O f]
  simp only [wkpNorm_zero, eLpNorm_congr_ae (hpart _)]
  rw [ENNReal.toReal_add (Lp.memLp f).ne
    (ENNReal.sum_ne_top.mpr fun i _ => (Lp.memLp (W i)).ne),
    ENNReal.toReal_sum (fun i _ => (Lp.memLp (W i)).ne)]
  rfl

private lemma exists_native_cutoff_spatial_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : Lp ℝ 2 (volume.restrict O) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ f, (J f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * f y)) ∧
      ∀ (f : Lp ℝ 2 (volume.restrict O)) (W : Fin (Module.finrank ℝ E) →
          Lp ℝ 2 (volume.restrict O)),
        (∀ i, DeGiorgi.HasWeakPartialDeriv i (W i) f O) →
        ∃ a : TensorH1Compl g 0 0, scalarH1ToL2 g a = J f ∧
          ‖a‖ ≤ C * (‖f‖ + ∑ i, ‖W i‖) := by
  classical
  obtain ⟨C₀, hC₀, hlift⟩ := exists_chartPullback_native g α hO hOc hOs
  obtain ⟨K, hK, hk⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχ hχc 1
  have hk' : ∀ j ≤ 1, ∀ y ∈ O, ‖iteratedFDeriv ℝ j χ y‖ ≤ K :=
    fun j hj y _ => hk y j hj
  obtain ⟨Cχ, hCχ, hmult⟩ := wkpNorm_smul_smooth_bounded_le_one
    1 le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hO hχ hK hk'
  obtain ⟨J, hJ⟩ := exists_local_scalar_pullback g α hO hOc hOs hχ.continuous hχc hχs
  let C := C₀ * Cχ
  have hC : 0 ≤ C := mul_nonneg hC₀ hCχ.le
  refine ⟨C, hC, J, hJ, ?_⟩
  intro f W hweak
  obtain ⟨hP, hPn⟩ := coordinate_first_order_norm hO f W hweak
  have hprod : MemWkp 1 2 (fun y => χ y * f y) O :=
    MemWkp.smul_smooth_bounded 1 (by norm_num) hO hχ hk' hP
  obtain ⟨a, ha, hn⟩ := hlift _ hprod
    ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
  have hmul := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpNorm_lt_top_of_memWkp hP).ne)
    (hmult hP)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCχ.le, hPn] at hmul
  refine ⟨a, Lp.ext (ha.trans (hJ f).symm), ?_⟩
  exact hn.trans ((mul_le_mul_of_nonneg_left hmul hC₀).trans_eq (mul_assoc _ _ _).symm)


private lemma exists_native_cutoff_time_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (P : Lp (Lp ℝ 2 (volume.restrict O)) 2 ν)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (P t) O) →
      ∃ w : Lp (TensorH1Compl g 0 0) 2 ν,
        (∀ᵐ t ∂ν, (scalarH1ToL2 g (w t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (fun y => χ y * P t y)) ∧
        ‖w‖ ≤ C * (‖P‖ + ∑ i, ‖D i‖) := by
  classical
  obtain ⟨C, hC, J, hJ, hlift⟩ := exists_native_cutoff_spatial_lift g α hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ P D hD
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let Dc := fun i => Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  let z : Lp ℝ 2 ν := lpNormCurve P + ∑ i, lpNormCurve (Dc i)
  have hz : z =ᵐ[ν] fun t => ‖P t‖ + ∑ i, ‖Dc i t‖ := by
    filter_upwards [Lp.coeFn_add (lpNormCurve P) (∑ i, lpNormCurve (Dc i)),
      lpNormCurve_coeFn P, Lp.coeFn_fun_finsetSum Finset.univ (fun i => lpNormCurve (Dc i)),
      ae_all_iff.mpr (fun i => lpNormCurve_coeFn (Dc i))] with t ht hp hs hd
    simp only [z, ht, Pi.add_apply, hp, hs, hd]
  have hzn : ‖z‖ ≤ ‖P‖ + ∑ i, ‖D i‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_of_eq (lpNormCurve_norm P)
    · refine (norm_sum_le _ _).trans_eq ?_
      simp only [lpNormCurve_norm, Dc, LinearIsometryEquiv.norm_map]
  let f := J.compLpL 2 ν P
  have hfl : ∀ᵐ t ∂ν, f t = J (P t) := ContinuousLinearMap.coeFn_compLpL J P
  have hr : ∀ᵐ t ∂ν, ∃ a : TensorH1Compl g 0 0,
      scalarH1ToL2 g a = f t ∧ ‖a‖ ≤ (C • z : Lp ℝ 2 ν) t := by
    filter_upwards [hfl, hz, Lp.coeFn_smul C z, ae_all_iff.mpr hD,
      ae_all_iff.mpr (fun i => Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) (D i))]
      with t hft hzt hct hdt hdc
    have hweak (i) : DeGiorgi.HasWeakPartialDeriv i (Dc i t) (P t) O :=
      (hdt i).congr_ae EventuallyEq.rfl (hdc i).symm
    obtain ⟨a, ha, hn⟩ := hlift (P t) (fun i => Dc i t) hweak
    refine ⟨a, ha.trans hft.symm, ?_⟩
    rw [hct, Pi.smul_apply, smul_eq_mul, hzt]
    exact hn
  obtain ⟨w, hw, hwn⟩ := exists_measurable_native_lift
    (scalarH1ToL2 g) (scalarH1ToL2_injective g) f (C • z) hr
  refine ⟨w, ?_, ?_⟩
  · have hwe := ContinuousLinearMap.coeFn_compLpL (scalarH1ToL2 g) w
    rw [hw] at hwe
    filter_upwards [hwe, hfl] with t ht hft
    rw [← ht, hft]
    exact hJ (P t)
  · exact hwn.trans ((le_of_eq (norm_smul C z)).trans (by
      rw [Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left hzn hC))

private lemma ae_forall_zero_of_continuous
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] (μ : Measure X) (s : Set Y)
    (f : X → Y → ℝ) (hf : ∀ x, Continuous (f x))
    (hzero : ∀ y ∈ s, ∀ᵐ x ∂μ, f x y = 0) :
    ∀ᵐ x ∂μ, ∀ y ∈ s, f x y = 0 := by
  obtain ⟨q, hq, hqs, hsq⟩ := TopologicalSpace.exists_countable_dense_subset s
  have h : ∀ᵐ x ∂μ, ∀ y ∈ q, f x y = 0 :=
    (ae_ball_iff hq).2 (fun y hy => hzero y (hqs hy))
  filter_upwards [h] with x hx
  have hclosed : closure q ⊆ {y | f x y = 0} :=
    closure_minimal hx (isClosed_eq (hf x) continuous_const)
  exact fun y hy => hclosed (hsq hy)

private lemma product_weak_derivative_congr {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {u u' v v' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {d : JetDirection n} (h : HasProductWeakDerivative μ Ω v u d)
    (hu : u =ᵐ[μ] u') (hv : v =ᵐ[μ] v') :
    HasProductWeakDerivative μ Ω v' u' d := by
  intro φ hφ hφc hφs
  obtain ⟨hi, hj, he⟩ := h φ hφ hφc hφs
  have hleft : (fun p => u p * fderiv ℝ φ p (jetDirection d)) =ᵐ[μ]
      (fun p => u' p * fderiv ℝ φ p (jetDirection d)) :=
    hu.mono fun _ hp => by dsimp only; rw [hp]
  have hright : (fun p => v p * φ p) =ᵐ[μ] (fun p => v' p * φ p) :=
    hv.mono fun _ hp => by dsimp only; rw [hp]
  exact ⟨hi.congr hleft, hj.congr hright, by
    rw [← integral_congr_ae hleft, ← integral_congr_ae hright]; exact he⟩

omit [FiniteDimensional ℝ E] in
private lemma product_pairing_memLp
    {O : Set Eucl} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : MemLp ψ 2 (volume.restrict O)) :
    MemLp (fun t => ∫ y in O, W (t, y) * ψ y) 2 ν ∧
      ∀ τ : Lp ℝ 2 ν,
        (∫ t, τ t * (∫ y in O, W (t, y) * ψ y) ∂ν) =
          ∫ p, τ p.1 * W p * ψ p.2 ∂ν.prod (volume.restrict O) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let P := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  let Ψ := hψ.toLp ψ
  let p := (innerSL ℝ Ψ).compLpL 2 ν P
  have hP : ∀ᵐ t ∂ν, (P t : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t, y) :=
    Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) W
  have hp : p =ᵐ[ν] fun t => ∫ y in O, W (t, y) * ψ y := by
    filter_upwards [(innerSL ℝ Ψ).coeFn_compLpL P, hP] with t ht hpt
    rw [ht]
    change inner ℝ Ψ (P t) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp, hpt] with y hy hpy
    simp only [Ψ, hy, hpy, Real.inner_apply]
    exact mul_comm _ _
  refine ⟨(memLp_congr_ae hp).mp (Lp.memLp p), ?_⟩
  intro τ
  have hh := integral_mul_integral_lp_eq_integral_prod P W (hP.mono fun _ h => h.symm) τ hψ
  calc
    _ = ∫ t, τ t * (∫ y in O, P t y * ψ y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hP] with t ht
      congr 1
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      rw [hy]
    _ = _ := hh

omit [FiniteDimensional ℝ E] in
private lemma product_pairing_raw_time_test
    {O : Set Eucl} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : MemLp ψ 2 (volume.restrict O))
    {τ : Y → ℝ} (hτ : MemLp τ 2 ν) :
    Integrable (fun p => τ p.1 * W p * ψ p.2) (ν.prod (volume.restrict O)) ∧
      (∫ t, τ t * (∫ y in O, W (t, y) * ψ y) ∂ν) =
        ∫ p, τ p.1 * W p * ψ p.2 ∂ν.prod (volume.restrict O) := by
  have hi := (Lp.memLp W).integrable_mul_tensor (hτ.toLp τ) (hψ.toLp ψ)
  have hprodτ := (Measure.quasiMeasurePreserving_fst
    (μ := ν) (ν := volume.restrict O)).ae hτ.coeFn_toLp
  have hprodψ := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict O)).ae hψ.coeFn_toLp
  refine ⟨hi.congr ?_, ?_⟩
  · filter_upwards [hprodτ, hprodψ] with p ht hψp
    rw [ht, hψp]
  · have hh := (product_pairing_memLp W hψ).2 (hτ.toLp τ)
    calc
      _ = ∫ t, hτ.toLp τ t * (∫ y in O, W (t, y) * ψ y) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hτ.coeFn_toLp] with t ht
        rw [ht]
      _ = _ := hh.trans (integral_congr_ae (hprodτ.mono fun p hp => by dsimp only; rw [hp]))


private lemma tsupport_tensor_mul_subset {Z : Type*} [TopologicalSpace Z]
    {η : ℝ → ℝ} {ψ : Z → ℝ} :
    tsupport (fun p : ℝ × Z => η p.1 * ψ p.2) ⊆ tsupport η ×ˢ tsupport ψ := by
  apply closure_minimal
  · intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨subset_tsupport η hp.1, subset_tsupport ψ hp.2⟩
  · exact (isClosed_tsupport η).prod (isClosed_tsupport ψ)

private lemma fderiv_tensor_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {η : ℝ → ℝ} {ψ : Z → ℝ} (hη : Differentiable ℝ η) (hψ : Differentiable ℝ ψ)
    (p : ℝ × Z) (a : ℝ) (z : Z) :
    fderiv ℝ (fun p : ℝ × Z => η p.1 * ψ p.2) p (a, z) =
      ψ p.2 * (deriv η p.1 * a) + η p.1 * fderiv ℝ ψ p.2 z := by
  have hηp : DifferentiableAt ℝ (fun p : ℝ × Z => η p.1) p :=
    hη.differentiableAt.comp p differentiableAt_fst
  have hψp : DifferentiableAt ℝ (fun p : ℝ × Z => ψ p.2) p :=
    hψ.differentiableAt.comp p differentiableAt_snd
  rw [fderiv_fun_mul hηp hψp]
  change η p.1 * (fderiv ℝ (ψ ∘ Prod.snd) p) (a, z) +
    ψ p.2 * (fderiv ℝ (η ∘ Prod.fst) p) (a, z) = _
  rw [fderiv_comp p hψ.differentiableAt differentiableAt_snd,
    fderiv_comp p hη.differentiableAt differentiableAt_fst, fderiv_snd, fderiv_fst]
  change η p.1 * fderiv ℝ ψ p.2 z + ψ p.2 * fderiv ℝ η p.1 a = _
  rw [fderiv_eq_deriv_mul]
  ring

omit [FiniteDimensional ℝ E] in
private lemma product_spatial_test_ae
    {lo hi : ℝ} {O : Set Eucl}
    (W D : Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (i : Fin (Module.finrank ℝ E))
    (hweak : HasProductWeakDerivative
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O))
      (Ioo lo hi ×ˢ O) D W (some i))
    {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ O) :
    ∀ᵐ t ∂volume.restrict (Icc lo hi),
      (∫ y in O, W (t,y) * fderiv ℝ ψ y (EuclideanSpace.single i 1)) =
        -∫ y in O, D (t,y) * ψ y := by
  let ν := volume.restrict (Icc lo hi)
  let dψ := fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)
  have hψm : MemLp ψ 2 (volume.restrict O) :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψm : MemLp dψ 2 (volume.restrict O) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  have hW := (product_pairing_memLp W hdψm).1
  have hD := (product_pairing_memLp D hψm).1
  have hν : ∀ᵐ t ∂ν, t ∈ Ioo lo hi := by
    rw [show ν = volume.restrict (Ioo lo hi) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
    exact ae_restrict_mem measurableSet_Ioo
  apply ae_eq_of_integral_contDiff_mul_eq_on isOpen_Ioo hν
    (hW.locallyIntegrable (by norm_num)) (hD.neg.locallyIntegrable (by norm_num))
  intro η hη hηc hηs
  have hηm : MemLp η 2 ν := hη.continuous.memLp_of_hasCompactSupport hηc
  have htensor : HasCompactSupport (fun p : ℝ × Eucl => η p.1 * ψ p.2) :=
    (hηc.isCompact.prod hψc.isCompact).of_isClosed_subset (isClosed_tsupport _)
      tsupport_tensor_mul_subset
  have hh := (hweak (fun p => η p.1 * ψ p.2)
    ((hη.comp contDiff_fst).mul (hψ.comp contDiff_snd)) htensor
    (tsupport_tensor_mul_subset.trans (prod_mono hηs hψs))).2.2
  have hpoint := fderiv_tensor_mul (hη.differentiable (by simp)) (hψ.differentiable (by simp))
  have hleft : (∫ p, W p * fderiv ℝ (fun q : ℝ × Eucl => η q.1 * ψ q.2) p
      (jetDirection (some i)) ∂ν.prod (volume.restrict O)) =
        ∫ t, η t * (∫ y in O, W (t,y) * dψ y) ∂ν := by
    rw [(product_pairing_raw_time_test W hdψm hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp only [jetDirection]; rw [hpoint]; simp only [mul_zero, zero_add]; ring
  have hright : (∫ p, D p * (η p.1 * ψ p.2) ∂ν.prod (volume.restrict O)) =
      ∫ t, η t * (∫ y in O, D (t,y) * ψ y) ∂ν := by
    rw [(product_pairing_raw_time_test D hψm hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by dsimp only; ring
  rw [hleft, hright] at hh
  calc
    _ = ∫ t, η t * (∫ y in O, W (t,y) * dψ y) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    _ = -∫ t, η t * (∫ y in O, D (t,y) * ψ y) ∂ν := hh
    _ = _ := by rw [← integral_neg]; congr 1; funext t; simp only [Pi.neg_apply]; ring

private lemma l2_inner_eq_integral_mul
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) {f' g' : X → ℝ}
    (hf : (f : X → ℝ) =ᵐ[μ] f') (hg : (g : X → ℝ) =ᵐ[μ] g') :
    inner ℝ f g = ∫ x, f' x * g' x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  simp only [Real.inner_apply, hx, hy]

omit [FiniteDimensional ℝ E] in
private lemma product_spatial_derivative_ae
    {lo hi : ℝ} {O : Set Eucl}
    (W D : Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (i : Fin (Module.finrank ℝ E))
    (hweak : HasProductWeakDerivative
      ((volume.restrict (Icc lo hi)).prod (volume.restrict O))
      (Ioo lo hi ×ˢ O) D W (some i)) :
    ∀ᵐ t ∂volume.restrict (Icc lo hi),
      DeGiorgi.HasWeakPartialDeriv i (fun y => D (t,y)) (fun y => W (t,y)) O := by
  let ν := volume.restrict (Icc lo hi)
  let H₂ := Lp ℝ 2 (volume.restrict O)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology H₂ := Lp.SecondCountableTopology
  let P := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  let Q := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) D
  let s : Set (H₂ × H₂) := {z | ∃ ψ : Eucl → ℝ,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
    ((z.1 : Eucl → ℝ) =ᵐ[volume.restrict O] ψ) ∧
    ((z.2 : Eucl → ℝ) =ᵐ[volume.restrict O]
      fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1))}
  have hP : ∀ᵐ t ∂ν, (P t : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t,y) :=
    Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) W
  have hQ : ∀ᵐ t ∂ν, (Q t : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => D (t,y) :=
    Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) D
  have hzero : ∀ z ∈ s, ∀ᵐ t ∂ν,
      inner ℝ (P t) z.2 + inner ℝ (Q t) z.1 = 0 := by
    rintro z ⟨ψ, hψ, hψc, hψs, hz₁, hz₂⟩
    filter_upwards [product_spatial_test_ae W D i hweak hψ hψc hψs, hP, hQ]
      with t ht hpt hqt
    rw [l2_inner_eq_integral_mul (P t) z.2 hpt hz₂,
      l2_inner_eq_integral_mul (Q t) z.1 hqt hz₁, ht, neg_add_cancel]
  have hall := ae_forall_zero_of_continuous ν s
    (fun t z => inner ℝ (P t) z.2 + inner ℝ (Q t) z.1)
    (fun _ => (continuous_const.inner continuous_snd).add
      (continuous_const.inner continuous_fst)) hzero
  filter_upwards [hall, hP, hQ] with t ht hpt hqt
  intro ψ hψ hψc hψs
  have hψm : MemLp ψ 2 (volume.restrict O) :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψm : MemLp (fun y => fderiv ℝ ψ y (EuclideanSpace.single i 1)) 2
      (volume.restrict O) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  let z : H₂ × H₂ := (hψm.toLp ψ, hdψm.toLp _)
  have hzs : z ∈ s := ⟨ψ, hψ, hψc, hψs, hψm.coeFn_toLp, hdψm.coeFn_toLp⟩
  have hh := ht z hzs
  rw [l2_inner_eq_integral_mul (P t) z.2 hpt hdψm.coeFn_toLp,
    l2_inner_eq_integral_mul (Q t) z.1 hqt hψm.coeFn_toLp] at hh
  exact eq_neg_of_add_eq_zero_left hh

private lemma product_spatial_jet_cutoff_lift
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lo hi : ℝ), lo < hi →
      let ν := volume.restrict (Icc lo hi)
      let μ := ν.prod (volume.restrict O)
      ∀ (W : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i, HasProductWeakDerivative μ (Ioo lo hi ×ˢ O) (D i) W (some i)) →
        ∃ V : Lp (TensorH1Compl g₀ 0 0) 2 ν,
          (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
            (fun y => D i (t,y)) (fun y => W (t,y)) O) ∧
          (∀ᵐ t ∂ν, (scalarH1ToL2 g₀ (V t) : M → ℝ)
            =ᵐ[riemannianVolumeMeasure I M g₀]
              Chart.chartPullback I α (fun y => χ y * W (t,y))) ∧
          ‖V‖ ≤ C * (‖W‖ + ∑ i, ‖D i‖) := by
  obtain ⟨C, hC, hlift⟩ := exists_native_cutoff_time_lift g₀ α hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro lo hi _hlt ν μ W D hD
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let P := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  have hP : ∀ᵐ t ∂ν, (P t : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t,y) :=
    Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) W
  have hs (i) := product_spatial_derivative_ae W (D i) i (hD i)
  have hc (i) : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i (fun y => D i (t,y)) (P t) O := by
    filter_upwards [hs i, hP] with t ht hpt
    exact ht.congr_ae hpt.symm EventuallyEq.rfl
  obtain ⟨V, hV, hn⟩ := hlift ν P D hc
  refine ⟨V, hs, ?_, ?_⟩
  · filter_upwards [hV, hP] with t ht hpt
    apply ht.trans
    apply raw_chart_pullback_congr g₀ α hO hOc hOs
      ((tsupport_mul_subset_left).trans hχs) ((tsupport_mul_subset_left).trans hχs)
    filter_upwards [hpt] with y hy
    rw [hy]
  · simpa only [P, LinearIsometryEquiv.norm_map] using hn

private lemma product_weak_derivative_unique {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {v w : Lp ℝ 2 μ} {d : JetDirection n}
    (hv : HasProductWeakDerivative μ Ω v u d)
    (hw : HasProductWeakDerivative μ Ω w u d) : v = w := by
  exact lp_eq_of_weak_deriv_integral hΩ hμΩ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (jetDirection d) (fun φ hφ hφc hφs => (hv φ hφ hφc hφs).2.2)
    (fun φ hφ hφc hφs => (hw φ hφ hφc hφs).2.2)

private lemma product_weak_derivative_comm {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {v w h : Lp ℝ 2 μ} {d e : JetDirection n}
    (hd : HasProductWeakDerivative μ Ω v u d)
    (he : HasProductWeakDerivative μ Ω w u e)
    (hde : HasProductWeakDerivative μ Ω h v e) :
    HasProductWeakDerivative μ Ω h w d := by
  intro φ hφ hφc hφs
  have hwi := ((Lp.memLp w).locallyIntegrable
    (by norm_num)).integrable_smul_right_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ (jetDirection d))
  have hc := integral_weak_deriv_fderiv_comm (jetDirection d) (jetDirection e)
    (fun ψ hψ hψc hψs => (hd ψ hψ hψc hψs).2.2)
    (fun ψ hψ hψc hψs => (he ψ hψ hψc hψs).2.2) hφ hφc hφs
  obtain ⟨_, hhi, hh⟩ := hde φ hφ hφc hφs
  refine ⟨?_, hhi, hc.symm.trans hh⟩
  simpa only [smul_eq_mul, mul_comm] using hwi

private lemma product_weak_derivative_of_slice {n : ℕ}
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    {O : Set (EuclideanSpace ℝ (Fin n))} {S : Set ℝ}
    {U D : Lp ℝ 2 (ν.prod (volume.restrict O))} (i : Fin n)
    (hw : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D (t, y)) (fun y => U (t, y)) O) :
    HasProductWeakDerivative (ν.prod (volume.restrict O)) (S ×ˢ O) D U (some i) := by
  intro φ hφ hφc hφs
  have hU := (Lp.memLp U).locallyIntegrable (by norm_num)
  have hD := (Lp.memLp D).locallyIntegrable (by norm_num)
  refine ⟨?_, ?_, integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv hU hD i hw
    φ hφ hφc (hφs.trans (prod_mono (subset_univ _) Subset.rfl))⟩
  · simpa only [smul_eq_mul, mul_comm] using
      hU.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (jetDirection (some i)))
  · simpa only [smul_eq_mul, mul_comm] using
      hD.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc

private lemma coefficient_jet_smooth {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (w : List (JetDirection n)) : ContDiffOn ℝ ∞ (coefficientJet f w) Ω := by
  induction w with
  | nil => exact hf
  | cons d w ih =>
      exact (ih.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private lemma coefficient_test_integrable
    {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω) {U c φ : Z → ℝ}
    (hU : LocallyIntegrable U μ) (hc : ContinuousOn c Ω)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => c x * U x * φ x) μ := by
  have hcφ : Continuous (fun x => c x * φ x) :=
    (hc.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  convert hU.integrable_smul_right_of_hasCompactSupport hcφ hφc.mul_left using 1
  ext x
  simp only [smul_eq_mul]
  ring

private lemma product_weak_derivative_mul {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u v c : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {d : JetDirection n}
    (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ)
    (hc : ContDiffOn ℝ ∞ c Ω) (hd : HasProductWeakDerivative μ Ω v u d) :
    HasProductWeakDerivative μ Ω
      (fun p => c p * v p + fderiv ℝ c p (jetDirection d) * u p)
      (fun p => c p * u p) d := by
  intro φ hφ hφc hφs
  have hdc : ContDiffOn ℝ ∞ (fun p => fderiv ℝ c p (jetDirection d)) Ω :=
    (hc.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  refine ⟨coefficient_test_integrable hΩ hu hc.continuousOn
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply ℝ (jetDirection d)) ((tsupport_fderiv_apply_subset ℝ _).trans hφs), ?_, ?_⟩
  · convert
      (coefficient_test_integrable hΩ hv hc.continuousOn hφ.continuous hφc hφs).add
        (coefficient_test_integrable hΩ hu hdc.continuousOn hφ.continuous hφc hφs) using 1
    ext p
    simp only [add_mul, Pi.add_apply]
  · exact integral_weak_product_deriv hΩ (jetDirection d) hu hv hc
      (fun ψ hψ hψc hψs => (hd ψ hψ hψc hψs).2.2) hφ hφc hφs

private lemma product_weak_jet_perm {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {m : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2 μ}
    (hJ : HasProductWeakJet m μ Ω u J)
    {w z : List (JetDirection n)} (hperm : w.Perm z) (hlen : w.length ≤ m) :
    J w = J z := by
  induction hperm with
  | nil => rfl
  | cons d hp ih =>
      have he := ih (by simpa only [List.length_cons] using Nat.le_of_succ_le hlen)
      have hl : _ < m := lt_of_lt_of_le (Nat.lt_succ_self _) hlen
      have hr := hp.length_eq ▸ hl
      apply product_weak_derivative_unique hΩ hμΩ (hJ.2 _ hl d)
      exact product_weak_derivative_congr (hJ.2 _ hr d)
        (Lp.ext_iff.mp he.symm) EventuallyEq.rfl
  | swap a b w =>
      simp only [List.length_cons] at hlen
      have hl : w.length < m := by omega
      have hla : (a :: w).length < m := by simp only [List.length_cons] at *; omega
      have hlb : (b :: w).length < m := by simp only [List.length_cons] at *; omega
      exact product_weak_derivative_unique hΩ hμΩ
        (product_weak_derivative_comm (hJ.2 w hl a) (hJ.2 w hl b) (hJ.2 _ hla b))
        (hJ.2 _ hlb a)
  | trans hp hq ihp ihq =>
      exact (ihp hlen).trans (ihq (hp.length_eq ▸ hlen))

private lemma product_weak_derivative_restrict {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω Ω' K : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω' ⊆ Ω) (hK : Ω' ⊆ K)
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {d : JetDirection n}
    (h : HasProductWeakDerivative μ Ω v u d) :
    HasProductWeakDerivative (μ.restrict K) Ω' v u d := by
  intro φ hφ hφc hφs
  obtain ⟨hi, hj, he⟩ := h φ hφ hφc (hφs.trans hΩ)
  refine ⟨hi.mono_measure Measure.restrict_le_self, hj.mono_measure Measure.restrict_le_self, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)]
  · exact he
  · rw [image_eq_zero_of_notMem_tsupport (fun hm => hp (hK (hφs hm))), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport
      (fun hm => hp (hK (hφs (tsupport_fderiv_apply_subset ℝ _ hm)))), mul_zero]

private def smallerLp {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  ((Lp.memLp f).mono_measure h).toLp f

private lemma smallerLp_coeFn {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : smallerLp h f =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private lemma smallerLp_norm {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : ‖smallerLp h f‖ ≤ ‖f‖ := by
  rw [smallerLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ h)

private lemma productJetNormSq_nonneg {n : ℕ} (m : ℕ)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ) : 0 ≤ productJetNormSq m J := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma word_norm_sq_le_productJetNormSq {n : ℕ} {m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (w : List (JetDirection n)) (hw : w.length ≤ m) :
    ‖J w‖ ^ 2 ≤ productJetNormSq m J := by
  have h₁ := Finset.single_le_sum (s := (Finset.univ : Finset (Fin w.length → JetDirection n)))
    (f := fun v => ‖J (List.ofFn v)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h₁
  exact h₁.trans (Finset.single_le_sum (s := Finset.range (m + 1))
    (f := fun k => ∑ v : Fin k → JetDirection n, ‖J (List.ofFn v)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (by omega)))

private lemma productJetNormSq_restrict_le {n : ℕ} (m : ℕ)
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (h : ν ≤ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) :
    productJetNormSq m (fun w => smallerLp h (J w)) ≤ productJetNormSq m J := by
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro w _
  exact pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm h (J (List.ofFn w))) 2

private def firstJet {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U Dt : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ) : List (JetDirection n) → Lp ℝ 2 μ
  | [] => U
  | none :: _ => Dt
  | some i :: _ => DU i

private lemma firstJet_norm_bound {n : ℕ} (m : ℕ)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U Dt : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ) :
    productJetNormSq m (firstJet U Dt DU) ≤
      (∑ k ∈ Finset.range (m + 1), (Fintype.card (Fin k → JetDirection n) : ℝ)) *
        (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2) := by
  have hn (w) : ‖firstJet U Dt DU w‖ ^ 2 ≤
      ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 := by
    have hs : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    cases w with
    | nil => dsimp only [firstJet]; nlinarith [sq_nonneg ‖Dt‖]
    | cons a w =>
      cases a with
      | none => dsimp only [firstJet]; nlinarith [sq_nonneg ‖U‖]
      | some i =>
        have hi := Finset.single_le_sum (f := fun i => ‖DU i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        dsimp only [firstJet]
        nlinarith [sq_nonneg ‖U‖, sq_nonneg ‖Dt‖]
  have h := Finset.sum_le_sum (s := Finset.range (m + 1))
    (fun k _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → JetDirection n)))
      (fun w _ => hn (List.ofFn w)))
  simpa only [productJetNormSq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul] using h

private lemma firstJet_weak {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (U Dt : Lp ℝ 2 μ) (DU : Fin n → Lp ℝ 2 μ)
    (ht : HasProductWeakDerivative μ Ω Dt U none)
    (hx : ∀ i, HasProductWeakDerivative μ Ω (DU i) U (some i)) :
    HasProductWeakJet 1 μ Ω U (firstJet U Dt DU) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro w hw a
  have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
  subst w
  cases a with
  | none => exact ht
  | some i => exact hx i

private lemma zero_jet_assembly {n : ℕ}
    {lo hi c d : ℝ} {O O₀ : Set (EuclideanSpace ℝ (Fin n))}
    (htsub : Icc c d ⊆ Icc lo hi) (hO₀ : IsOpen O₀) (hO₀O : O₀ ⊆ O)
    (B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    {Ng Nh Vnorm Fnorm : ℝ} (hNg0 : 0 ≤ Ng) (hNh0 : 0 ≤ Nh) :
    let μProd := (volume.restrict (Icc lo hi)).prod (volume.restrict O)
    let ν₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let Cjet : ℝ := ∑ k ∈ Finset.range 2, (Fintype.card (Fin k → JetDirection n) : ℝ)
    let N := 1 + (Cjet + 1) * (Ng + Nh)
    ∀ (U Hsrc : Lp ℝ 2 μProd) (DU : Fin n → Lp ℝ 2 μProd)
      (Hess : Fin n → Fin n → Lp ℝ 2 ν₀) (Dt : Lp ℝ 2 ν₀),
      (‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) ≤ Ng * (Vnorm ^ 2 + Fnorm ^ 2)) →
      (‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ Nh * (Vnorm ^ 2 + Fnorm ^ 2)) →
      (∀ᵐ t ∂volume.restrict (Icc lo hi), ∀ i, DeGiorgi.HasWeakPartialDeriv i
        (fun y => DU i (t,y)) (fun y => U (t,y)) O) →
      (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
        (fun y => Hess i j (t,y)) (fun y => DU i (t,y)) O₀) →
      HasProductWeakDerivative ν₀ (Ioo c d ×ˢ O₀) Dt U none →
      (Dt =ᵐ[ν₀] fun p => (∑ i, ∑ j, B i j p * Hess i j p) +
        (∑ i, b i p * DU i p) + Hsrc p) →
      ∀ HJ : List (JetDirection n) → Lp ℝ 2 μProd,
        HasProductWeakJet 0 μProd (Ioo lo hi ×ˢ O) Hsrc HJ →
      ∃ J : List (JetDirection n) → Lp ℝ 2 ν₀,
      ∃ H : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 ν₀,
        ProductJetConclusion 0 N Vnorm Fnorm lo hi c d O O₀ U (fun i => DU i)
          B b HJ J H := by
  intro μProd ν₀ Cjet N U Hsrc DU Hess Dt hnorm hregnorm hpart hHess htime hDt HJ hHJ
  have hCjet : 0 ≤ Cjet := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hN : 1 ≤ N := le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ Cjet + 1) (add_nonneg hNg0 hNh0))
  have ht : volume.restrict (Icc c d) ≤ volume.restrict (Icc lo hi) :=
    Measure.restrict_mono htsub le_rfl
  have hx : volume.restrict O₀ ≤ volume.restrict O :=
    Measure.restrict_mono hO₀O le_rfl
  have hle : ν₀ ≤ μProd := Measure.prod_mono ht hx
  let U₀ := smallerLp hle U
  let DU₀ := fun i => smallerLp hle (DU i)
  have hU₀ : U₀ =ᵐ[ν₀] U := smallerLp_coeFn hle U
  have hDU₀ (i) : DU₀ i =ᵐ[ν₀] DU i := smallerLp_coeFn hle (DU i)
  have hslice (i) : ∀ᵐ t ∂volume.restrict (Icc c d),
      DeGiorgi.HasWeakPartialDeriv i (fun y => DU₀ i (t,y)) (fun y => U₀ (t,y)) O₀ := by
    filter_upwards [ae_mono ht hpart, Measure.ae_ae_of_ae_prod hU₀,
      Measure.ae_ae_of_ae_prod (hDU₀ i)] with t hpt hut hdt
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hO₀
      hO₀O (hpt i)).congr_ae (EventuallyEq.symm hut) (EventuallyEq.symm hdt)
  have hsliceH (i j) : ∀ᵐ t ∂volume.restrict (Icc c d),
      DeGiorgi.HasWeakPartialDeriv j (fun y => Hess i j (t,y))
        (fun y => DU₀ i (t,y)) O₀ := by
    filter_upwards [hHess i j, Measure.ae_ae_of_ae_prod (hDU₀ i)] with t ht hdt
    exact ht.congr_ae (EventuallyEq.symm hdt) EventuallyEq.rfl
  have htime₀ : HasProductWeakDerivative ν₀ (Ioo c d ×ˢ O₀) Dt U₀ none :=
    product_weak_derivative_congr htime hU₀.symm EventuallyEq.rfl
  let J := firstJet U₀ Dt DU₀
  have hJ := firstJet_weak U₀ Dt DU₀ htime₀
    (fun i => product_weak_derivative_of_slice i (hslice i))
  have hν₀ : ∀ᵐ p ∂ν₀, p ∈ Ioo c d ×ˢ O₀ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hO₀.measurableSet)).2
    have htc : ∀ᵐ t ∂volume.restrict (Icc c d), t ∈ Ioo c d := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [htc] with t ht
    filter_upwards [ae_restrict_mem hO₀.measurableSet] with y hy
    exact ⟨ht, hy⟩
  refine ⟨J, fun _ => Hess, ?_⟩
  dsimp only [ProductJetConclusion]
  refine ⟨⟨hU₀, hJ.2⟩, hDU₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w z hw _hz hp
    exact product_weak_jet_perm (isOpen_Ioo.prod hO₀) hν₀ hJ hp hw
  · intro w hw i j
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact product_weak_derivative_of_slice j (hsliceH i j)
  · intro w hw i
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact hslice i
  · intro w hw i j
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact hsliceH i j
  · intro w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have hH₀ := ae_mono hle hHJ.1
    filter_upwards [hDt, hH₀, ae_all_iff.mpr hDU₀] with p hdt hH hD
    change Dt p = _
    simp only [J, firstJet, List.length_nil, jetSubword, List.finRange_zero,
      List.filter_nil, List.map_nil, coefficientJet, hD]
    have hz : (Finset.univ : Finset (Finset (Fin 0))).filter (fun s => s ≠ ∅) = ∅ := by
      ext s
      simp only [Subsingleton.elim s ∅, ne_self_iff_false, Finset.mem_filter,
        and_false, Finset.notMem_empty]
    rw [hz, Finset.sum_empty, add_zero]
    simpa only [hH] using hdt
  · have hUn : ‖U₀‖ ^ 2 ≤ ‖U‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2
    have hDn : (∑ i, ‖DU₀ i‖ ^ 2) ≤ ∑ i, ‖DU i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (smallerLp_norm hle (DU i)) 2
    have hHn : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB : ‖U₀‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU₀ i‖ ^ 2) ≤
        (Ng + Nh) * (Vnorm ^ 2 + Fnorm ^ 2) := by
      nlinarith
    have hJn := (firstJet_norm_bound 1 U₀ Dt DU₀).trans
      (mul_le_mul_of_nonneg_left hB hCjet)
    have htail : (∑ k ∈ Finset.range (0 + 1),
        ∑ w : Fin k → JetDirection (n),
        ∑ i, ∑ j, ‖Hess i j‖ ^ 2) = ∑ i, ∑ j, ‖Hess i j‖ ^ 2 := by simp
    rw [htail]
    have hZ : 0 ≤ Vnorm ^ 2 + Fnorm ^ 2 := add_nonneg (sq_nonneg Vnorm) (sq_nonneg Fnorm)
    have hHJn := productJetNormSq_nonneg 0 HJ
    have hN0 : 0 ≤ N := zero_le_one.trans hN
    have hmul := mul_nonneg hN0 hHJn
    have hmulG := mul_nonneg hNg0 hZ
    dsimp only [N] at *
    nlinarith [sq_nonneg ‖Dt‖]

private def JetOrderZero
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {c d : ℝ} (_hlc : lo < c) (_hcd : c < d) (_hdh : d < hi)
    {O₀ : Set Eucl} (_hO₀ : IsOpen O₀) (_hO₀O : closure O₀ ⊆ O) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let ν₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 g₀)
  let ρ := fun t y => densityOnEuclid (I := I) (g t) α y
  let A := fun t i j y => weightedInvGramOnEuclid (I := I) (g t) α i j y
  let B := fun t i j y => (ρ t y)⁻¹ * A t i j y
  let b := fun t i y => (ρ t y)⁻¹ *
    (∑ j, fderiv ℝ (fun z => A t i j z) y (EuclideanSpace.single j 1))
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Q.compLpL 2 ν V)
      let DU : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd := fun i =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      let Hsrc : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (R.compLpL 2 ν F)
      ∀ HJ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μProd,
        HasProductWeakJet 0 μProd (Ioo lo hi ×ˢ O) Hsrc HJ →
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 ν₀,
      ∃ Hess : List (JetDirection (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ProductJetConclusion 0 N ‖V‖ ‖F‖ lo hi c d O O₀ U (fun i => DU i)
          (fun i j p => B p.1 i j p.2) (fun i p => b p.1 i p.2) HJ J Hess

private lemma jet_order_zero
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {c d : ℝ} (hlc : lo < c) (hcd : c < d) (hdh : d < hi)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    JetOrderZero g₀ hg hlt hKD hb hpde α hO hOc hOs hlc hcd hdh hO₀ hO₀O
 := by
  unfold JetOrderZero
  intro μ₀ L X K ν μO μProd ν₀ pt μ e R Q ρ A B b
  obtain ⟨_, _, _, Ng, hNg, _, _, _, hdata⟩ :=
    scalarWeakBoundaryChartEquation g₀ hg hlt hKD hb hpde α hO hOc hOs
  have hregularity := scalarWeakBoundaryInteriorRegularity
    g₀ hg hlt hKD hb hpde α hO hOc hOs hlc hcd hdh hO₀ hO₀O
  obtain ⟨Nh, hNh, hreg⟩ := hregularity
  let Cjet : ℝ := ∑ k ∈ Finset.range 2,
    (Fintype.card (Fin k → JetDirection (Module.finrank ℝ E)) : ℝ)
  have hCjet : 0 ≤ Cjet := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNg0 : 0 ≤ Ng := zero_le_one.trans hNg
  have hNh0 : 0 ≤ Nh := zero_le_one.trans hNh
  refine ⟨1 + (Cjet + 1) * (Ng + Nh), le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ Cjet + 1) (add_nonneg hNg0 hNh0)), ?_⟩
  intro f₀ F V hw U DU Hsrc HJ hHJ
  obtain ⟨hnorm, _, _, _, _, hpart, _, _⟩ := hdata f₀ F V hw
  obtain ⟨Hess, Dt, hregnorm, hHess, _, hDt, htime⟩ := hreg f₀ F V hw
  have hnorm' : ‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) ≤ Ng * (‖V‖ ^ 2 + ‖F‖ ^ 2) := by
    exact (le_add_of_nonneg_right (sq_nonneg ‖Hsrc‖)).trans hnorm
  refine zero_jet_assembly (Icc_subset_Icc hlc.le hdh.le) hO₀ (subset_closure.trans hO₀O)
    (fun i j p => B p.1 i j p.2) (fun i p => b p.1 i p.2) hNg0 hNh0
    U Hsrc DU Hess Dt hnorm' hregnorm hpart hHess htime ?_ HJ hHJ
  filter_upwards [hDt] with p hp
  rw [hp]
  simp only [B, b, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rfl

/- Frozen #736 private localization mechanism; exact spans in LOCALIZATION-REUSE.json. -/
private lemma memLp_top_ae_norm_bound {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using
    ENNReal.toReal_mono hf.ne hx

private lemma chart_gradient_pairing (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0) :
    let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let β := scalarChartPartial g α hO hOc hOs
    let f := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y * β i a y * β j b y
    Integrable f (volume.restrict O) ∧
      (∫ x in W, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) = ∫ y in O, f y := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    DifferentialGeometry.Tensor.Coordinates.exists_chartMetricVector_riemannianVolume_bounds
      g α hO hOc hOs
  have ht := hall (fun i => scalarChartPartial g α hO hOc hOs i a)
    (fun i => scalarChartPartial g α hO hOc hOs i b)
  have heq : (fun y =>
      ((fun i => scalarChartPartial g α hO hOc hOs i a y) ⬝ᵥ
        (chartInvGramMatrix g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ
          (fun j => scalarChartPartial g α hO hOc hOs j b y))) *
        chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
        scalarChartPartial g α hO hOc hOs i a y * scalarChartPartial g α hO hOc hOs j b y) := by
    funext y
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      weightedInvGramOnEuclid, densityOnEuclid, invGramOnEuclid]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨by simpa only [heq] using ht.2.2.2.2.1, ?_⟩
  rw [← heq, ← ht.2.2.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [scalarGlobalGradient_local g a α hO hOc hOs,
    scalarGlobalGradient_local g b α hO hOc hOs] with x ha hb
  change scalarGlobalGradient g a x = _ at ha
  change scalarGlobalGradient g b x = _ at hb
  rw [ha, hb]
  rfl

private lemma native_energy_supported_chart (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0)
    (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g a x = 0) :
    scalarMinimalEnergy g a b = ∫ y in O, ∑ i, ∑ j,
      weightedInvGramOnEuclid g α i j y * scalarChartPartial g α hO hOc hOs i a y *
        scalarChartPartial g α hO hOc hOs j b y := by
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hzero : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      =ᵐ[riemannianVolumeMeasure I M g]
        W.indicator (fun x => g.inner x (scalarGlobalGradient g a x)
          (scalarGlobalGradient g b x)) := by
    filter_upwards [hz, scalarGlobalGradient_eq_zero_on_zero g a] with x hx hgrad
    by_cases hw : x ∈ W
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      have hga := hgrad (hx hw)
      change scalarGlobalGradient g a x = 0 at hga
      rw [hga, map_zero, zero_apply]
  have hwmeas : MeasurableSet W :=
    (exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs).2.1
  have hpair := scalarGlobalGradient_pairing g a b
  calc
    scalarMinimalEnergy g a b = ∫ x, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x) ∂riemannianVolumeMeasure I M g := by
      change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
      linarith only [hpair.2]
    _ = ∫ x in W, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x) ∂riemannianVolumeMeasure I M g := by
      rw [integral_congr_ae hzero, integral_indicator hwmeas]
    _ = _ := (chart_gradient_pairing g α hO hOc hOs a b).2

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_pullback_zero_off_domain (α : M) {O : Set Eucl} {f : Eucl → ℝ}
    (hf : tsupport f ⊆ O) (x : M)
    (hx : x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)) :
    Chart.chartPullback I α f x = 0 := by
  by_cases hs : x ∈ (chartAt H α).source
  · rw [Chart.chartPullback_apply_of_mem α f hs]
    exact image_eq_zero_of_notMem_tsupport (fun hh => hx ⟨hs, hf hh⟩)
  · exact Chart.chartPullback_apply_of_notMem α f hs

private lemma restriction_of_native_chart_lift (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ}
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f) :
    (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ)
      =ᵐ[volume.restrict O] f := by
  filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a),
    ae_chartInverse_of_ae g α hO.measurableSet hOc hOs ha,
    ae_restrict_mem hO.measurableSet] with y hyr hya hy
  have hyt := hOs (subset_closure hy)
  rw [Chart.chartTargetEuclid_eq_preimage_symm] at hyt
  have hxs := (extChartAt I α).map_target hyt
  rw [extChartAt_source] at hxs
  rw [hyr, hya, Chart.chartPullback_apply_of_mem α f hxs,
    (extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]

private lemma native_energy_of_coordinate_lift (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hf : tsupport f ⊆ O)
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f)
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume.restrict O))
    (hD : ∀ i, DeGiorgi.HasWeakPartialDeriv i (D i) f O)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y * D i y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧ scalarMinimalEnergy g a b = ∫ y in O, flux y := by
  intro b flux
  have hR := restriction_of_native_chart_lift g α hO hOc hOs a ha
  have hpartial (i) : scalarChartPartial g α hO hOc hOs i a = D i :=
    (scalarChartPartial_eq_of_hasWeakPartialDeriv g α hO hOc hOs a i (D i)
      ((hD i).congr_ae hR.symm EventuallyEq.rfl)).symm
  have htest (j) : (scalarChartPartial g α hO hOc hOs j b : Eucl → ℝ)
      =ᵐ[volume.restrict O] fun y => fderiv ℝ (Chart.chartPushedRaw I α ψ) y
        (EuclideanSpace.single j 1) := by
    rw [scalarChartPartial_apply_core]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      scalarChartPartialCore_coeFn g α hO hOc hOs j
        (⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩ : SmoothCcTensorH1 g 0 0)
  have hflux : (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
      scalarChartPartial g α hO hOc hOs i a y *
      scalarChartPartial g α hO hOc hOs j b y) =ᵐ[volume.restrict O] flux := by
    filter_upwards [ae_all_iff.mpr htest] with y hy
    simp only [hpartial, hy, flux]
  refine ⟨(chart_gradient_pairing g α hO hOc hOs a b).1.congr hflux, ?_⟩
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
      scalarH1ToL2 g a x = 0 := by
    filter_upwards [ha] with x hx hn
    exact hx.trans (chart_pullback_zero_off_domain α hf x hn)
  exact (native_energy_supported_chart g α hO hOc hOs a b hz).trans
    (integral_congr_ae hflux)

omit [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma chartPullback_support (α : M) {ψ : Eucl → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) α) :
    HasCompactSupport (Chart.chartPullback I α ψ) ∧
      tsupport (Chart.chartPullback I α ψ) ⊆ (chartAt H α).source := by
  let e := toEuclidean (E := E)
  have ht : e.symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    have hh := hs hz
    rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hh
  have hk := (hc.image e.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hsup := Chart.tsupport_chartPullback_subset (I := I) α hc hs
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsup, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hsup hx
  simpa only [extChartAt_source] using (extChartAt I α).map_target (ht hy)

omit [I.Boundaryless] in
private lemma integral_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu : Measurable u) {ψ : Eucl → ℝ} (hψ : Measurable ψ)
    (hψc : HasCompactSupport ψ) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) (hψs : tsupport ψ ⊆ O) :
    (∫ x, u x * Chart.chartPullback I α ψ x ∂riemannianVolumeMeasure I M g) =
      ∫ y in O, densityOnEuclid g α y *
        u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨hpc, hps⟩ := chartPullback_support α hψc (hψs.trans hOs)
  have hf : HasCompactSupport (fun x => u x * Chart.chartPullback I α ψ x) := hpc.mul_left
  have hfs : tsupport (fun x => u x * Chart.chartPullback I α ψ x) ⊆
      (chartAt H α).source := tsupport_mul_subset_right.trans hps
  have hm : Measurable (fun x => u x * Chart.chartPullback I α ψ x) :=
    hu.mul (Chart.measurable_chartPullback α hψ)
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g α hf hfs hm.aestronglyMeasurable]
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := E)⟩
  have hpoint {y : E} (hy : y ∈ (extChartAt I α).target) :
      Chart.chartPullback I α ψ ((extChartAt I α).symm y) = ψ (e y) := by
    have hh := (extChartAt I α).map_target hy
    rw [extChartAt_source] at hh
    rw [Chart.chartPullback_apply_of_mem α ψ hh, (extChartAt I α).right_inv hy]
  calc
    _ = ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) * u ((extChartAt I α).symm y) *
          ψ (e y) ∂modelHaar := by
      apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
      intro y hy
      dsimp only
      rw [hpoint hy, mul_assoc]
    _ = ∫ y in e '' (extChartAt I α).target,
        densityOnEuclid g α y * u ((extChartAt I α).symm (e.symm y)) * ψ y := by
      rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
      simp only [densityOnEuclid, e, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_extChartAt_target (I := I) α)) hOs (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hy.2 (hψs hh)), mul_zero])


omit [I.Boundaryless] in
private lemma metric_volume_absolutelyContinuous (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (riemannianVolumeMeasure I M h).AbsolutelyContinuous (riemannianVolumeMeasure I M g) := by
  apply Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal
    (Real.sqrt (C ^ Module.finrank ℝ E)))
  exact volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)

private lemma transported_energy_of_coordinate_lift
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hf : tsupport f ⊆ O)
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f)
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume.restrict O))
    (hD : ∀ i, DeGiorgi.HasWeakPartialDeriv i (D i) f O)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y * D i y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧
      scalarMinimalEnergy h (scalarH1MetricEquiv g h hb a) (scalarH1MetricEquiv g h hb b) =
        ∫ y in O, flux y := by
  intro b flux
  have haH : (scalarH1ToL2 h (scalarH1MetricEquiv g h hb a) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M h] Chart.chartPullback I α f :=
    (scalarH1MetricEquiv_ae g h hb a).2.trans
      ((metric_volume_absolutelyContinuous g h hb).ae_eq ha)
  have he := native_energy_of_coordinate_lift h α hO hOc hOs
    (scalarH1MetricEquiv g h hb a) hf haH D hD ψ hψ hψc
  dsimp only at he
  rw [show scalarH1MetricEquiv g h hb b = smoothToTensorH1Compl h 0 0
    ⟨SmoothCcTensor.ofScalar h ψ hψ hψc⟩ from scalarH1MetricEquiv_ofScalar g h hb ψ hψ hψc]
  exact he

omit [I.Boundaryless] in
private lemma integral_of_coordinate_representative
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    {u : M → ℝ} {f : Eucl → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ O)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] Chart.chartPullback I α f)
    (ψ : M → ℝ) (hψ : Measurable ψ) :
    (∫ x, u x * ψ x ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * f y *
        ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  calc
    _ = ∫ x, ψ x * Chart.chartPullback I α f x ∂riemannianVolumeMeasure I M h := by
      apply integral_congr_ae
      filter_upwards [(metric_volume_absolutelyContinuous g h hb).ae_eq hu] with x hx
      rw [hx, mul_comm]
    _ = ∫ y in O, densityOnEuclid h α y *
        ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * f y :=
      integral_chartPullback h α hψ hf hfc hOs hfs
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by ring


private lemma zero_initial_boundary_of_local_weak_deriv
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    {p q : ℝ → ℝ} (hp : Integrable p (volume.restrict (Icc a b)))
    (hq : Integrable q (volume.restrict (Icc a b)))
    (hpzero : p =ᵐ[volume.restrict (Icc a r)] 0)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv φ t * p t) = -∫ t in Ioo a b, φ t * q t) :
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * p t + η t * q t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * p t + η t * q t) = 0 := by
  obtain ⟨c, hc⟩ := TimeSobolev.weakDeriv_primitive hab
    (hp.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    (hq.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) (by
      intro φ hφ hφc hφs
      simpa only [smul_eq_mul] using hweak φ hφ hφc hφs)
  let P : ℝ → ℝ := fun t => c + ∫ s in a..t, q s
  have hpP : p =ᵐ[volume.restrict (Icc a b)] P := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using hc
  have hqi : IntervalIntegrable q volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hq
  have hPac : AbsolutelyContinuousOnInterval P a b :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hqi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hPac.continuousOn
  have hpPr : p =ᵐ[volume.restrict (Icc a r)] P :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) hpP
  have hPzero : P =ᵐ[volume.restrict (Icc a r)] 0 := hpPr.symm.trans hpzero
  have hPa : P a = 0 := (Measure.eqOn_Icc_of_ae_eq volume har.ne hPzero
    (hPc.mono (Icc_subset_Icc le_rfl hrb)) continuousOn_const) ⟨le_rfl, har.le⟩
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv P t = q t := by
    have hh : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae hqi.ae_hasDerivAt_integral, hh] with t ht htm
    have htm' : t ∈ uIcc a b := by
      simpa only [uIcc_of_le hab.le] using ⟨htm.1.le, htm.2.le⟩
    exact ((ht htm' a left_mem_uIcc).const_add c).deriv
  intro η hη hηb
  have hηac : AbsolutelyContinuousOnInterval η a b :=
    hη.contDiffOn.absolutelyContinuousOnInterval
  have hpi : Integrable (fun t => deriv η t * p t) (volume.restrict (Icc a b)) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hp isCompact_Icc
  have hqi' : Integrable (fun t => η t * q t) (volume.restrict (Icc a b)) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hq isCompact_Icc
  refine ⟨hpi.add hqi', ?_⟩
  calc
    _ = ∫ t in Icc a b, deriv η t * P t + η t * deriv P t := by
      apply integral_congr_ae
      filter_upwards [hpP, hd] with t ht hdt
      rw [ht, hdt]
    _ = ∫ t in a..b, deriv η t * P t + η t * deriv P t := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
    _ = η b * P b - η a * P a := hηac.integral_deriv_mul_eq_sub hPac
    _ = 0 := by rw [hηb, hPa]; ring


private lemma integrable_local_coefficient_test
    {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure Z} {Ω : Set Z}
    (hΩ : IsOpen Ω) {U c φ : Z → ℝ}
    (hU : LocallyIntegrable U μ) (hc : ContinuousOn c Ω)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => c x * U x * φ x) μ := by
  have hcφ : Continuous (fun x => c x * φ x) :=
    (hc.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  convert hU.integrable_smul_right_of_hasCompactSupport hcφ hφc.mul_left using 1
  ext x
  simp only [smul_eq_mul]
  ring

private lemma cutoff_weighted_weak_equation
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W S ρ χ : Z → ℝ} {A H : ι → Z → ℝ} (v : Z) (e : ι → Z)
    (hW : LocallyIntegrable W μ) (hS : LocallyIntegrable S μ)
    (hH : ∀ i, LocallyIntegrable (H i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hχ : ContDiff ℝ ∞ χ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x, ρ x * W x * fderiv ℝ φ x v ∂μ) =
        (∑ i, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, S x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * (χ x * W x) * fderiv ℝ φ x v ∂μ) =
      (∑ i, ∫ x, A i x * (χ x * H i x) * fderiv ℝ φ x (e i) ∂μ) -
        ∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
          ∑ i, A i x * fderiv ℝ χ x (e i) * H i x) * φ x ∂μ := by
  classical
  have hdc (z : Z) : Continuous (fun x => fderiv ℝ χ x z) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ (z : Z) : Continuous (fun x => fderiv ℝ φ x z) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI (z : Z) : Integrable (fun x => (ρ x * χ x) * W x * fderiv ℝ φ x z) μ :=
    integrable_local_coefficient_test hΩ hW (hρ.continuousOn.mul hχ.continuous.continuousOn)
      (hdφ z) (hφc.fderiv_apply ℝ z) ((tsupport_fderiv_apply_subset ℝ z).trans hφs)
  have hJ : Integrable (fun x => (ρ x * fderiv ℝ χ x v) * W x * φ x) μ :=
    integrable_local_coefficient_test hΩ hW (hρ.continuousOn.mul (hdc v).continuousOn)
      hφ.continuous hφc hφs
  have hF (i) : Integrable (fun x => (A i x * χ x) * H i x *
      fderiv ℝ φ x (e i)) μ :=
    integrable_local_coefficient_test hΩ (hH i)
      ((hA i).continuousOn.mul hχ.continuous.continuousOn)
      (hdφ (e i)) (hφc.fderiv_apply ℝ (e i))
      ((tsupport_fderiv_apply_subset ℝ (e i)).trans hφs)
  have hC (i) : Integrable (fun x => (A i x * fderiv ℝ χ x (e i)) * H i x * φ x) μ :=
    integrable_local_coefficient_test hΩ (hH i)
      ((hA i).continuousOn.mul (hdc (e i)).continuousOn) hφ.continuous hφc hφs
  have hSφ : Integrable (fun x => χ x * S x * φ x) μ :=
    integrable_local_coefficient_test hΩ hS hχ.continuous.continuousOn hφ.continuous hφc hφs
  have hproduct (z x : Z) : fderiv ℝ (fun y => χ y * φ y) x z =
      χ x * fderiv ℝ φ x z + fderiv ℝ χ x z * φ x := by
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hleft : (∫ x, ρ x * W x * fderiv ℝ (fun y => χ y * φ y) x v ∂μ) =
      (∫ x, (ρ x * χ x) * W x * fderiv ℝ φ x v ∂μ) +
        ∫ x, (ρ x * fderiv ℝ χ x v) * W x * φ x ∂μ := by
    rw [← integral_add (hI v) hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hproduct]; ring
  have hright (i) :
      (∫ x, A i x * H i x * fderiv ℝ (fun y => χ y * φ y) x (e i) ∂μ) =
        (∫ x, (A i x * χ x) * H i x * fderiv ℝ φ x (e i) ∂μ) +
          ∫ x, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x ∂μ := by
    rw [← integral_add (hF i) (hC i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hproduct]; ring
  have hsrc : (∫ x, S x * (χ x * φ x) ∂μ) = ∫ x, χ x * S x * φ x ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  have hh := hweak (fun x => χ x * φ x) (hχ.mul hφ) hφc.mul_left
    (tsupport_mul_subset_right.trans hφs)
  rw [hleft, hsrc] at hh
  simp_rw [hright] at hh
  rw [Finset.sum_add_distrib] at hh
  have htarget :
      (∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, A i x * fderiv ℝ χ x (e i) * H i x) * φ x ∂μ) =
      (∫ x, χ x * S x * φ x ∂μ) +
        (∫ x, (ρ x * fderiv ℝ χ x v) * W x * φ x ∂μ) -
          ∑ i, ∫ x, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x ∂μ := by
    have hsum : Integrable (fun x => ∑ i, (A i x * fderiv ℝ χ x (e i)) *
        H i x * φ x) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun i _ => hC i)
    calc
      _ = ∫ x, (χ x * S x * φ x + (ρ x * fderiv ℝ χ x v) * W x * φ x) -
          (∑ i, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [sub_mul, add_mul, Finset.sum_mul]
      _ = _ := by
        have hs := integral_sub (hSφ.add hJ) hsum
        simp only [Pi.add_apply] at hs
        rw [hs, integral_add hSφ hJ,
          integral_finsetSum Finset.univ (fun i _ => hC i)]
  rw [htarget]
  have hcommL : (fun x => ρ x * (χ x * W x) * fderiv ℝ φ x v) =
      fun x => (ρ x * χ x) * W x * fderiv ℝ φ x v := by funext x; ring
  have hcommF (i) : (fun x => A i x * (χ x * H i x) * fderiv ℝ φ x (e i)) =
      fun x => (A i x * χ x) * H i x * fderiv ℝ φ x (e i) := by funext x; ring
  simp_rw [hcommL, hcommF]
  linarith only [hh]


private lemma cutoff_gradient_flux
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W H J A χ : Z → ℝ} (d e : Z)
    (hW : LocallyIntegrable W μ) (hH : LocallyIntegrable H μ)
    (hJ : LocallyIntegrable J μ) (hA : ContDiffOn ℝ ∞ A Ω) (hχ : ContDiff ℝ ∞ χ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, W x * fderiv ℝ φ x e ∂μ) = -∫ x, J x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, A x * (χ x * H x + fderiv ℝ χ x d * W x) * fderiv ℝ φ x e ∂μ) =
      (∫ x, A x * (χ x * H x) * fderiv ℝ φ x e ∂μ) -
        ∫ x, (A x * fderiv ℝ χ x d * J x +
          fderiv ℝ (fun y => A y * fderiv ℝ χ y d) x e * W x) * φ x ∂μ := by
  have hdχ : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x d) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hAc := hA.mul hdχ.contDiffOn
  have hi₁ : Integrable (fun x => (A x * χ x) * H x * fderiv ℝ φ x e) μ :=
    integrable_local_coefficient_test hΩ hH (hA.continuousOn.mul hχ.continuous.continuousOn)
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hφs)
  have hi₂ : Integrable (fun x => (A x * fderiv ℝ χ x d) * W x * fderiv ℝ φ x e) μ :=
    integrable_local_coefficient_test hΩ hW hAc.continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hφs)
  have hh := integral_weak_product_deriv hΩ e hW hJ hAc hweak hφ hφc hφs
  calc
    _ = (∫ x, (A x * χ x) * H x * fderiv ℝ φ x e ∂μ) +
        ∫ x, (A x * fderiv ℝ χ x d) * W x * fderiv ℝ φ x e ∂μ := by
      rw [← integral_add hi₁ hi₂]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; ring
    _ = _ := by
      rw [hh, sub_eq_add_neg]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; ring

private lemma localized_divergence_equation
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W S ρ χ : Z → ℝ} {A H J : ι → Z → ℝ} (v : Z) (d e : ι → Z)
    (hW : LocallyIntegrable W μ) (hS : LocallyIntegrable S μ)
    (hH : ∀ i, LocallyIntegrable (H i) μ) (hJ : ∀ i, LocallyIntegrable (J i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hχ : ContDiff ℝ ∞ χ)
    (hspace : ∀ i (φ : Z → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x, W x * fderiv ℝ φ x (e i) ∂μ) = -∫ x, J i x * φ x ∂μ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x, ρ x * W x * fderiv ℝ φ x v ∂μ) =
        (∑ i, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, S x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * (χ x * W x) * fderiv ℝ φ x v ∂μ) =
      (∑ i, ∫ x, A i x * (χ x * H i x + fderiv ℝ χ x (d i) * W x) *
        fderiv ℝ φ x (e i) ∂μ) -
      ∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, (A i x * fderiv ℝ χ x (e i) * H i x +
          A i x * fderiv ℝ χ x (d i) * J i x +
          fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x)) * φ x ∂μ := by
  classical
  let L := fun x => χ x * S x + ρ x * fderiv ℝ χ x v * W x -
    ∑ i, A i x * fderiv ℝ χ x (e i) * H i x
  let C := fun i x => A i x * fderiv ℝ χ x (d i) * J i x +
    fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x
  have hdχ (z : Z) : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x z) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hlocal {f c : Z → ℝ} (hf : LocallyIntegrable f μ)
      (hc : ContinuousOn c Ω) : Integrable (fun x => c x * f x * φ x) μ :=
    integrable_local_coefficient_test hΩ hf hc hφ.continuous hφc hφs
  have hC (i) : Integrable (fun x => C i x * φ x) μ := by
    have hi₁ := hlocal (hJ i) ((hA i).mul (hdχ (d i)).contDiffOn).continuousOn
    have hcoef : ContDiffOn ℝ ∞ (fun x => A i x * fderiv ℝ χ x (d i)) Ω :=
      (hA i).mul (hdχ (d i)).contDiffOn
    have hdcoef : ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i)) Ω :=
      (hcoef.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    have hi₂ := hlocal hW hdcoef.continuousOn
    convert hi₁.add hi₂ using 1
    funext x
    simp only [C, Pi.add_apply, add_mul]
  have hL : Integrable (fun x => L x * φ x) μ := by
    have hi₁ := hlocal hS hχ.continuous.continuousOn
    have hi₂ := hlocal hW (hρ.mul (hdχ v).contDiffOn).continuousOn
    have hi₃ (i) := hlocal (hH i) ((hA i).mul (hdχ (e i)).contDiffOn).continuousOn
    have hi := (hi₁.add hi₂).sub (integrable_finsetSum Finset.univ (fun i _ => hi₃ i))
    convert hi using 1
    funext x
    simp only [L, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_mul]
  have hh := cutoff_weighted_weak_equation hΩ v e hW hS hH hρ hA hχ hweak hφ hφc hφs
  have hflux (i) := cutoff_gradient_flux hΩ (d i) (e i) hW (hH i) (hJ i)
    (hA i) hχ (hspace i) hφ hφc hφs
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hflux i)
  rw [Finset.sum_sub_distrib] at hsum
  have hsource :
      (∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, (A i x * fderiv ℝ χ x (e i) * H i x +
          A i x * fderiv ℝ χ x (d i) * J i x +
          fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x)) * φ x ∂μ) =
        (∫ x, L x * φ x ∂μ) - ∑ i, ∫ x, C i x * φ x ∂μ := by
    have hi : Integrable (fun x => ∑ i, C i x * φ x) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun i _ => hC i)
    calc
      _ = ∫ x, L x * φ x - ∑ i, C i x * φ x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only [L, C]
          simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib]
          ring
      _ = _ := by
        rw [integral_sub hL hi, integral_finsetSum Finset.univ (fun i _ => hC i)]
  rw [hsource, hsum]
  change _ = _ - ∫ x, L x * φ x ∂μ at hh
  linarith only [hh]


private def scalarLpMultiplier {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => hχ.toLp χ • f
      map_add' := fun f g => Lp.add_smul (hχ.toLp χ) f g
      map_smul' := fun r f => (Lp.smul_comm r (hχ.toLp χ) f).symm }
    ‖hχ.toLp χ‖ (fun f => Lp.norm_smul_le (hχ.toLp χ) f)

private lemma scalarLpMultiplier_coeFn {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) (f : Lp ℝ 2 ν) :
    (scalarLpMultiplier hχ f : Y → ℝ) =ᵐ[ν] fun x => χ x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hχ.toLp χ) f, hχ.coeFn_toLp] with x hm hx
  exact hm.trans (congrArg (fun z : ℝ => z * f x) hx)

private lemma localized_source_lp_bound
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {c₀ c₁ : Z → ℝ} {a b c : ι → Z → ℝ}
    (hc₀ : MemLp c₀ ∞ μ) (hc₁ : MemLp c₁ ∞ μ)
    (ha : ∀ i, MemLp (a i) ∞ μ) (hb : ∀ i, MemLp (b i) ∞ μ)
    (hc : ∀ i, MemLp (c i) ∞ μ)
    (S W : Lp ℝ 2 μ) (H J : ι → Lp ℝ 2 μ) :
    ∃ T : Lp ℝ 2 μ,
      (T =ᵐ[μ] fun x => c₀ x * S x + c₁ x * W x -
        ∑ i, (a i x * H i x + b i x * J i x + c i x * W x)) ∧
      ‖T‖ ≤ ‖scalarLpMultiplier hc₀‖ * ‖S‖ + ‖scalarLpMultiplier hc₁‖ * ‖W‖ +
        ∑ i, (‖scalarLpMultiplier (ha i)‖ * ‖H i‖ +
          ‖scalarLpMultiplier (hb i)‖ * ‖J i‖ + ‖scalarLpMultiplier (hc i)‖ * ‖W‖) := by
  classical
  let X := fun i => scalarLpMultiplier (ha i) (H i) +
    scalarLpMultiplier (hb i) (J i) + scalarLpMultiplier (hc i) W
  have hX (i) : X i =ᵐ[μ] fun x => a i x * H i x + b i x * J i x + c i x * W x := by
    filter_upwards [Lp.coeFn_add (scalarLpMultiplier (ha i) (H i) +
        scalarLpMultiplier (hb i) (J i)) (scalarLpMultiplier (hc i) W),
      Lp.coeFn_add (scalarLpMultiplier (ha i) (H i)) (scalarLpMultiplier (hb i) (J i)),
      scalarLpMultiplier_coeFn (ha i) (H i), scalarLpMultiplier_coeFn (hb i) (J i),
      scalarLpMultiplier_coeFn (hc i) W] with x h₁ h₂ h₃ h₄ h₅
    change (scalarLpMultiplier (ha i) (H i) + scalarLpMultiplier (hb i) (J i) +
      scalarLpMultiplier (hc i) W) x = _
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, h₅]
  let T := scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W - ∑ i, X i
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W) (∑ i, X i),
      Lp.coeFn_add (scalarLpMultiplier hc₀ S) (scalarLpMultiplier hc₁ W),
      scalarLpMultiplier_coeFn hc₀ S, scalarLpMultiplier_coeFn hc₁ W,
      Lp.coeFn_fun_finsetSum Finset.univ X, ae_all_iff.mpr hX] with x h₁ h₂ h₃ h₄ h₅ h₆
    change (scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W - ∑ i, X i) x = _
    rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, h₅]
    simp only [h₆]
  · have hXn (i) : ‖X i‖ ≤ ‖scalarLpMultiplier (ha i)‖ * ‖H i‖ +
        ‖scalarLpMultiplier (hb i)‖ * ‖J i‖ + ‖scalarLpMultiplier (hc i)‖ * ‖W‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((scalarLpMultiplier (ha i)).le_opNorm _)
          ((scalarLpMultiplier (hb i)).le_opNorm _))) ((scalarLpMultiplier (hc i)).le_opNorm _))
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((scalarLpMultiplier hc₀).le_opNorm _)
        ((scalarLpMultiplier hc₁).le_opNorm _)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hXn i)))


omit [FiniteDimensional ℝ E] in
private lemma product_flux_zero_boundary
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    {O : Set Eucl}
    (W S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ O)
    (hpzero : (fun t => ∫ y in O, W (t, y) * ψ y) =ᵐ[volume.restrict (Icc a r)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, W p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) :
    let P := fun t => ∫ y in O, W (t, y) * ψ y
    let R := fun t => (∫ y in O, S (t, y) * ψ y) -
      ∑ j, ∫ y in O, Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * P t + η t * R t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * P t + η t * R t) = 0 := by
  classical
  intro P R
  let μ := volume.restrict (Icc a b)
  have hψm : MemLp ψ 2 (volume.restrict O) :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψm (j) : MemLp (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) 2
      (volume.restrict O) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have hP : MemLp P 2 μ := (product_pairing_memLp W hψm).1
  have hS : MemLp (fun t => ∫ y in O, S (t, y) * ψ y) 2 μ :=
    (product_pairing_memLp S hψm).1
  have hQ (j) : MemLp (fun t => ∫ y in O,
      Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) 2 μ :=
    (product_pairing_memLp (Q j) (hdψm j)).1
  have hR : MemLp R 2 μ := hS.sub (memLp_finsetSum Finset.univ (fun j _ => hQ j))
  apply zero_initial_boundary_of_local_weak_deriv hab har hrb
    (hP.integrable (by norm_num)) (hR.integrable (by norm_num)) hpzero
  intro η hη hηc hηs
  have hηm : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hηc
  have hdηm : MemLp (deriv η) 2 μ :=
    (hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hηc.deriv
  have htensor : HasCompactSupport (fun p : ℝ × Eucl => η p.1 * ψ p.2) :=
    (hηc.isCompact.prod hψc.isCompact).of_isClosed_subset (isClosed_tsupport _)
      tsupport_tensor_mul_subset
  have hh := hweak (fun p => η p.1 * ψ p.2)
    ((hη.comp contDiff_fst).mul (hψ.comp contDiff_snd)) htensor
    (tsupport_tensor_mul_subset.trans (prod_mono hηs hψs))
  have hpoint := fderiv_tensor_mul (hη.differentiable (by simp)) (hψ.differentiable (by simp))
  have hleft : (∫ p, W p * fderiv ℝ (fun q : ℝ × Eucl => η q.1 * ψ q.2) p (1, 0)
      ∂μ.prod (volume.restrict O)) = ∫ t, deriv η t * P t ∂μ := by
    rw [(product_pairing_raw_time_test W hψm hdηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; rw [hpoint]; simp; ring
  have hflux (j) : (∫ p, Q j p *
      fderiv ℝ (fun q : ℝ × Eucl => η q.1 * ψ q.2) p (0, EuclideanSpace.single j 1)
      ∂μ.prod (volume.restrict O)) =
        ∫ t, η t * (∫ y in O, Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) ∂μ := by
    rw [(product_pairing_raw_time_test (Q j) (hdψm j) hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; rw [hpoint]; simp; ring
  have hsource : (∫ p, S p * (η p.1 * ψ p.2) ∂μ.prod (volume.restrict O)) =
      ∫ t, η t * (∫ y in O, S (t, y) * ψ y) ∂μ := by
    rw [(product_pairing_raw_time_test S hψm hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; ring
  rw [hleft, hsource] at hh
  have hsumFlux := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hflux j)
  rw [hsumFlux] at hh
  have hiS : Integrable (fun t => η t * (∫ y in O, S (t, y) * ψ y)) μ :=
    (hηm.mul (r := 1) hS).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hiQ (j) : Integrable (fun t => η t * (∫ y in O, Q j (t, y) *
      fderiv ℝ ψ y (EuclideanSpace.single j 1))) μ :=
    (hηm.mul (r := 1) (hQ j)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hRint : (∫ t, η t * R t ∂μ) =
      (∫ t, η t * (∫ y in O, S (t, y) * ψ y) ∂μ) -
        ∑ j, ∫ t, η t * (∫ y in O, Q j (t, y) *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) ∂μ := by
    have hsum : Integrable (fun t => ∑ j, η t * (∫ y in O, Q j (t, y) *
        fderiv ℝ ψ y (EuclideanSpace.single j 1))) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun j _ => hiQ j)
    simp only [R, mul_sub, Finset.mul_sum]
    rw [integral_sub hiS hsum, integral_finsetSum Finset.univ (fun j _ => hiQ j)]
  rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
  change (∫ t, deriv η t * P t ∂μ) = -∫ t, η t * R t ∂μ
  rw [hRint]
  linarith only [hh]


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPushedRaw_smoothOn (α : M) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ContDiffOn ℝ ∞ (Chart.chartPushedRaw I α ψ) (Chart.chartTargetEuclid (I := I) α) := by
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (ψ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hψ.contMDiffOn.comp (contMDiffOn_extChartAt_symm (I := I) α)
      (fun y hy => (extChartAt I α).map_target hy)
  have he : ContDiffOn ℝ ∞
      ((ψ ∘ (extChartAt I α).symm) ∘ (toEuclidean (E := E)).symm)
      (Chart.chartTargetEuclid (I := I) α) := by
    apply hcomp.contDiffOn.comp (toEuclidean (E := E)).symm.contDiff.contDiffOn
    intro y hy
    rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hy
  exact he.congr (fun y hy => Chart.chartPushedRaw_apply_of_mem α ψ hy)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_compact_chart_test
    (α : M) {O K : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ∃ ζ : Eucl → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ζ y = ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ∧
        fderiv ℝ ζ y = fderiv ℝ (Chart.chartPushedRaw I α ψ) y := by
  obtain ⟨δ, θ, hδ, _, hθ, hθc, _, hθone, hθs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  let ζ := fun y => θ y * Chart.chartPushedRaw I α ψ y
  have hζs : tsupport ζ ⊆ O := tsupport_mul_subset_left.trans hθs
  have hζ : ContDiff ℝ ∞ ζ :=
    (hθ.contDiffOn.mul ((chartPushedRaw_smoothOn α hψ).mono hOs)).contDiff_of_tsupport_subset
      hO hζs
  refine ⟨ζ, hζ, hθc.mul_right, hζs, ?_⟩
  intro y hy
  have hnear : ζ =ᶠ[𝓝 y] Chart.chartPushedRaw I α ψ := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hδ K hy)] with z hz
    change θ z * Chart.chartPushedRaw I α ψ z = _
    rw [hθone z (Metric.thickening_subset_cthickening δ K hz), one_mul]
  refine ⟨?_, hnear.fderiv_eq⟩
  exact hnear.eq_of_nhds.trans (Chart.chartPushedRaw_apply_of_mem α ψ (hOs (hKO hy)))

omit [FiniteDimensional ℝ E] in
private lemma product_pairing_congr_on_support
    {ν : Measure ℝ} {O K : Set Eucl}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    (hW : ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → W p = 0)
    {ψ ζ : Eucl → ℝ} (heq : ∀ y ∈ K, ψ y = ζ y) :
    (fun t => ∫ y in O, W (t, y) * ψ y) =ᵐ[ν]
      (fun t => ∫ y in O, W (t, y) * ζ y) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hW] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with y hy
  by_cases h : y ∈ K
  · rw [heq y h]
  · rw [hy h, zero_mul, zero_mul]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma product_flux_native_chart_test
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    (α : M) {O K : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (W S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hW : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → W p = 0)
    (hS : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → S p = 0)
    (hQ : ∀ j, ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Q j p = 0)
    (hzero : W =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, W p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let P := fun t => ∫ y in O, W (t, y) * Chart.chartPushedRaw I α ψ y
    let R := fun t => (∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y) -
      ∑ j, ∫ y in O, Q j (t, y) *
        fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * P t + η t * R t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * P t + η t * R t) = 0 := by
  classical
  intro P R
  obtain ⟨ζ, hζ, hζc, hζs, heq⟩ := exists_compact_chart_test α hO hOs hK hKO hψ
  have hval : ∀ y ∈ K, Chart.chartPushedRaw I α ψ y = ζ y := by
    intro y hy
    rw [Chart.chartPushedRaw_apply_of_mem α ψ (hOs (hKO hy))]
    exact (heq y hy).1.symm
  have hgrad (j) : ∀ y ∈ K,
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) =
        fderiv ℝ ζ y (EuclideanSpace.single j 1) := by
    intro y hy
    rw [(heq y hy).2]
  have heP := product_pairing_congr_on_support W hW hval
  have heS := product_pairing_congr_on_support S hS hval
  have heQ (j) := product_pairing_congr_on_support (Q j) (hQ j) (hgrad j)
  have hpzero : (fun t => ∫ y in O, W (t, y) * ζ y) =ᵐ[volume.restrict (Icc a r)] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    change (∫ y in O, W (t, y) * ζ y) = 0
    calc
      _ = ∫ y in O, (0 : ℝ) := integral_congr_ae (ht.mono fun y hy => by simp [hy])
      _ = 0 := integral_zero _ _
  intro η hη hηb
  obtain ⟨hi, hv⟩ := product_flux_zero_boundary hab har hrb W S Q hζ hζc hζs
    hpzero hweak η hη hηb
  have he : (fun t => deriv η t * P t + η t * R t) =ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv η t * (∫ y in O, W (t, y) * ζ y) + η t *
        ((∫ y in O, S (t, y) * ζ y) -
          ∑ j, ∫ y in O, Q j (t, y) * fderiv ℝ ζ y (EuclideanSpace.single j 1))) := by
    filter_upwards [heP, heS, ae_all_iff.2 heQ] with t htP htS htQ
    dsimp only [P, R]
    rw [htP, htS]
    simp_rw [htQ]
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hv⟩

omit [FiniteDimensional ℝ E] in
private lemma integrable_coefficient_on_precompact
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {c f : Eucl → ℝ} (hc : ContinuousOn c (closure O))
    (hf : MemLp f 2 (volume.restrict O)) :
    Integrable (fun y => c y * f y) (volume.restrict O) := by
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  exact ((hc.memLp_top_of_subset_isCompact hOc hO subset_closure).fun_mul (r := 2) hf)
    |>.integrable (by norm_num)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_pairing_integrable
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : Eucl → ℝ} (hf : MemLp f 2 (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    Integrable (fun y => densityOnEuclid g α y * f y * Chart.chartPushedRaw I α ψ y)
      (volume.restrict O) := by
  have hc := ((densityOnEuclid_contDiffOn g α).continuousOn.mono hOs).mul
    ((chartPushedRaw_smoothOn α hψ).continuousOn.mono hOs)
  convert integrable_coefficient_on_precompact hO.measurableSet hOc hc hf using 1
  ext y
  dsimp only [Pi.mul_apply]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_flux_term_integrable
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) {f : Eucl → ℝ}
    (hf : MemLp f 2 (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    Integrable (fun y => weightedInvGramOnEuclid g α i j y * f y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1))
      (volume.restrict O) := by
  have hs := chartPushedRaw_smoothOn α hψ
  have hopen : IsOpen (Chart.chartTargetEuclid (I := I) α) := by
    rw [Chart.chartTargetEuclid_eq_preimage_symm]
    exact (isOpen_extChartAt_target (I := I) α).preimage (toEuclidean (E := E)).symm.continuous
  have hd := hs.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hd' : ContinuousOn (fun y => fderiv ℝ (Chart.chartPushedRaw I α ψ) y
      (EuclideanSpace.single j 1)) (closure O) :=
    (hd.clm_apply continuousOn_const).mono hOs
  have hc := ((weightedInvGramOnEuclid_contDiffOn g α i j).continuousOn.mono hOs).mul hd'
  convert integrable_coefficient_on_precompact hO.measurableSet hOc hc hf using 1
  ext y
  dsimp only [Pi.mul_apply]
  ring

private lemma coordinate_lift_source_pairing
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {P T : Eucl → ℝ} (hPm : Measurable P) (hPc : HasCompactSupport P)
    (hPs : tsupport P ⊆ O) (hPl : MemLp P 2 (volume.restrict O))
    (hTm : Measurable T) (hTc : HasCompactSupport T) (hTs : tsupport T ⊆ O)
    (hTl : MemLp T 2 (volume.restrict O))
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α P)
    (hF : (F : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] Chart.chartPullback I α T)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    (∫ x, F x * ψ x ∂riemannianVolumeMeasure I M h) -
      (∫ x, metricScalarAt h x * scalarH1ToL2 g a x * ψ x
        ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y *
        (T y - Chart.chartPushedRaw I α (metricScalarAt h) y * P y) *
          Chart.chartPushedRaw I α ψ y := by
  have htarget := subset_closure.trans hOs
  have hsource := integral_of_coordinate_representative g h hb α htarget
    hTm hTc hTs hF ψ hψ.continuous.measurable
  have hcurv := integral_of_coordinate_representative g h hb α htarget
    hPm hPc hPs ha (fun x => metricScalarAt h x * ψ x)
      (((metricScalar_smooth h).continuous.mul hψ.continuous).measurable)
  have hSi : Integrable (fun y => densityOnEuclid h α y * T y *
      Chart.chartPushedRaw I α ψ y) (volume.restrict O) :=
    coordinate_pairing_integrable h α hO hOc hOs hTl hψ
  have hCi : Integrable (fun y => densityOnEuclid h α y * P y *
      Chart.chartPushedRaw I α (fun x => metricScalarAt h x * ψ x) y)
      (volume.restrict O) :=
    coordinate_pairing_integrable h α hO hOc hOs hPl ((metricScalar_smooth h).mul hψ)
  have hSe : (∫ x, F x * ψ x ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * T y * Chart.chartPushedRaw I α ψ y := by
    rw [hsource]
    apply setIntegral_congr_fun hO.measurableSet
    intro y hy
    dsimp only
    rw [Chart.chartPushedRaw_apply_of_mem α ψ (htarget hy)]
  have hCe : (∫ x, metricScalarAt h x * scalarH1ToL2 g a x * ψ x
      ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * P y *
        Chart.chartPushedRaw I α (fun x => metricScalarAt h x * ψ x) y := by
    calc
      _ = ∫ x, scalarH1ToL2 g a x * (metricScalarAt h x * ψ x)
          ∂riemannianVolumeMeasure I M h := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
      _ = _ := hcurv.trans (setIntegral_congr_fun hO.measurableSet fun y hy => by
        rw [Chart.chartPushedRaw_apply_of_mem α _ (htarget hy)])
  rw [hSe, hCe, ← integral_sub hSi hCi]
  apply setIntegral_congr_fun hO.measurableSet
  intro y hy
  dsimp only
  rw [Chart.chartPushedRaw_apply_of_mem α _ (htarget hy),
    Chart.chartPushedRaw_apply_of_mem α _ (htarget hy),
    Chart.chartPushedRaw_apply_of_mem α _ (htarget hy)]
  ring

private lemma native_boundary_of_localized_chart_equation
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (α : M) {O K : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc a b)))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc a b)))
    (P T : ℝ → Eucl → ℝ)
    (D : Fin (Module.finrank ℝ E) → ℝ → Lp ℝ 2 (volume.restrict O))
    (Mass S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hraw : ∀ᵐ t ∂volume.restrict (Icc a b),
      Measurable (P t) ∧ HasCompactSupport (P t) ∧ tsupport (P t) ⊆ O ∧
      MemLp (P t) 2 (volume.restrict O) ∧ Measurable (T t) ∧
      HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧ MemLp (T t) 2 (volume.restrict O))
    (hV : ∀ᵐ t ∂volume.restrict (Icc a b),
      (scalarH1ToL2 g₀ (V t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀]
        Chart.chartPullback I α (P t))
    (hF : ∀ᵐ t ∂volume.restrict (Icc a b),
      (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀] Chart.chartPullback I α (T t))
    (hD : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i,
      DeGiorgi.HasWeakPartialDeriv i (D i t) (P t) O)
    (hMass : ∀ᵐ t ∂volume.restrict (Icc a b),
      (fun y => Mass (t, y)) =ᵐ[volume.restrict O]
        fun y => densityOnEuclid (g t) α y * P t y)
    (hS : ∀ᵐ t ∂volume.restrict (Icc a b),
      (fun y => S (t, y)) =ᵐ[volume.restrict O] fun y => densityOnEuclid (g t) α y *
        (T t y - Chart.chartPushedRaw I α (metricScalarAt (g t)) y * P t y))
    (hQ : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ j,
      (fun y => Q j (t, y)) =ᵐ[volume.restrict O]
        fun y => ∑ i, weightedInvGramOnEuclid (g t) α i j y * D i t y)
    (hMs : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Mass p = 0)
    (hSs : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → S p = 0)
    (hQs : ∀ j, ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Q j p = 0)
    (hzero : Mass =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, Mass p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) :
    let pt := projIcc a b hab.le
    let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
    let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x ∂μ t
      let Qψ := fun t => (∫ x, F t x * ψ x ∂μ t) - e (pt t) (V t) z -
        ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x ∂μ t
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
        Integrable (fun t => deriv η t * Pψ t + η t * Qψ t)
          (volume.restrict (Icc a b)) ∧
        (∫ t in Icc a b, deriv η t * Pψ t + η t * Qψ t) = 0 := by
  classical
  intro pt μ e ψ hψ hψc z Pψ Qψ η hη hηb
  obtain ⟨hi, hv⟩ := product_flux_native_chart_test hab har hrb α hO
    (subset_closure.trans hOs) hK hKO Mass S Q hMs hSs hQs hzero hweak hψ η hη hηb
  have he : (fun t => deriv η t * Pψ t + η t * Qψ t) =ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv η t * (∫ y in O, Mass (t, y) * Chart.chartPushedRaw I α ψ y) +
        η t * ((∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y) -
          ∑ j, ∫ y in O, Q j (t, y) *
            fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hraw, hV, hF, hD,
      hMass, hS, hQ] with t ht hrawt hVt hFt hDt hMt hSt hQt
    rcases hrawt with ⟨hPm, hPc, hPs, hPl, hTm, hTc, hTs, hTl⟩
    have hpt : (pt t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hab.le ht)
    have hm : Pψ t = ∫ y in O, Mass (t, y) * Chart.chartPushedRaw I α ψ y := by
      dsimp only [Pψ, μ]
      rw [hpt, integral_of_coordinate_representative g₀ (g t) (hb t ht) α
        (subset_closure.trans hOs) hPm hPc hPs hVt ψ hψ.continuous.measurable]
      apply integral_congr_ae
      filter_upwards [hMt, ae_restrict_mem hO.measurableSet] with y hy hyO
      rw [hy, Chart.chartPushedRaw_apply_of_mem α ψ (hOs (subset_closure hyO))]
    have hs := coordinate_lift_source_pairing g₀ (g t) (hb t ht) α hO hOc hOs
      (V t) (F t) hPm hPc hPs hPl hTm hTc hTs hTl hVt hFt hψ
    have hsource : (∫ x, F t x * ψ x ∂riemannianVolumeMeasure I M (g t)) -
        (∫ x, metricScalarAt (g t) x * scalarH1ToL2 g₀ (V t) x * ψ x
          ∂riemannianVolumeMeasure I M (g t)) =
        ∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y :=
      hs.trans (integral_congr_ae (hSt.symm.mono fun y hy =>
        congrArg (fun z : ℝ => z * Chart.chartPushedRaw I α ψ y) hy))
    have henergy : e (pt t) (V t) z = ∫ y in O, ∑ i, ∑ j,
        weightedInvGramOnEuclid (g t) α i j y * D i t y *
          fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
      have hh := (transported_energy_of_coordinate_lift g₀ (g (pt t))
        (hb (pt t) (pt t).property) α hO hOc hOs (V t) hPs hVt
        (fun i => D i t) hDt ψ hψ hψc).2
      calc
        _ = ∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g (pt t)) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
          exact hh
        _ = _ := by rw [hpt]
    have hint i j := coordinate_flux_term_integrable (g t) α hO hOc hOs i j
      (Lp.memLp (D i t)) hψ
    have heflux : e (pt t) (V t) z = ∑ j, ∫ y in O, Q j (t, y) *
        fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
      rw [henergy]
      calc
        _ = ∑ i, ∑ j, ∫ y in O, weightedInvGramOnEuclid (g t) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
          exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint i j)
        _ = ∑ j, ∑ i, ∫ y in O, weightedInvGramOnEuclid (g t) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← integral_finsetSum _ (fun i _ => hint i j)]
          apply integral_congr_ae
          filter_upwards [hQt j] with y hy
          rw [hy, Finset.sum_mul]
    rw [hm]
    congr 1
    dsimp only [Qψ, μ]
    rw [hpt, heflux]
    rw [← hsource]
    ring
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hv⟩

omit [I.Boundaryless] in
private lemma exists_native_cutoff_forcing_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (S : Lp ℝ 2 (ν.prod (volume.restrict O))),
      ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g)) 2 ν,
      ∃ T : Y → Eucl → ℝ,
        (∀ t, Measurable (T t) ∧ HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧
          MemLp (T t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (T t)) ∧
        (∀ᵐ t ∂ν, (T t) =ᵐ[volume.restrict O] fun y => χ y * S (t, y)) ∧
        ‖F‖ ≤ C * ‖S‖ := by
  obtain ⟨J, hJ⟩ := exists_local_scalar_pullback g α hO hOc hOs hχ hχc hχs
  refine ⟨‖J‖, norm_nonneg _, ?_⟩
  intro Y _ ν _ S
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let v := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) S
  let T := fun t y => χ y * v t y
  let F := J.compLpL 2 ν v
  refine ⟨F, T, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨hχ.measurable.mul (Lp.stronglyMeasurable (v t)).measurable,
      hχc.mul_right, tsupport_mul_subset_left.trans hχs, ?_⟩
    exact (hχ.memLp_top_of_hasCompactSupport hχc (volume.restrict O)).fun_mul (r := 2)
      (Lp.memLp (v t))
  · filter_upwards [ContinuousLinearMap.coeFn_compLpL J v] with t ht
    rw [ht]
    exact hJ (v t)
  · filter_upwards [Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) S] with t ht
    exact ht.mono fun y hy => congrArg (χ y * ·) hy
  · have hn := (J.compLpL 2 ν).le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le J) v
    exact hn.trans_eq (by rw [show ‖v‖ = ‖S‖ from LinearIsometryEquiv.norm_map _ _])

omit [FiniteDimensional ℝ E] in
private lemma compact_product_coefficient_bound
    {a b : ℝ} {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {f : ℝ × Eucl → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ closure O)) :
    MemLp f ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have hh := hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
    (measurableSet_Icc.prod hO) (prod_mono Subset.rfl subset_closure)
    (μ := (volume : Measure ℝ).prod volume)
  rwa [← Measure.prod_restrict] at hh

omit [FiniteDimensional ℝ E] in
private lemma coefficient_direction_smooth
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {f : ℝ × Eucl → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (v : ℝ × Eucl) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private lemma compact_coefficient_jets
    {a b : ℝ} {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) (hsub : Icc a b ×ˢ closure O ⊆ Ω)
    {f : ℝ × Eucl → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    MemLp f ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) ∧
      (∀ v : ℝ × Eucl, MemLp (fun p => fderiv ℝ f p v) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict O))) ∧
      (∀ v w : ℝ × Eucl, MemLp (fun p => fderiv ℝ (fun q => fderiv ℝ f q v) p w) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict O))) := by
  refine ⟨compact_product_coefficient_bound hO hOc (hf.continuousOn.mono hsub), ?_, ?_⟩
  · intro v
    exact compact_product_coefficient_bound hO hOc
      ((coefficient_direction_smooth hΩ hf v).continuousOn.mono hsub)
  · intro v w
    have hc := coefficient_direction_smooth hΩ (coefficient_direction_smooth hΩ hf v) w
    exact compact_product_coefficient_bound hO hOc (hc.continuousOn.mono hsub)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_spatial_eq_joint
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {f : ℝ × Eucl → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : ℝ × Eucl} (hp : p ∈ Ω) (v : Eucl) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 v = fderiv ℝ f p (0, v) := by
  have hd := ((hf.differentiableOn (by simp) p hp).differentiableAt (hΩ.mem_nhds hp))
  have he := hd.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  exact congrArg (fun L : Eucl →L[ℝ] ℝ => L v) he.fderiv

private lemma exists_native_supported_time_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O K : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → W p = 0) →
      ∃ V : Lp (TensorH1Compl g 0 0) 2 ν, ∃ P : Y → Eucl → ℝ,
        (∀ t, Measurable (P t) ∧ HasCompactSupport (P t) ∧ tsupport (P t) ⊆ O ∧
          MemLp (P t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (scalarH1ToL2 g (V t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (P t)) ∧
        (∀ᵐ t ∂ν, (P t) =ᵐ[volume.restrict O] fun y => W (t, y)) ∧
        ‖V‖ ≤ C * (‖W‖ + ∑ i, ‖D i‖) := by
  obtain ⟨δ, χ, _hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy =>
    hχone y (Metric.self_subset_cthickening K hy)
  obtain ⟨C, hC, hlift⟩ := exists_native_cutoff_time_lift g α hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ W D hD hW
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let w := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  have hw := Lp.curry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  have hd (i) : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D i (t, y)) (w t) O := by
    filter_upwards [hD i, hw] with t ht hwt
    exact ht.congr_ae hwt.symm EventuallyEq.rfl
  obtain ⟨V, hV, hVn⟩ := hlift ν w D hd
  let P := fun t y => χ y * w t y
  refine ⟨V, P, ?_, hV, ?_, ?_⟩
  · intro t
    refine ⟨hχ.continuous.measurable.mul (Lp.stronglyMeasurable (w t)).measurable,
      hχc.mul_right, tsupport_mul_subset_left.trans hχs, ?_⟩
    have hc := hχ.continuous.memLp_top_of_hasCompactSupport hχc (volume.restrict O)
    exact hc.fun_mul (r := 2) (Lp.memLp (w t))
  · filter_upwards [hw, Measure.ae_ae_of_ae_prod hW] with t hwt hWt
    filter_upwards [hwt, hWt] with y hy hWy
    change χ y * w t y = W (t, y)
    rw [hy]
    by_cases hyK : y ∈ K
    · rw [hχK y hyK, one_mul]
    · rw [hWy hyK, mul_zero]
  · exact hVn.trans_eq (by rw [show ‖w‖ = ‖W‖ from LinearIsometryEquiv.norm_map _ _])

omit [I.Boundaryless] in
private lemma exists_native_supported_forcing_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O K : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (S : Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → S p = 0) →
      ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g)) 2 ν,
      ∃ T : Y → Eucl → ℝ,
        (∀ t, Measurable (T t) ∧ HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧
          MemLp (T t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (T t)) ∧
        (∀ᵐ t ∂ν, (T t) =ᵐ[volume.restrict O] fun y => S (t, y)) ∧
        ‖F‖ ≤ C * ‖S‖ := by
  obtain ⟨δ, χ, _hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy =>
    hχone y (Metric.self_subset_cthickening K hy)
  obtain ⟨C, hC, hlift⟩ := exists_native_cutoff_forcing_lift g α hO hOc hOs
    hχ.continuous hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ S hS
  obtain ⟨F, T, hT, hF, he, hn⟩ := hlift ν S
  refine ⟨F, T, hT, hF, ?_, hn⟩
  filter_upwards [he, Measure.ae_ae_of_ae_prod hS] with t ht hSt
  filter_upwards [ht, hSt] with y hy hSy
  rw [hy]
  by_cases hyK : y ∈ K
  · rw [hχK y hyK, one_mul]
  · rw [hSy hyK, mul_zero]

omit [FiniteDimensional ℝ E] in
private lemma lp_matrix_flux_integral
    {μ : Measure (ℝ × Eucl)} [IsLocallyFiniteMeasure μ]
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (D Q : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (hQ : ∀ j, Q j =ᵐ[μ] fun p => ∑ i, A i j p * D i p)
    {φ : ℝ × Eucl → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
      ∑ i, ∑ j, ∫ p, A i j p * D i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
  have hint i j : Integrable (fun p => A i j p * D i p *
      fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ :=
    ((hA i j).fun_mul (r := 2) (Lp.memLp _)).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
  calc
    _ = ∑ j, ∫ p, ∑ i, A i j p * D i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hQ j] with p hp
      rw [hp, Finset.sum_mul]
    _ = ∑ j, ∑ i, ∫ p, A i j p * D i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hint i j)
    _ = _ := Finset.sum_comm

private lemma exists_native_of_supported_chart_equation
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (α : M) {O K : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (hρ : MemLp (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hrinv : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hSc : MemLp (fun p : ℝ × Eucl =>
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let R := (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g₀)
    let pt := projIcc a b hab.le
    let e := scalarMetricFamilyEnergy g₀ g hb
    ∃ Cv Cf : ℝ, 0 ≤ Cv ∧ 0 ≤ Cf ∧
      ∀ (W S : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
          (fun y => D i (t, y)) (fun y => W (t, y)) O) →
        (∀ᵐ p ∂μ, p.2 ∉ K → W p = 0) →
        (∀ᵐ p ∂μ, p.2 ∉ K → S p = 0) →
        (∀ i, ∀ᵐ p ∂μ, p.2 ∉ K → D i p = 0) →
        (W =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0) →
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
        ∃ V : Lp (TensorH1Compl g₀ 0 0) 2 ν,
        ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 ν,
          ‖V‖ ≤ Cv * (‖W‖ + ∑ i, ‖D i‖) ∧ ‖F‖ ≤ Cf * (‖S‖ + ‖W‖) ∧
          (∀ᵐ t ∂ν, (R (V t) : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t, y)) ∧
          (∀ i, ∀ᵐ t ∂ν, (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ)
            =ᵐ[volume.restrict O] fun y => D i (t, y)) ∧
          ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
            let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
            let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x
              ∂riemannianVolumeMeasure I M (g (pt t))
            let Qψ := fun t => (∫ x, F t x * ψ x
              ∂riemannianVolumeMeasure I M (g (pt t))) - e (pt t) (V t) z -
              ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x
                ∂riemannianVolumeMeasure I M (g (pt t))
            ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
              Integrable (fun t => deriv η t * Pψ t + η t * Qψ t) ν ∧
              (∫ t, deriv η t * Pψ t + η t * Qψ t ∂ν) = 0 := by
  classical
  intro ν μ R pt e
  obtain ⟨Cv, hCv, hlift⟩ := exists_native_supported_time_lift g₀ α hO hOc hOs hK hKO
  obtain ⟨Cf₀, hCf₀, hforce⟩ := exists_native_supported_forcing_lift g₀ α hO hOc hOs hK hKO
  let Csum := ‖scalarLpMultiplier hrinv‖ + ‖scalarLpMultiplier hSc‖
  let Cf := Cf₀ * Csum
  have hCsum : 0 ≤ Csum := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨Cv, Cf, hCv, mul_nonneg hCf₀ hCsum, ?_⟩
  intro W S D hD hWs hSs hDs hzero hweak
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  obtain ⟨V, P, hPraw, hV, hP, hVn⟩ := hlift ν W D hD hWs
  let T₀ := scalarLpMultiplier hrinv S + scalarLpMultiplier hSc W
  have hT₀ : T₀ =ᵐ[μ] fun p => (densityOnEuclid (g p.1) α p.2)⁻¹ * S p +
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2 * W p := by
    filter_upwards [Lp.coeFn_add (scalarLpMultiplier hrinv S) (scalarLpMultiplier hSc W),
      scalarLpMultiplier_coeFn hrinv S, scalarLpMultiplier_coeFn hSc W] with p ha hr hs
    exact ha.trans (congrArg₂ (· + ·) hr hs)
  have hT₀s : ∀ᵐ p ∂μ, p.2 ∉ K → T₀ p = 0 := by
    filter_upwards [hT₀, hWs, hSs] with p ht hw hs
    intro hp
    rw [ht, hw hp, hs hp, mul_zero, mul_zero, add_zero]
  obtain ⟨F, T, hTraw, hF, hT, hFn⟩ := hforce ν T₀ hT₀s
  have hFn' : ‖F‖ ≤ Cf * (‖S‖ + ‖W‖) := by
    have hn : ‖T₀‖ ≤ ‖scalarLpMultiplier hrinv‖ * ‖S‖ +
        ‖scalarLpMultiplier hSc‖ * ‖W‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((scalarLpMultiplier hrinv).le_opNorm S) ((scalarLpMultiplier hSc).le_opNorm W))
    have hlin : ‖T₀‖ ≤ Csum * (‖S‖ + ‖W‖) := by
      dsimp only [Csum]
      nlinarith only [hn, mul_nonneg (norm_nonneg (scalarLpMultiplier hrinv)) (norm_nonneg W),
        mul_nonneg (norm_nonneg (scalarLpMultiplier hSc)) (norm_nonneg S)]
    exact hFn.trans ((mul_le_mul_of_nonneg_left hlin hCf₀).trans_eq (mul_assoc _ _ _).symm)
  let Dc := fun i => Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hDc (i) := Lp.curry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hPD : ∀ᵐ t ∂ν, ∀ i, DeGiorgi.HasWeakPartialDeriv i (Dc i t) (P t) O := by
    filter_upwards [ae_all_iff.2 hD, hP, ae_all_iff.2 hDc] with t ht hp hd
    intro i
    exact (ht i).congr_ae hp.symm (hd i).symm
  have hRV : ∀ᵐ t ∂ν, (R (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
      fun y => W (t, y) := by
    filter_upwards [hV, hP] with t ht hp
    exact (restriction_of_native_chart_lift g₀ α hO hOc hOs (V t) ht).trans hp
  have hDV (i) : ∀ᵐ t ∂ν,
      (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun y => D i (t, y) := by
    filter_upwards [hPD, hV, hDc i] with t hd hv hc
    have hr := restriction_of_native_chart_lift g₀ α hO hOc hOs (V t) hv
    have he := scalarChartPartial_eq_of_hasWeakPartialDeriv g₀ α hO hOc hOs (V t) i
      (Dc i t) ((hd i).congr_ae hr.symm EventuallyEq.rfl)
    rw [← he]
    exact hc
  refine ⟨V, F, hVn, hFn', hRV, hDV, ?_⟩
  let Mass := scalarLpMultiplier hρ W
  have hMass := scalarLpMultiplier_coeFn hρ W
  let Q := fun j => ∑ i, scalarLpMultiplier (hA i j) (D i)
  have hQ (j) : Q j =ᵐ[μ] fun p => ∑ i,
      weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => scalarLpMultiplier (hA i j) (D i)),
      ae_all_iff.2 (fun i => scalarLpMultiplier_coeFn (hA i j) (D i))] with p hs hp
    exact hs.trans (Finset.sum_congr rfl fun i _ => hp i)
  have hMs : ∀ᵐ p ∂μ, p.2 ∉ K → Mass p = 0 := by
    filter_upwards [hMass, hWs] with p hm hw
    intro hp
    rw [hm, hw hp, mul_zero]
  have hQs (j) : ∀ᵐ p ∂μ, p.2 ∉ K → Q j p = 0 := by
    filter_upwards [hQ j, ae_all_iff.2 hDs] with p hq hd
    intro hp
    rw [hq]
    exact Finset.sum_eq_zero fun i _ => by rw [hd i hp, mul_zero]
  have hle : (volume.restrict (Icc a r)).prod (volume.restrict O) ≤ μ :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) le_rfl
  have hMzero : Mass =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0 := by
    filter_upwards [ae_mono hle hMass, hzero] with p hm hz
    change Mass p = 0
    rw [hm, hz]
    exact mul_zero _
  have hMraw : ∀ᵐ t ∂ν, (fun y => Mass (t, y)) =ᵐ[volume.restrict O]
      fun y => densityOnEuclid (g t) α y * P t y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hMass, hP] with t hm hp
    filter_upwards [hm, hp] with y hmy hpy
    rw [hmy, hpy]
  have hSraw : ∀ᵐ t ∂ν, (fun y => S (t, y)) =ᵐ[volume.restrict O] fun y =>
      densityOnEuclid (g t) α y *
        (T t y - Chart.chartPushedRaw I α (metricScalarAt (g t)) y * P t y) := by
    filter_upwards [hT, hP, Measure.ae_ae_of_ae_prod hT₀] with t ht hp ht₀
    filter_upwards [ht, hp, ht₀, ae_restrict_mem hO.measurableSet] with y hty hpy hty₀ hy
    have hne := (densityOnEuclid_pos (g t) α (hOs (subset_closure hy))).ne'
    rw [hty, hpy, hty₀]
    field_simp
    ring
  have hQraw : ∀ᵐ t ∂ν, ∀ j, (fun y => Q j (t, y)) =ᵐ[volume.restrict O] fun y =>
      ∑ i, weightedInvGramOnEuclid (g t) α i j y * Dc i t y := by
    filter_upwards [ae_all_iff.2 (fun j => Measure.ae_ae_of_ae_prod (hQ j)),
      ae_all_iff.2 hDc] with t hq hd
    intro j
    filter_upwards [hq j, ae_all_iff.2 hd] with y hqy hdy
    rw [hqy]
    exact Finset.sum_congr rfl fun i _ => by rw [hdy i]
  apply native_boundary_of_localized_chart_equation g₀ g hab har hrb hb α hO hOc hOs
    hK hKO V F P T (fun i t => Dc i t) Mass S Q
    (Eventually.of_forall fun t => ⟨(hPraw t).1, (hPraw t).2.1, (hPraw t).2.2.1,
      (hPraw t).2.2.2, hTraw t⟩) hV hF hPD hMraw hSraw hQraw hMs hSs hQs hMzero
  intro φ hφ hφc hφs
  calc
    _ = ∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ :=
      integral_congr_ae (hMass.mono fun p hp => congrArg (· * fderiv ℝ φ p (1, 0)) hp)
    _ = _ := (hweak φ hφ hφc hφs).trans (by
      rw [lp_matrix_flux_integral (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2)
        hA D Q hQ hφ hφc])

private lemma square_sum_with_scalar_le {ι : Type*} [Fintype ι]
    (x : ℝ) (f : ι → ℝ) :
    (x + ∑ i, f i) ^ 2 ≤ (Fintype.card ι + 1 : ℝ) * (x ^ 2 + ∑ i, f i ^ 2) := by
  classical
  let v : Option ι → ℝ | none => x | some i => f i
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Option ι => (1 : ℝ)) v
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one, v] using hh

private lemma compact_multiplier_product_smooth
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set Z} (hΩ : IsOpen Ω) {a χ : Z → ℝ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) :
    ContDiff ℝ ∞ (fun x => a x * χ x) ∧ HasCompactSupport (fun x => a x * χ x) ∧
      tsupport (fun x => a x * χ x) ⊆ tsupport χ := by
  refine ⟨?_, hχc.mul_left, tsupport_mul_subset_right⟩
  exact (ha.mul hχ.contDiffOn).contDiff_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hχs)

omit [FiniteDimensional ℝ E] in
private lemma localized_spatial_derivatives
    {ν : Measure ℝ} {O K : Set Eucl} (hO : IsOpen O)
    {χ : ℝ × Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ univ ×ˢ K)
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)))
    (hD : ∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D i (t, y)) (fun y => W (t, y)) O) :
    ∃ Wχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
    ∃ Dχ : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)),
      (Wχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * W p) ∧
      (∀ i, Dχ i =ᵐ[ν.prod (volume.restrict O)] fun p =>
        χ p * D i p + fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) ∧
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => Dχ i (t, y)) (fun y => Wχ (t, y)) O) ∧
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Wχ p = 0) ∧
      (∀ i, ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Dχ i p = 0) ∧
      ‖Wχ‖ ≤ (eLpNorm χ ∞ (ν.prod (volume.restrict O))).toReal * ‖W‖ ∧
      (∀ i, ‖Dχ i‖ ≤ (eLpNorm χ ∞ (ν.prod (volume.restrict O))).toReal * ‖D i‖ +
        (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞
          (ν.prod (volume.restrict O))).toReal * ‖W‖) := by
  classical
  let μ := ν.prod (volume.restrict O)
  have hc : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have hdχ (i) : ContDiff ℝ ∞ (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdc (i) : MemLp (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ :=
    (hdχ i).continuous.memLp_top_of_hasCompactSupport
      (hχc.fderiv_apply ℝ (0, EuclideanSpace.single i 1)) μ
  have hpoint (i) (p : ℝ × Eucl) :
      fderiv ℝ (fun y => χ (p.1, y)) p.2 (EuclideanSpace.single i 1) =
        fderiv ℝ χ p (0, EuclideanSpace.single i 1) :=
    fderiv_spatial_eq_joint isOpen_univ hχ.contDiffOn (mem_univ p) _
  have hdc' (i) : MemLp (fun p => fderiv ℝ (fun y => χ (p.1, y)) p.2
      (EuclideanSpace.single i 1)) ∞ μ := by
    simpa only [hpoint] using hdc i
  let Wχ := scalarLpMultiplier hc W
  have hWχ := scalarLpMultiplier_coeFn hc W
  have hex (i) := exists_lp_product_weakPartial (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hO i W (D i) hc (hdc' i)
    (Eventually.of_forall fun t =>
      (hχ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.of_le (by simp)) (hD i)
  choose Dχ hDχ hDχweak using hex
  have hformula (i) : Dχ i =ᵐ[μ] fun p => χ p * D i p +
      fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p := by
    simpa only [hpoint] using hDχ i
  refine ⟨Wχ, Dχ, hWχ, hformula, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [hDχweak i, Measure.ae_ae_of_ae_prod hWχ] with t ht he
    exact ht.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  · filter_upwards [hWχ] with p hp
    intro hn
    have hnχ : p ∉ tsupport χ := fun hm => hn (hχs hm).2
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, zero_mul]
  · intro i
    filter_upwards [hformula i] with p hp
    intro hn
    have hnχ : p ∉ tsupport χ := fun hm => hn (hχs hm).2
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, fderiv_of_notMem_tsupport ℝ hnχ]
    simp
  · have he : Wχ = hc.toLp χ • W := rfl
    rw [he]
    have hn := Lp.norm_smul_le (r := 2) (hc.toLp χ) W
    simpa only [Lp.norm_toLp] using hn
  · intro i
    let data : Bool → Lp ℝ 2 μ | false => D i | true => W
    let coeff : Bool → ℝ × Eucl → ℝ
      | false => χ
      | true => fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)
    let bounds : Bool → ℝ
      | false => (eLpNorm χ ∞ μ).toReal
      | true => (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ).toReal
    have hcoeff (b) : MemLp (coeff b) ∞ μ := by
      cases b
      · exact hc
      · exact hdc i
    have hbound (b) : ∀ᵐ p ∂μ, ‖coeff b p‖ ≤ bounds b := by
      cases b
      · exact memLp_top_ae_norm_bound hc
      · exact memLp_top_ae_norm_bound (hdc i)
    have hsum : Dχ i =ᵐ[μ] fun p => ∑ b, coeff b p * data b p := by
      simpa only [Fintype.sum_bool, coeff, data, add_comm] using hformula i
    have hn := norm_varying_coefficient_sum_le coeff hcoeff bounds hbound data (Dχ i) hsum
    simpa only [Fintype.sum_bool, bounds, data, add_comm] using hn

omit [FiniteDimensional ℝ E] in
private lemma exists_localized_weighted_source
    {ν : Measure ℝ} {O K : Set Eucl} {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω)
    {ρ χ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hχK : tsupport χ ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W S : Lp ℝ 2 (ν.prod (volume.restrict O)))
        (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      ∃ Sχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
        (Sχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * S p +
          ρ p * fderiv ℝ χ p (1, 0) * W p -
          ∑ i, ∑ j, (A i j p * fderiv ℝ χ p (0, EuclideanSpace.single j 1) * D i p +
            A i j p * fderiv ℝ χ p (0, EuclideanSpace.single i 1) * D j p +
            fderiv ℝ (fun q => A i j q * fderiv ℝ χ q (0, EuclideanSpace.single i 1))
              p (0, EuclideanSpace.single j 1) * W p)) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Sχ p = 0) ∧
        ‖Sχ‖ ≤ C * (‖S‖ + ‖W‖ + ∑ i, ‖D i‖) := by
  classical
  let μ := ν.prod (volume.restrict O)
  have hdχ (v : ℝ × Eucl) : ContDiff ℝ ∞ (fun p => fderiv ℝ χ p v) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hprod (a : ℝ × Eucl → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (v : ℝ × Eucl) :=
    compact_multiplier_product_smooth hΩ ha (hdχ v) (hχc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hχΩ)
  have hprodSupport (a : ℝ × Eucl → ℝ) (v : ℝ × Eucl) :
      tsupport (fun p => a p * fderiv ℝ χ p v) ⊆ tsupport χ :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ v)
  let c₁ := fun p => ρ p * fderiv ℝ χ p (1, 0)
  let aa := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => A ij.1 ij.2 p * fderiv ℝ χ p (0, EuclideanSpace.single ij.2 1)
  let bb := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => A ij.1 ij.2 p * fderiv ℝ χ p (0, EuclideanSpace.single ij.1 1)
  let cc := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => fderiv ℝ (bb ij) p (0, EuclideanSpace.single ij.2 1)
  have hc₀ : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have hc₁ : MemLp c₁ ∞ μ :=
    (hprod ρ hρ (1, 0)).1.continuous.memLp_top_of_hasCompactSupport
      (hprod ρ hρ (1, 0)).2.1 μ
  have haa (ij) : MemLp (aa ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.2 1)
    exact hh.1.continuous.memLp_top_of_hasCompactSupport hh.2.1 μ
  have hbb (ij) : MemLp (bb ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
    exact hh.1.continuous.memLp_top_of_hasCompactSupport hh.2.1 μ
  have hcc (ij) : MemLp (cc ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
    have hd : ContDiff ℝ ∞ (cc ij) :=
      (hh.1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
    exact hd.continuous.memLp_top_of_hasCompactSupport
      (hh.2.1.fderiv_apply ℝ (0, EuclideanSpace.single ij.2 1)) μ
  let C := ‖scalarLpMultiplier hc₀‖ + ‖scalarLpMultiplier hc₁‖ +
    ∑ ij, (‖scalarLpMultiplier (haa ij)‖ + ‖scalarLpMultiplier (hbb ij)‖ +
      ‖scalarLpMultiplier (hcc ij)‖)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro W S D
  obtain ⟨Sχ, hSχ, hn⟩ := localized_source_lp_bound hc₀ hc₁ haa hbb hcc S W
    (fun ij => D ij.1) (fun ij => D ij.2)
  have hformula : Sχ =ᵐ[μ] fun p => χ p * S p + ρ p * fderiv ℝ χ p (1, 0) * W p -
      ∑ i, ∑ j, (A i j p * fderiv ℝ χ p (0, EuclideanSpace.single j 1) * D i p +
        A i j p * fderiv ℝ χ p (0, EuclideanSpace.single i 1) * D j p +
        fderiv ℝ (fun q => A i j q * fderiv ℝ χ q (0, EuclideanSpace.single i 1))
          p (0, EuclideanSpace.single j 1) * W p) := by
    simpa only [Fintype.sum_prod_type, c₁, aa, bb, cc] using hSχ
  refine ⟨Sχ, hformula, ?_, ?_⟩
  · filter_upwards [hSχ] with p hp
    intro hnot
    have hnχ : p ∉ tsupport χ := fun hh => hnot (hχK hh).2
    have hc₁zero : c₁ p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport ρ (1, 0) hh))
    have haazero (ij) : aa ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.2 1) hh))
    have hbbzero (ij) : bb ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.1 1) hh))
    have hcczero (ij) : cc ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
        (tsupport_fderiv_apply_subset ℝ (0, EuclideanSpace.single ij.2 1) hh)))
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, hc₁zero]
    simp only [haazero, hbbzero, hcczero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    have hsum0 : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hSB : ‖S‖ ≤ B := by dsimp [B]; linarith [norm_nonneg W]
    have hWB : ‖W‖ ≤ B := by dsimp [B]; linarith [norm_nonneg S]
    have hDB (i) : ‖D i‖ ≤ B := by
      have hh : ‖D i‖ ≤ ∑ j, ‖D j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      exact hh.trans (by dsimp [B]; linarith [norm_nonneg S, norm_nonneg W])
    calc
      _ ≤ ‖scalarLpMultiplier hc₀‖ * ‖S‖ + ‖scalarLpMultiplier hc₁‖ * ‖W‖ +
          ∑ ij, (‖scalarLpMultiplier (haa ij)‖ * ‖D ij.1‖ +
            ‖scalarLpMultiplier (hbb ij)‖ * ‖D ij.2‖ +
            ‖scalarLpMultiplier (hcc ij)‖ * ‖W‖) := hn
      _ ≤ ‖scalarLpMultiplier hc₀‖ * B + ‖scalarLpMultiplier hc₁‖ * B +
          ∑ ij, (‖scalarLpMultiplier (haa ij)‖ * B +
            ‖scalarLpMultiplier (hbb ij)‖ * B + ‖scalarLpMultiplier (hcc ij)‖ * B) := by
        apply add_le_add
        · exact add_le_add (mul_le_mul_of_nonneg_left hSB (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hWB (norm_nonneg _))
        · apply Finset.sum_le_sum
          intro ij _
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (hDB ij.1) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hDB ij.2) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hWB (norm_nonneg _))
      _ = C * B := by
        dsimp only [C]
        rw [add_mul, add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun ij _ => by ring

omit [FiniteDimensional ℝ E] in
private lemma exists_localized_chart_packet
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {O K : Set Eucl} (hO : IsOpen O)
    {J : Set ℝ} (hJ : IsOpen J) {ρ χ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (J ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (J ×ˢ O))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ J ×ˢ O) (hχK : tsupport χ ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W S : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ O →
        (∫ p, ρ p * W p * fderiv ℝ φ p (1, 0) ∂ν.prod (volume.restrict O)) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂ν.prod (volume.restrict O)) - ∫ p, S p * φ p ∂ν.prod (volume.restrict O)) →
      ∃ Wχ Sχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
      ∃ Dχ : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)),
        (Wχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * W p) ∧
        (∀ i, Dχ i =ᵐ[ν.prod (volume.restrict O)] fun p =>
          χ p * D i p + fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) ∧
        (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
          (fun y => Dχ i (t, y)) (fun y => Wχ (t, y)) O) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Wχ p = 0) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Sχ p = 0) ∧
        (∀ i, ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Dχ i p = 0) ∧
        ‖Wχ‖ + (∑ i, ‖Dχ i‖) + ‖Sχ‖ ≤ C * (‖S‖ + ‖W‖ + ∑ i, ‖D i‖) ∧
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ J ×ˢ O →
          (∫ p, ρ p * Wχ p * fderiv ℝ φ p (1, 0) ∂ν.prod (volume.restrict O)) =
            (∑ i, ∑ j, ∫ p, A i j p * Dχ i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν.prod (volume.restrict O)) -
            ∫ p, Sχ p * φ p ∂ν.prod (volume.restrict O) := by
  classical
  let μ := ν.prod (volume.restrict O)
  obtain ⟨Cs, hCs, hsource⟩ := exists_localized_weighted_source
    (ν := ν) (O := O) (hJ.prod hO) A hρ hA hχ hχc hχΩ hχK
  let C₀ := (eLpNorm χ ∞ μ).toReal
  let C₁ := fun i => (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ).toReal
  let Cd := C₀ + ∑ i, (C₀ + C₁ i)
  have hCd : 0 ≤ Cd := by positivity
  refine ⟨Cd + Cs, add_nonneg hCd hCs, ?_⟩
  intro W S D hD hweak
  obtain ⟨Wχ, Dχ, hWχ, hDχ, hDweak, hWsupport, hDsupport, hWn, hDn⟩ :=
    localized_spatial_derivatives hO hχ hχc hχK W D hD
  obtain ⟨Sχ, hSχ, hSsupport, hSn⟩ := hsource W S D
  refine ⟨Wχ, Sχ, Dχ, hWχ, hDχ, hDweak, hWsupport, hSsupport, hDsupport, ?_, ?_⟩
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    have hsum0 : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hWB : ‖W‖ ≤ B := by dsimp [B]; linarith [norm_nonneg S]
    have hDB (i) : ‖D i‖ ≤ B := by
      have hh : ‖D i‖ ≤ ∑ j, ‖D j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      exact hh.trans (by dsimp [B]; linarith [norm_nonneg S, norm_nonneg W])
    have hDn' (i) : ‖Dχ i‖ ≤ (C₀ + C₁ i) * B :=
      (hDn i).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hDB i) ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_left hWB ENNReal.toReal_nonneg)).trans_eq (add_mul _ _ _).symm)
    have hDsum : ∑ i, ‖Dχ i‖ ≤ (∑ i, (C₀ + C₁ i)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hDn' i
    have hWn' : ‖Wχ‖ ≤ C₀ * B :=
      hWn.trans (mul_le_mul_of_nonneg_left hWB ENNReal.toReal_nonneg)
    change _ ≤ (Cd + Cs) * B
    have hh := add_le_add (add_le_add hWn' hDsum) hSn
    dsimp only [Cd]
    nlinarith only [hh]
  · intro φ hφ hφc hφs
    have hspace (ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
        (ψ : ℝ × Eucl → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
        (hψs : tsupport ψ ⊆ J ×ˢ O) :
        (∫ p, W p * fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂μ) =
          -∫ p, D ij.2 p * ψ p ∂μ :=
      integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
        ((Lp.memLp W).locallyIntegrable (by norm_num))
        ((Lp.memLp (D ij.2)).locallyIntegrable (by norm_num)) ij.2 (hD ij.2)
        ψ (hψ.of_le (by simp)) hψc (hψs.trans (prod_mono (subset_univ _) Subset.rfl))
    have hbase (ψ : ℝ × Eucl → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
        (hψs : tsupport ψ ⊆ J ×ˢ O) :
        (∫ p, ρ p * W p * fderiv ℝ ψ p (1, 0) ∂μ) =
          (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            ∫ p, A ij.1 ij.2 p * D ij.1 p *
              fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂μ) - ∫ p, S p * ψ p ∂μ := by
      simpa only [Fintype.sum_prod_type] using hweak ψ hψ hψc hψs
    have hh := localized_divergence_equation (hJ.prod hO) (1, 0)
      (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
        (0, EuclideanSpace.single ij.1 1))
      (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
        (0, EuclideanSpace.single ij.2 1))
      ((Lp.memLp W).locallyIntegrable (by norm_num))
      ((Lp.memLp S).locallyIntegrable (by norm_num))
      (fun ij => (Lp.memLp (D ij.1)).locallyIntegrable (by norm_num))
      (fun ij => (Lp.memLp (D ij.2)).locallyIntegrable (by norm_num))
      hρ (fun ij => hA ij.1 ij.2) hχ hspace hbase hφ hφc hφs
    simp only [Fintype.sum_prod_type] at hh
    have hmass : (∫ p, ρ p * Wχ p * fderiv ℝ φ p (1, 0) ∂μ) =
        ∫ p, ρ p * (χ p * W p) * fderiv ℝ φ p (1, 0) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hWχ] with p hp
      rw [hp]
    have hflux (i j) : (∫ p, A i j p * Dχ i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
        ∫ p, A i j p * (χ p * D i p +
          fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hDχ i] with p hp
      rw [hp]
    have hsourceEq := integral_congr_ae (hSχ.mono fun p hp => congrArg (· * φ p) hp)
    rw [hmass, hsourceEq]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hflux i j
    rw [hsum]
    exact hh

private lemma localized_chart_hessian
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {T : RealTimeInterval}
    (hg : MetricFamilySmoothOn T g) {a b c d r : ℝ}
    (hab : a < b) (har : a < r) (hrb : r ≤ b)
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hKT : Icc a b ⊆ T.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O K O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {χ : ℝ × Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ioo a b ×ˢ O) (hχK : tsupport χ ⊆ univ ×ˢ K)
    (hχzero : ∀ p ∈ Icc a r ×ˢ O, χ p = 0)
    (hχone : ∀ p ∈ Icc c d ×ˢ O₀, χ p = 1 ∧ fderiv ℝ χ p = 0)
    (hρ : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2)
      (Ioo a b ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) (Ioo a b ×ˢ O))
    (hρb : MemLp (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hrinv : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hSc : MemLp (fun p : ℝ × Eucl =>
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hAb : ∀ i j, MemLp (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let ν₀ := volume.restrict (Icc c d)
    let μ₀ := ν₀.prod (volume.restrict O₀)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (W S : Lp ℝ 2 μ)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
          N * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ∧
        ∀ i j, ∀ᵐ t ∂ν₀, DeGiorgi.HasWeakPartialDeriv j
          (fun y => Hess i j (t, y)) (fun y => D i (t, y)) O₀ := by
  classical
  intro ν μ ν₀ μ₀
  obtain ⟨Cl, hCl, hlocal⟩ := exists_localized_chart_packet (ν := ν) hO isOpen_Ioo
    (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2) hρ hA hχ hχc hχΩ hχK
  obtain ⟨Cv, Cf, hCv, hCf, hlift⟩ := exists_native_of_supported_chart_equation
    g₀ g hab har hrb hb α hO hOc hOs hK hKO hρb hrinv hSc hAb
  obtain ⟨Nh, hNh, hsecond⟩ := scalarWeakBoundaryInteriorRegularity
    g₀ hg hab hKT hb hpde α hO hOc hOs hac hcd hdb hO₀ hO₀O
  let n := (Fintype.card (Fin (Module.finrank ℝ E)) + 1 : ℝ)
  let N := Nh * (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 * (2 * n)
  have hn : 0 ≤ n := by positivity
  have hNh0 : 0 ≤ Nh := zero_le_one.trans hNh
  refine ⟨N, by positivity, ?_⟩
  intro W S D hD hweak
  obtain ⟨Wχ, Sχ, Dχ, hWχ, hDχ, hDweak, hWs, hSs, hDs, hnorm, heq⟩ :=
    hlocal W S D hD hweak
  have hle : (volume.restrict (Icc a r)).prod (volume.restrict O) ≤ μ :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) le_rfl
  have hzero : Wχ =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0 := by
    filter_upwards [ae_mono hle hWχ,
      (Measure.ae_prod_iff_ae_ae ((isClosed_Icc.measurableSet.prod hO.measurableSet))).2
        (by filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with t ht
            filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
            exact ⟨ht, hy⟩)] with p hp hpΩ
    change Wχ p = 0
    rw [hp, hχzero p hpΩ, zero_mul]
  obtain ⟨V, F, hVn, hFn, _hV, hDV, hboundary⟩ :=
    hlift Wχ Sχ Dχ hDweak hWs hSs hDs hzero heq
  have hw := fun ψ hψ hψc η hη hηb => hboundary ψ hψ hψc η hη hηb
  have hw₀ : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
      (hψc : HasCompactSupport ψ),
      let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let pt := projIcc a b hab.le
      let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x
        ∂riemannianVolumeMeasure I M (g (pt t))
      let Qψ := fun t => (∫ x, F t x * ψ x
        ∂riemannianVolumeMeasure I M (g (pt t))) - scalarMetricFamilyEnergy g₀ g hb (pt t)
          (V t) z - ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x
            ∂riemannianVolumeMeasure I M (g (pt t))
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
        Integrable (fun t => deriv η t * Pψ t + η t * Qψ t) ν ∧
        (∫ t, deriv η t * Pψ t + η t * Qψ t ∂ν) = -η a *
          ∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) x * ψ x
            ∂riemannianVolumeMeasure I M (g a) := by
    intro ψ hψ hψc z pt Pψ Qψ η hη hηb
    have hz : (∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) x * ψ x
        ∂riemannianVolumeMeasure I M (g a)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [(metric_volume_absolutelyContinuous g₀ (g a) (hb a ⟨le_rfl, hab.le⟩)).ae_eq
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := riemannianVolumeMeasure I M g₀))] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    rw [hz, mul_zero]
    exact hw ψ hψ hψc η hη hηb
  obtain ⟨Hess, Dt, hbound, hHess, _⟩ := hsecond 0 F V hw₀
  refine ⟨Hess, ?_, ?_⟩
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    let Bχ := ‖Wχ‖ + (∑ i, ‖Dχ i‖) + ‖Sχ‖
    have hB0 : 0 ≤ B := by positivity
    have hBχ0 : 0 ≤ Bχ := by positivity
    have hv : ‖V‖ ≤ Cv * Bχ := hVn.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Sχ)) hCv)
    have hf : ‖F‖ ≤ Cf * Bχ := hFn.trans (mul_le_mul_of_nonneg_left
      (by dsimp only [Bχ]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
        norm_nonneg (Dχ i))]) hCf)
    have hv2 := pow_le_pow_left₀ (norm_nonneg V) hv 2
    have hf2 := pow_le_pow_left₀ (norm_nonneg F) hf 2
    have hχ2 := pow_le_pow_left₀ hBχ0 hnorm 2
    have hsq := square_sum_with_scalar_le (‖S‖ + ‖W‖) (fun i => ‖D i‖)
    have hB2 : B ^ 2 ≤ (2 * n) * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := by
      have hsquares : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hscalar : (‖S‖ + ‖W‖) ^ 2 ≤ 2 * (‖S‖ ^ 2 + ‖W‖ ^ 2) := by
        nlinarith [sq_nonneg (‖S‖ - ‖W‖)]
      have htmp := mul_le_mul_of_nonneg_left hscalar hn
      dsimp only [B, n] at *
      nlinarith only [hsq, htmp, mul_nonneg hn hsquares]
    have hVF : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤ (Cv ^ 2 + Cf ^ 2) * Bχ ^ 2 := by
      nlinarith only [hv2, hf2]
    have hVF' := hVF.trans (mul_le_mul_of_nonneg_left hχ2 (by positivity))
    have hVF'' : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤
        (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 * (2 * n) *
          (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := hVF'.trans (by
      have hh := mul_le_mul_of_nonneg_left hB2
        (show 0 ≤ (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 by positivity)
      dsimp only [B] at hh
      nlinarith only [hh])
    have hh := mul_le_mul_of_nonneg_left hVF'' hNh0
    dsimp only [N]
    nlinarith only [hbound, hh, sq_nonneg ‖Dt‖]
  · intro i j
    have ht : ν₀ ≤ ν := Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl
    have hx : volume.restrict O₀ ≤ volume.restrict O :=
      Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
    have huncurry := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (scalarChartPartial g₀ α hO hOc hOs i) V
    filter_upwards [hHess i j, ae_mono ht huncurry, ae_mono ht (hDV i),
      ae_mono ht (Measure.ae_ae_of_ae_prod (hDχ i)), ae_restrict_mem isClosed_Icc.measurableSet]
      with t hh hu hv hd htc
    have he : (fun y =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)) (t, y))
        =ᵐ[volume.restrict O₀] fun y => D i (t, y) := by
      filter_upwards [ae_mono hx hu, ae_mono hx hv, ae_mono hx hd,
        ae_restrict_mem hO₀.measurableSet] with y hyu hyv hyd hy
      rw [hyu, hyv, hyd, (hχone (t, y) ⟨htc, hy⟩).1,
        (hχone (t, y) ⟨htc, hy⟩).2]
      simp
    exact hh.congr_ae he EventuallyEq.rfl
private lemma compact_smooth_cutoff_flat
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {K Ω : Set Z} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ χ : Z → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0 := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨U, hU, hKU, hUV, _⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure hUV
  have hs : tsupport χ = closure V := by rw [tsupport, hχs]
  refine ⟨χ, hχ, ?_, hs ▸ hVΩ, ?_⟩
  · change IsCompact (tsupport χ)
    rwa [hs]
  intro z hz
  have he : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hU.mem_nhds (hKU hz)] with y hy
    exact (hχone y).mp (subset_closure hy)
  exact ⟨he.self_of_nhds, by simpa only [fderiv_fun_const, Pi.zero_apply] using he.fderiv_eq⟩

omit [FiniteDimensional ℝ E] in
private lemma spacetime_interior_cutoff {a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hO₀c : IsCompact (closure O₀))
    (hO₀O : closure O₀ ⊆ O) :
    ∃ r : ℝ, a < r ∧ r ≤ b ∧
    ∃ K : Set Eucl, IsCompact K ∧ K ⊆ O ∧
    ∃ χ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ×ˢ O ∧ tsupport χ ⊆ univ ×ˢ K ∧
      (∀ p ∈ Icc a r ×ˢ O, χ p = 0) ∧
      ∀ p ∈ Icc c d ×ˢ O₀, χ p = 1 ∧ fderiv ℝ χ p = 0 := by
  let r := (a + c) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrc : r < c := by dsimp [r]; linarith
  obtain ⟨χ, hχ, hχc, hχs, hχone⟩ := compact_smooth_cutoff_flat
    (isCompact_Icc.prod hO₀c) (isOpen_Ioo.prod hO)
    (prod_mono (show Icc c d ⊆ Ioo r b from fun t ht => ⟨hrc.trans_le ht.1,
      ht.2.trans_lt hdb⟩) hO₀O)
  let K := Prod.snd '' tsupport χ
  refine ⟨r, har, (hrc.trans (hcd.trans hdb)).le, K,
    hχc.isCompact.image continuous_snd, ?_, χ, hχ, hχc, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨p, hp, rfl⟩
    exact (hχs hp).2
  · exact hχs.trans (prod_mono (Ioo_subset_Ioo har.le le_rfl) Subset.rfl)
  · intro p hp
    exact ⟨mem_univ _, ⟨p, hp, rfl⟩⟩
  · intro p hp
    exact image_eq_zero_of_notMem_tsupport (fun hm =>
      (not_lt_of_ge hp.1.2) (hχs hm).1.1)
  · intro p hp
    exact hχone p ⟨hp.1, subset_closure hp.2⟩
private lemma weighted_equation_of_normalized_time
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ] {Ω : Set Z} (hΩ : IsOpen Ω)
    {ρ : Z → ℝ} (A : ι → Z → ℝ) (w : Z) (e : ι → Z)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω)
    (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (A i) Ω)
    (hρne : ∀ᵐ p ∂μ, ρ p ≠ 0)
    (U Dt Hsrc F : Lp ℝ 2 μ) (V H : ι → Lp ℝ 2 μ)
    (hDt : Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
      (∑ i, (A i p * H i p + fderiv ℝ (A i) p (e i) * V i p)) + Hsrc p)
    (hF : F =ᵐ[μ] fun p => ρ p * Hsrc p + fderiv ℝ ρ p w * U p)
    (htime : ∀ φ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ p, U p * fderiv ℝ φ p w ∂μ) = -∫ p, Dt p * φ p ∂μ)
    (hspace : ∀ i (φ : Z → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ p, V i p * fderiv ℝ φ p (e i) ∂μ) =
        -∫ p, H i p * φ p ∂μ) :
    ∀ φ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p w ∂μ) =
        (∑ i, ∫ p, A i p * V i p * fderiv ℝ φ p (e i) ∂μ) - ∫ p, F p * φ p ∂μ := by
  classical
  intro φ hφ hφc hφs
  let T := fun i p => (A i p * H i p + fderiv ℝ (A i) p (e i) * V i p) * φ p
  have hT (i) : Integrable (T i) μ := by
    have h₁ := integrable_local_coefficient_test hΩ
      ((Lp.memLp (H i)).locallyIntegrable (by norm_num)) (hA i).continuousOn
      hφ.continuous hφc hφs
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (A i) p (e i)) Ω :=
      ((hA i).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    have h₂ := integrable_local_coefficient_test hΩ
      ((Lp.memLp (V i)).locallyIntegrable (by norm_num)) hd.continuousOn
      hφ.continuous hφc hφs
    convert h₁.add h₂ using 1
    ext p
    simp only [T, add_mul, Pi.add_apply]
  have hFI : Integrable (fun p => F p * φ p) μ :=
    LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ((Lp.memLp F).locallyIntegrable (by norm_num))
      hφ.continuous hφc
  have htw := integral_weak_product_deriv hΩ w
    ((Lp.memLp U).locallyIntegrable (by norm_num))
    ((Lp.memLp Dt).locallyIntegrable (by norm_num)) hρ htime hφ hφc hφs
  have hflux (i) := integral_weak_product_deriv hΩ (e i)
    ((Lp.memLp (V i)).locallyIntegrable (by norm_num))
    ((Lp.memLp (H i)).locallyIntegrable (by norm_num)) (hA i) (hspace i) hφ hφc hφs
  have hpoint : (fun p => (ρ p * Dt p + fderiv ℝ ρ p w * U p) * φ p) =ᵐ[μ]
      fun p => (∑ i, T i p) + F p * φ p := by
    filter_upwards [hDt, hF, hρne] with p ht hf hn
    rw [ht, hf]
    simp only [T, ← Finset.sum_mul]
    field_simp
    ring
  have hsum := integral_finsetSum Finset.univ (fun i _ => hT i)
  have hsumI : Integrable (fun p => ∑ i, T i p) μ := integrable_finsetSum _ (fun i _ => hT i)
  rw [integral_congr_ae hpoint, integral_add hsumI hFI, hsum] at htw
  have hfluxsum : (∑ i, ∫ p, A i p * V i p * fderiv ℝ φ p (e i) ∂μ) =
      -(∑ i, ∫ p, T i p ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hflux i
  rw [hfluxsum]
  linarith only [htw]
omit [FiniteDimensional ℝ E] in
private lemma smaller_weak_partial {μ ν : Measure ℝ} (ht : ν ≤ μ)
    {O O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hsub : O₀ ⊆ O)
    (u v : Lp ℝ 2 (μ.prod (volume.restrict O))) (i : Fin (Module.finrank ℝ E))
    (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => v (t, y)) (fun y => u (t, y)) O) :
    let h := Measure.prod_mono ht (Measure.restrict_mono hsub le_rfl)
    ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => smallerLp h v (t, y)) (fun y => smallerLp h u (t, y)) O₀ := by
  intro h
  filter_upwards [ae_mono ht hw, Measure.ae_ae_of_ae_prod (smallerLp_coeFn h u),
    Measure.ae_ae_of_ae_prod (smallerLp_coeFn h v)] with t hw hu hv
  exact (DeGiorgi.HasWeakPartialDeriv.restrict hO₀ hsub hw).congr_ae
    (EventuallyEq.symm hu) (EventuallyEq.symm hv)

omit [FiniteDimensional ℝ E] in
private lemma normalized_coefficients_smooth
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {ρ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hne : ∀ p ∈ Ω, ρ p ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p => (ρ p)⁻¹ * A i j p) Ω) ∧
      ∀ i, ContDiffOn ℝ ∞ (fun p => (ρ p)⁻¹ *
        ∑ j, fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)) Ω := by
  refine ⟨fun i j => (hρ.inv hne).mul (hA i j), ?_⟩
  intro i
  apply (hρ.inv hne).mul
  apply ContDiffOn.sum
  intro j _
  apply (coefficient_direction_smooth hΩ (hA i j) (0, EuclideanSpace.single j 1)).congr
  intro p hp
  exact fderiv_spatial_eq_joint hΩ (hA i j) hp _

open DifferentialGeometry.Geometry.Connection

private def nativeMetricFamily (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M) : MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := g
  connection t := leviCivitaConnectionOfMetric (g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (g t)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma native_chart_coefficients {T : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn T g) (α : M) :
    let Ω := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
    IsOpen Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) Ω ∧
      (∀ i j, ContDiffOn ℝ ∞
        (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) Ω) ∧
      ∀ p ∈ Ω, densityOnEuclid (g p.1) α p.2 ≠ 0 := by
  intro Ω
  refine ⟨T.regular_isOpen.prod (chartTargetEuclid_isOpen α),
    densityOnEuclid_family_contDiffOn (G := nativeMetricFamily T g) hg Subset.rfl α, ?_, ?_⟩
  · intro i j
    apply weightedInvGramOnEuclid_family_contDiffOn
      (G := nativeMetricFamily T g) hg Subset.rfl α _ i j
    simp only [Chart.chartTargetEuclid, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact Subset.rfl
  · intro p hp
    exact (densityOnEuclid_pos (g p.1) α hp.2).ne'

omit [SigmaCompactSpace M] in
private lemma native_chart_scalar_bound {T : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn T g)
    {a b : ℝ} (hKT : Icc a b ⊆ T.regular)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (fun p : ℝ × Eucl => Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have ht := (traceTimeDerivMetric_comp_chartInverse_continuousOn
    (G := nativeMetricFamily T g) hg hKT α).mono (prod_mono Subset.rfl hOs)
  have hcont : ContinuousOn (fun p : ℝ × Eucl => Chart.chartPushedRaw I α
      (metricScalarAt (g p.1)) p.2) (Icc a b ×ˢ closure O) := by
    apply (ht.const_mul (-1 / 2)).congr
    intro p hp
    simp only [Chart.chartPushedRaw, hOs hp.2, ↓reduceIte]
    change metricScalarAt (g p.1) _ = (-1 / 2) * traceTimeDerivMetric (I := I) g p.1 _
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde p.1 hp.1)]
    ring
  exact compact_product_coefficient_bound hO hOc hcont

private lemma hessian_jet_derivative {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet (m + 1) μ Ω u J)
    (hH : ∀ w, w.length ≤ m → ∀ i j,
      HasProductWeakDerivative μ Ω (Hess w i j) (J (some i :: w)) (some j))
    (w : List (JetDirection n)) (hw : w.length < m) (d : JetDirection n) (i j : Fin n) :
    HasProductWeakDerivative μ Ω (Hess (d :: w) i j) (Hess w i j) d := by
  have hswap : J (d :: some i :: w) = J (some i :: d :: w) :=
    product_weak_jet_perm hΩ hμΩ hJ (List.Perm.swap _ _ _)
      (by simp only [List.length_cons]; omega)
  have hd := hJ.2 (some i :: w) (by simp only [List.length_cons]; omega) d
  rw [hswap] at hd
  exact product_weak_derivative_comm hd (hH w hw.le i j)
    (hH (d :: w) (by simp only [List.length_cons]; omega) i j)

private lemma product_weak_derivative_add {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {u v u' v' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {d : JetDirection n}
    (h : HasProductWeakDerivative μ Ω v u d)
    (h' : HasProductWeakDerivative μ Ω v' u' d) :
    HasProductWeakDerivative μ Ω (fun p => v p + v' p) (fun p => u p + u' p) d := by
  intro φ hφ hφc hφs
  obtain ⟨hi, hj, he⟩ := h φ hφ hφc hφs
  obtain ⟨hi', hj', he'⟩ := h' φ hφ hφc hφs
  refine ⟨?_, ?_, ?_⟩
  · convert hi.add hi' using 1
    ext p
    simp only [Pi.add_apply, add_mul]
  · convert hj.add hj' using 1
    ext p
    simp only [Pi.add_apply, add_mul]
  · simp only [add_mul, integral_add hi hi', integral_add hj hj', he, he', neg_add]

private lemma product_weak_derivative_zero {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (d : JetDirection n) :
    HasProductWeakDerivative μ Ω (fun _ => 0) (fun _ => 0) d := by
  intro φ _ _ _
  simp only [zero_mul, integral_zero, neg_zero]
  exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, trivial⟩

private lemma product_weak_derivative_sum {n : ℕ} {ι : Type*}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) (u v : ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (d : JetDirection n)
    (h : ∀ i ∈ s, HasProductWeakDerivative μ Ω (v i) (u i) d) :
    HasProductWeakDerivative μ Ω (fun p => ∑ i ∈ s, v i p) (fun p => ∑ i ∈ s, u i p) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using product_weak_derivative_zero μ Ω d
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        product_weak_derivative_add (h i (Finset.mem_insert_self _ _))
          (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))


private lemma jetSubword_length_le {n : ℕ} (w : List (JetDirection n))
    (s : Finset (Fin w.length)) : (jetSubword w s).length ≤ w.length := by
  simpa only [jetSubword, List.length_map, List.length_finRange] using
    List.length_filter_le (fun i : Fin w.length => i ∈ s) (List.finRange w.length)

private lemma jetSubword_empty {n : ℕ} (w : List (JetDirection n)) :
    jetSubword w ∅ = [] := by simp [jetSubword]

private lemma jetSubword_univ {n : ℕ} (w : List (JetDirection n)) :
    jetSubword w Finset.univ = w := by
  simp only [jetSubword, Finset.mem_univ, decide_true, List.filter_true]
  simpa only [List.finRange, List.map_ofFn, Function.comp_def] using List.ofFn_get w

private lemma jetSubword_cons {n : ℕ} (d : JetDirection n) (w : List (JetDirection n))
    (s : Finset (Fin (d :: w).length)) :
    jetSubword (d :: w) s =
      if (0 : Fin (w.length + 1)) ∈ s then
        d :: jetSubword w (Finset.univ.filter (fun i => i.succ ∈ s))
      else jetSubword w (Finset.univ.filter (fun i => i.succ ∈ s)) := by
  classical
  by_cases hs : (0 : Fin (w.length + 1)) ∈ s <;>
    simp [jetSubword, List.finRange_succ, List.filter_map, hs, List.map_map, Function.comp_def]


/- Exact frozen #704 normalization and finite-flux estimate. -/
private lemma divergence_norm_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {ι : Type*} [Fintype ι]
    (A B : ι → ι → Y → ℝ) (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (hB : ∀ i j, MemLp (B i j) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ι → Lp ℝ 2 μ) (H : ι → ι → Lp ℝ 2 μ)
      (G : Lp ℝ 2 μ),
      (G =ᵐ[μ] fun p => ∑ i, ∑ j, (A i j p * H i j p + B i j p * V i p)) →
      ‖G‖^2 ≤ C * ((∑ i, ∑ j, ‖H i j‖^2) + ∑ i, ‖V i‖^2) := by
  let MA := fun i j => scalarLpMultiplier (hA i j)
  let MB := fun i j => scalarLpMultiplier (hB i j)
  let C0 := ∑ i, ∑ j, (‖MA i j‖ + ‖MB i j‖)
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C0^2, sq_nonneg C0, ?_⟩
  intro V H G hG
  let T := (∑ i, ∑ j, ‖H i j‖^2) + ∑ i, ‖V i‖^2
  have hTH : 0 ≤ ∑ i, ∑ j, ‖H i j‖^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hTV : 0 ≤ ∑ i, ‖V i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT : 0 ≤ T := add_nonneg hTH hTV
  have hHn (i j : ι) : ‖H i j‖ ≤ Real.sqrt T := by
    apply (Real.le_sqrt (norm_nonneg _) hT).mpr
    exact ((Finset.single_le_sum (fun k _ => sq_nonneg ‖H i k‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖H k l‖)
        (Finset.mem_univ i))).trans (le_add_of_nonneg_right hTV)
  have hVn (i : ι) : ‖V i‖ ≤ Real.sqrt T := by
    apply (Real.le_sqrt (norm_nonneg _) hT).mpr
    exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖V k‖) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hTH)
  have hterm (i j : ι) : MA i j (H i j) + MB i j (V i) =ᵐ[μ]
      fun p => A i j p * H i j p + B i j p * V i p := by
    filter_upwards [Lp.coeFn_add (MA i j (H i j)) (MB i j (V i)),
      scalarLpMultiplier_coeFn (hA i j) (H i j),
      scalarLpMultiplier_coeFn (hB i j) (V i)] with p hp hpa hpb
    exact hp.trans (congrArg₂ (fun x y : ℝ => x + y) hpa hpb)
  have heq : G = ∑ i, ∑ j, (MA i j (H i j) + MB i j (V i)) := by
    apply Lp.ext
    filter_upwards [hG, Lp.coeFn_finsetSum Finset.univ
      (fun i => ∑ j, (MA i j (H i j) + MB i j (V i))),
      ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum Finset.univ
        (fun j => MA i j (H i j) + MB i j (V i))),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hterm i))] with p hp hsum hi hij
    simp only [Finset.sum_apply] at hsum hi
    rw [hp, hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hi i]
    exact Finset.sum_congr rfl fun j _ => (hij i j).symm
  have hn : ‖G‖ ≤ C0 * Real.sqrt T := by
    rw [heq]
    calc
      _ ≤ ∑ i, ∑ j, ‖MA i j (H i j) + MB i j (V i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, (‖MA i j‖ + ‖MB i j‖) * Real.sqrt T := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply (norm_add_le _ _).trans
        calc
          _ ≤ ‖MA i j‖ * ‖H i j‖ + ‖MB i j‖ * ‖V i‖ :=
            add_le_add ((MA i j).le_opNorm _) ((MB i j).le_opNorm _)
          _ ≤ ‖MA i j‖ * Real.sqrt T + ‖MB i j‖ * Real.sqrt T :=
            add_le_add (mul_le_mul_of_nonneg_left (hHn i j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hVn i) (norm_nonneg _))
          _ = _ := (add_mul _ _ _).symm
      _ = C0 * Real.sqrt T := by simp only [C0, Finset.sum_mul]
  have hn2 := pow_le_pow_left₀ (norm_nonneg G) hn 2
  simpa only [mul_pow, Real.sq_sqrt hT] using hn2


omit [FiniteDimensional ℝ E] in
private lemma normalized_time_derivative {a b : ℝ} {O : Set Eucl} (hO : IsOpen O)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    {ρ : ℝ × Eucl → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo a b ×ˢ O))
    (hρne : ∀ p ∈ Ioo a b ×ˢ O, ρ p ≠ 0)
    (hρinv : MemLp (fun p => (ρ p)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (A i j) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hDA : ∀ i j, MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hAs : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), ContDiffOn ℝ ∞
      (fun x => A i j (t, x)) O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U f : Lp ℝ 2 μ)
      (V : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
    (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => V i (t, x)) O) →
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * V i p *
          fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
            ∫ p, f p * φ p ∂μ) →
    ∃ Dt : Lp ℝ 2 μ,
      ‖Dt‖^2 ≤ C * ((∑ i, ∑ j, ‖H i j‖^2) + (∑ i, ‖V i‖^2) + ‖f‖^2) ∧
      (Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
        (∑ i, ∑ j, (A i j p * H i j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V i p)) + f p) ∧
      ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ ∧
        Integrable (fun p => Dt p * φ p) μ ∧
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -∫ p, Dt p * φ p ∂μ := by
  intro μ
  let DA := fun i j (p : ℝ × Eucl) => fderiv ℝ (fun x => A i j (p.1, x)) p.2
    (EuclideanSpace.single j 1)
  have hdivnorm := divergence_norm_bound A DA hA hDA
  obtain ⟨Cg, hCg, hdivnorm⟩ := hdivnorm
  let Mρ := scalarLpMultiplier hρinv
  let C := 2 * ‖Mρ‖^2 * Cg + 2
  have hC : 0 ≤ C := add_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg ‖Mρ‖)) hCg) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro U f V H hH hweak
  have hdiv := exists_lp_divergence_of_weakPartials (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hO V H hA hDA hAs hH
  obtain ⟨G, hG, hGweak⟩ := hdiv
  let Dt := Mρ G + f
  have hDteq : Dt =ᵐ[μ] fun p => (ρ p)⁻¹ * G p + f p := by
    filter_upwards [Lp.coeFn_add (Mρ G) f, scalarLpMultiplier_coeFn hρinv G] with p hp hρp
    exact hp.trans (congrArg (fun z : ℝ => z + f p) hρp)
  refine ⟨Dt, ?_, ?_, ?_⟩
  · have hn : ‖Dt‖ ≤ ‖Mρ‖ * ‖G‖ + ‖f‖ :=
      (norm_add_le _ _).trans (add_le_add_left (Mρ.le_opNorm G) _)
    have hn2 := pow_le_pow_left₀ (norm_nonneg Dt) hn 2
    have hg2 := hdivnorm V H G hG
    have hscale := mul_le_mul_of_nonneg_left hg2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖Mρ‖))
    have hTH : 0 ≤ ∑ i, ∑ j, ‖H i j‖^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hTV : 0 ≤ ∑ i, ‖V i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have he := mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖Mρ‖)) hCg) (sq_nonneg ‖f‖)
    dsimp only [C]
    nlinarith only [hn2, hscale, he, hTH, hTV, sq_nonneg (‖Mρ‖ * ‖G‖ - ‖f‖)]
  · filter_upwards [hDteq, hG] with p hp hgp
    exact hp.trans (congrArg (fun z : ℝ => (ρ p)⁻¹ * z + f p) hgp)
  · intro φ hφ hφc hφs
    have hUloc := (Lp.memLp U).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hDtloc := (Lp.memLp Dt).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hGloc := (Lp.memLp G).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfloc := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hI := hUloc.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply (𝕜 := ℝ) (1, 0))
    have hJ := hDtloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
    refine ⟨hI, hJ, ?_⟩
    let ψ := fun p : ℝ × Eucl => φ p / ρ p
    have hsupp : tsupport ψ ⊆ tsupport φ := by
      simpa only [ψ, div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p)⁻¹))
    have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.contDiffOn.div hρ hρne).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hO) (hsupp.trans hφs)
    have hdivψ := hGweak ψ hψ hψc
      (hsupp.trans (hφs.trans (prod_mono (subset_univ _) Subset.rfl)))
    have hweakφ := hweak φ hφ hφc hφs
    have hGF := hGloc.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
    have hfI := hfloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
    have heq : (∫ p, Dt p * φ p ∂μ) =
        (∫ p, G p * ψ p ∂μ) + ∫ p, f p * φ p ∂μ := by
      calc
        _ = ∫ p, (G p * ψ p + f p * φ p) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hDteq] with p hp
          rw [hp]
          dsimp only [ψ]
          ring
        _ = _ := integral_add hGF hfI
    rw [heq]
    change (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -((∫ p, G p * ψ p ∂μ) + _)
    linarith only [hweakφ, hdivψ]



omit [FiniteDimensional ℝ E] in
private lemma weighted_time_packet {a b : ℝ} {O : Set Eucl} (hO : IsOpen O)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    {ρ : ℝ × Eucl → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo a b ×ˢ O))
    (hρne : ∀ p ∈ Ioo a b ×ˢ O, ρ p ≠ 0)
    (hρinv : MemLp (fun p => (ρ p)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hlog : MemLp (fun p => (ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (A i j) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hDA : ∀ i j, MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hAs : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), ContDiffOn ℝ ∞
      (fun x => A i j (t, x)) O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U S : Lp ℝ 2 μ)
      (V : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv j
        (fun x => H i j (t, x)) (fun x => V i (t, x)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * V i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ Dt : Lp ℝ 2 μ,
        ‖Dt‖ ^ 2 ≤ C * (‖U‖ ^ 2 + ‖S‖ ^ 2 + (∑ i, ‖V i‖ ^ 2) +
          ∑ i, ∑ j, ‖H i j‖ ^ 2) ∧
        HasProductWeakDerivative μ (Ioo a b ×ˢ O) Dt U none ∧
        (Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
          (∑ i, ∑ j, (A i j p * H i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V i p)) +
            (ρ p)⁻¹ * S p - ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p) := by
  intro μ
  obtain ⟨C₀, hC₀, htime⟩ := normalized_time_derivative hO A hρ hρne hρinv hA hDA hAs
  let Mi := scalarLpMultiplier hρinv
  let Ml := scalarLpMultiplier hlog
  let C := C₀ * (1 + 2 * ‖Mi‖ ^ 2 + 2 * ‖Ml‖ ^ 2)
  refine ⟨C, mul_nonneg hC₀ (by positivity), ?_⟩
  intro U S V H hH hweak
  let f := Mi S - Ml U
  have hf : f =ᵐ[μ] fun p => (ρ p)⁻¹ * S p -
      ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p := by
    filter_upwards [Lp.coeFn_sub (Mi S) (Ml U), scalarLpMultiplier_coeFn hρinv S,
      scalarLpMultiplier_coeFn hlog U] with p hp hi hl
    exact hp.trans (congrArg₂ (fun x y : ℝ => x - y) hi hl)
  have hnorm : ‖f‖ ^ 2 ≤ 2 * ‖Mi‖ ^ 2 * ‖S‖ ^ 2 + 2 * ‖Ml‖ ^ 2 * ‖U‖ ^ 2 := by
    have hn : ‖f‖ ≤ ‖Mi‖ * ‖S‖ + ‖Ml‖ * ‖U‖ :=
      (norm_sub_le _ _).trans (add_le_add (Mi.le_opNorm S) (Ml.le_opNorm U))
    have hsq := pow_le_pow_left₀ (norm_nonneg f) hn 2
    nlinarith only [hsq, sq_nonneg (‖Mi‖ * ‖S‖ - ‖Ml‖ * ‖U‖)]
  have hnormalized (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ O) :
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * V i p *
          fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
            ∫ p, f p * φ p ∂μ := by
    have hh := integral_fderiv_eq_of_weighted_identity (isOpen_Ioo.prod hO) (1, 0)
      ((Lp.memLp U).locallyIntegrable (by norm_num))
      ((Lp.memLp S).locallyIntegrable (by norm_num)) hρ hρne
      (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * V i p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ) hweak hφ hφc hφs
    refine hh.trans ?_
    congr 1
    exact integral_congr_ae (hf.symm.mono fun p hp => congrArg (· * φ p) hp)
  obtain ⟨Dt, hbound, hDt, hDtweak⟩ := htime U f V H hH hnormalized
  refine ⟨Dt, ?_, hDtweak, ?_⟩
  · let Z := ‖U‖ ^ 2 + ‖S‖ ^ 2 + (∑ i, ‖V i‖ ^ 2) + ∑ i, ∑ j, ‖H i j‖ ^ 2
    have hv : 0 ≤ ∑ i, ‖V i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh : 0 ≤ ∑ i, ∑ j, ‖H i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : ‖S‖ ^ 2 ≤ Z := by dsimp only [Z]; nlinarith only [hv, hh, sq_nonneg ‖U‖]
    have hu : ‖U‖ ^ 2 ≤ Z := by dsimp only [Z]; nlinarith only [hv, hh, sq_nonneg ‖S‖]
    have hvh : (∑ i, ∑ j, ‖H i j‖ ^ 2) + (∑ i, ‖V i‖ ^ 2) ≤ Z := by
      dsimp only [Z]; nlinarith only [sq_nonneg ‖U‖, sq_nonneg ‖S‖]
    have hfZ : ‖f‖ ^ 2 ≤ (2 * ‖Mi‖ ^ 2 + 2 * ‖Ml‖ ^ 2) * Z := by
      have ha := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ‖Mi‖ ^ 2)
      have hb := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * ‖Ml‖ ^ 2)
      nlinarith only [hnorm, ha, hb]
    apply hbound.trans
    dsimp only [C]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC₀
    nlinarith only [hvh, hfZ]
  · filter_upwards [hDt, hf] with p ht hfp
    rw [ht, hfp]
    ring


private def positionCons {k : ℕ} (b : Bool) (s : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  if b then insert 0 (s.map (Fin.succEmb k)) else s.map (Fin.succEmb k)

private def positionTail {k : ℕ} (s : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i.succ ∈ s)

private lemma positionCons_zero {k : ℕ} (b : Bool) (s : Finset (Fin k)) :
    (0 : Fin (k + 1)) ∈ positionCons b s ↔ b = true := by
  cases b <;> simp [positionCons, Finset.mem_map]

private lemma positionCons_succ {k : ℕ} (b : Bool) (s : Finset (Fin k)) (i : Fin k) :
    i.succ ∈ positionCons b s ↔ i ∈ s := by
  cases b <;> simp [positionCons, Finset.mem_map]

private lemma positionTail_cons {k : ℕ} (b : Bool) (s : Finset (Fin k)) :
    positionTail (positionCons b s) = s := by
  ext i
  simp only [positionTail, Finset.mem_filter, Finset.mem_univ, true_and, positionCons_succ]

private lemma positionTail_compl {k : ℕ} (s : Finset (Fin (k + 1))) :
    positionTail sᶜ = (positionTail s)ᶜ := by
  ext i
  simp [positionTail]

private def positionsEquiv (k : ℕ) : Bool × Finset (Fin k) ≃ Finset (Fin (k + 1)) where
  toFun q := positionCons q.1 q.2
  invFun s := (decide ((0 : Fin (k + 1)) ∈ s), positionTail s)
  left_inv q := by
    rcases q with ⟨b, s⟩
    simp only [positionTail_cons, positionCons_zero]
    cases b <;> rfl
  right_inv s := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [positionCons_zero, decide_eq_true_eq]
    · simp only [positionCons_succ, positionTail, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma jetSubword_positionCons {n : ℕ} (d : JetDirection n)
    (w : List (JetDirection n)) (b : Bool) (s : Finset (Fin w.length)) :
    jetSubword (d :: w) (positionCons b s) =
      if b then d :: jetSubword w s else jetSubword w s := by
  rw [jetSubword_cons]
  change (if (0 : Fin (w.length + 1)) ∈ positionCons b s then
    d :: jetSubword w (positionTail (positionCons b s)) else
    jetSubword w (positionTail (positionCons b s))) = _
  rw [positionTail_cons]
  simp only [positionCons_zero]

private lemma jetSubword_positionCons_compl {n : ℕ} (d : JetDirection n)
    (w : List (JetDirection n)) (b : Bool) (s : Finset (Fin w.length)) :
    jetSubword (d :: w) (positionCons b s)ᶜ =
      if b then jetSubword w sᶜ else d :: jetSubword w sᶜ := by
  rw [jetSubword_cons]
  change (if (0 : Fin (w.length + 1)) ∈ (positionCons b s)ᶜ then
    d :: jetSubword w (positionTail (positionCons b s)ᶜ) else
    jetSubword w (positionTail (positionCons b s)ᶜ)) = _
  rw [positionTail_compl, positionTail_cons]
  cases b <;> simp only [Finset.mem_compl, positionCons_zero, Bool.false_eq_true,
    not_false_eq_true, not_true_eq_false, ite_true, ite_false]

private def wordConvolution {n : ℕ} (F G : List (JetDirection n) → ℝ)
    (w : List (JetDirection n)) : ℝ :=
  ∑ s : Finset (Fin w.length), F (jetSubword w s) * G (jetSubword w sᶜ)

private lemma wordConvolution_cons {n : ℕ} (F G : List (JetDirection n) → ℝ)
    (d : JetDirection n) (w : List (JetDirection n)) :
    wordConvolution F G (d :: w) =
      wordConvolution (fun z => F (d :: z)) G w +
      wordConvolution F (fun z => G (d :: z)) w := by
  unfold wordConvolution
  calc
    _ = ∑ q : Bool × Finset (Fin w.length),
        F (jetSubword (d :: w) ((positionsEquiv w.length) q)) *
          G (jetSubword (d :: w) ((positionsEquiv w.length) q)ᶜ) :=
      ((positionsEquiv w.length).sum_comp
        (fun s => F (jetSubword (d :: w) s) * G (jetSubword (d :: w) sᶜ))).symm
    _ = _ := by
      simp only [positionsEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool,
        jetSubword_positionCons, jetSubword_positionCons_compl, Bool.false_eq_true,
        ite_true, ite_false]


private def productJetMul {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n)) : Lp ℝ 2 μ :=
  ∑ s : Finset (Fin w.length), scalarLpMultiplier (hf (jetSubword w s))
    (J (jetSubword w sᶜ))

private lemma productJetMul_coeFn {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n)) :
    productJetMul f hf J w =ᵐ[μ]
      fun p => wordConvolution (fun z => coefficientJet f z p) (fun z => J z p) w := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun s : Finset (Fin w.length) => scalarLpMultiplier (hf (jetSubword w s))
        (J (jetSubword w sᶜ))),
    ae_all_iff.mpr (fun s : Finset (Fin w.length) =>
      scalarLpMultiplier_coeFn (hf (jetSubword w s)) (J (jetSubword w sᶜ)))]
      with p hp hs
  change (∑ s : Finset (Fin w.length), scalarLpMultiplier (hf (jetSubword w s))
    (J (jetSubword w sᶜ))) p = _
  rw [hp]
  simp only [Finset.sum_apply, wordConvolution]
  exact Finset.sum_congr rfl fun s _ => hs s

private lemma product_weak_jet_mul {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ ∞ f Ω) (hfb : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet m μ Ω u J) :
    HasProductWeakJet m μ Ω (fun p => f p * u p) (productJetMul f hfb J) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [productJetMul_coeFn f hfb J [], hJ.1] with p hp hj
    simpa [wordConvolution, jetSubword, coefficientJet, hj] using hp
  · intro w hw d
    have hd (s : Finset (Fin w.length)) := product_weak_derivative_mul hΩ
      ((Lp.memLp (J (jetSubword w sᶜ))).locallyIntegrable (by norm_num))
      ((Lp.memLp (J (d :: jetSubword w sᶜ))).locallyIntegrable (by norm_num))
      (coefficient_jet_smooth hΩ hf (jetSubword w s))
      (hJ.2 (jetSubword w sᶜ) ((jetSubword_length_le w sᶜ).trans_lt hw) d)
    have hsum := product_weak_derivative_sum Finset.univ
      (fun s p => coefficientJet f (jetSubword w s) p * J (jetSubword w sᶜ) p)
      (fun s p => coefficientJet f (jetSubword w s) p * J (d :: jetSubword w sᶜ) p +
        coefficientJet f (d :: jetSubword w s) p * J (jetSubword w sᶜ) p) d
      (fun s _ => hd s)
    have hroot : (fun p => ∑ s : Finset (Fin w.length),
        coefficientJet f (jetSubword w s) p * J (jetSubword w sᶜ) p) =ᵐ[μ]
        productJetMul f hfb J w := (productJetMul_coeFn f hfb J w).symm
    have hderiv : (fun p => ∑ s : Finset (Fin w.length),
        (coefficientJet f (jetSubword w s) p * J (d :: jetSubword w sᶜ) p +
          coefficientJet f (d :: jetSubword w s) p * J (jetSubword w sᶜ) p)) =ᵐ[μ]
        productJetMul f hfb J (d :: w) := by
      filter_upwards [productJetMul_coeFn f hfb J (d :: w)] with p hp
      rw [hp, wordConvolution_cons]
      simp only [wordConvolution, Finset.sum_add_distrib, add_comm]
    exact product_weak_derivative_congr hsum hroot hderiv


private lemma productJetMul_norm_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (w : List (JetDirection n)) (hw : w.length ≤ m) :
    ‖productJetMul f hf J w‖ ^ 2 ≤
      (∑ s : Finset (Fin w.length), ‖scalarLpMultiplier (hf (jetSubword w s))‖) ^ 2 *
        productJetNormSq m J := by
  let Z := productJetNormSq m J
  have hZ : 0 ≤ Z := productJetNormSq_nonneg m J
  have hentry (s : Finset (Fin w.length)) : ‖J (jetSubword w sᶜ)‖ ≤ Real.sqrt Z := by
    apply (Real.le_sqrt (norm_nonneg _) hZ).mpr
    exact word_norm_sq_le_productJetNormSq J _ ((jetSubword_length_le w sᶜ).trans hw)
  have hnorm : ‖productJetMul f hf J w‖ ≤
      (∑ s : Finset (Fin w.length), ‖scalarLpMultiplier (hf (jetSubword w s))‖) *
        Real.sqrt Z := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ s : Finset (Fin w.length),
          ‖scalarLpMultiplier (hf (jetSubword w s))‖ * Real.sqrt Z := by
        apply Finset.sum_le_sum
        intro s _
        exact ((scalarLpMultiplier (hf (jetSubword w s))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hentry s) (norm_nonneg _))
      _ = _ := by rw [Finset.sum_mul]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simpa only [mul_pow, Real.sq_sqrt hZ] using hsquare

private lemma productJetMul_bound {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : List (JetDirection n) → Lp ℝ 2 μ,
      productJetNormSq m (productJetMul f hf J) ≤ C * productJetNormSq m J := by
  let c := fun w : List (JetDirection n) =>
    (∑ s : Finset (Fin w.length), ‖scalarLpMultiplier (hf (jetSubword w s))‖) ^ 2
  refine ⟨∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n, c (List.ofFn w),
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)), ?_⟩
  intro J
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n,
        c (List.ofFn w) * productJetNormSq m J := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro w _
      exact productJetMul_norm_bound f hf J _
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by simp only [Finset.sum_mul]

private lemma coefficient_jet_bounded_on_cylinder {n : ℕ} {a b : ℝ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : MeasurableSet O)
    (hOc : IsCompact (closure O))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hsub : Icc a b ×ˢ closure O ⊆ Ω)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (w : List (JetDirection n)) :
    MemLp (coefficientJet f w) ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have hc := (coefficient_jet_smooth hΩ hf w).continuousOn.mono hsub
  have hh := hc.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
    (measurableSet_Icc.prod hO) (prod_mono Subset.rfl subset_closure)
    (μ := (volume : Measure ℝ).prod volume)
  rwa [← Measure.prod_restrict] at hh

-- Frozen #736 finite multiplier estimate; exact reuse receipt in the author packet.
private lemma finite_coefficient_source
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    (a : ι → Z → ℝ) (ha : ∀ i, MemLp (a i) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ι → Lp ℝ 2 μ,
      ∃ S : Lp ℝ 2 μ, (S =ᵐ[μ] fun p => ∑ i, a i p * Y i p) ∧
        ‖S‖ ^ 2 ≤ C * ∑ i, ‖Y i‖ ^ 2 := by
  classical
  let c := fun i => ‖scalarLpMultiplier (ha i)‖
  refine ⟨∑ i, c i ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  intro Y
  let S := ∑ i, scalarLpMultiplier (ha i) (Y i)
  refine ⟨S, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => scalarLpMultiplier (ha i) (Y i)),
      ae_all_iff.mpr (fun i => scalarLpMultiplier_coeFn (ha i) (Y i))] with p hs he
    exact hs.trans (Finset.sum_congr rfl fun i _ => he i)
  · have hn : ‖S‖ ≤ ∑ i, c i * ‖Y i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (scalarLpMultiplier (ha i)).le_opNorm (Y i))
    exact (pow_le_pow_left₀ (norm_nonneg S) hn 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => ‖Y i‖))


private lemma weighted_derivative_packet {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (d : JetDirection n) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hDA : ∀ i j, MemLp (fun p => fderiv ℝ (A i j) p (jetDirection d)) ∞ μ)
    (hDDA : ∀ i j, MemLp (fun p => fderiv ℝ
      (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
        (jetDirection (some j))) ∞ μ)
    (hDρ : MemLp (fun p => fderiv ℝ ρ p (jetDirection d)) ∞ μ)
    (hTDρ : MemLp (fun p => fderiv ℝ
      (fun q => fderiv ℝ ρ q (jetDirection d)) p (jetDirection none)) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U W Dt S DS : Lp ℝ 2 μ)
      (D G : Fin n → Lp ℝ 2 μ) (Hess : Fin n → Fin n → Lp ℝ 2 μ),
      HasProductWeakDerivative μ Ω W U d →
      HasProductWeakDerivative μ Ω Dt U none →
      (∀ i, HasProductWeakDerivative μ Ω (G i) (D i) d) →
      (∀ i j, HasProductWeakDerivative μ Ω (Hess i j) (D i) (some j)) →
      HasProductWeakDerivative μ Ω DS S d →
      (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p *
            fderiv ℝ φ p (jetDirection (some j)) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ S' : Lp ℝ 2 μ,
        (S' =ᵐ[μ] fun p => DS p +
          (∑ i, ∑ j, (fderiv ℝ (A i j) p (jetDirection d) * Hess i j p +
            fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
              (jetDirection (some j)) * D i p)) -
          (fderiv ℝ ρ p (jetDirection d) * Dt p +
            fderiv ℝ (fun q => fderiv ℝ ρ q (jetDirection d)) p
              (jetDirection none) * U p)) ∧
        ‖S'‖ ^ 2 ≤ C * (‖DS‖ ^ 2 + ‖U‖ ^ 2 + ‖Dt‖ ^ 2 +
          (∑ i, ∑ _j : Fin n, ‖D i‖ ^ 2) + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) ∧
        ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, ρ p * W p * fderiv ℝ φ p (jetDirection none) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * G i p *
              fderiv ℝ φ p (jetDirection (some j)) ∂μ) - ∫ p, S' p * φ p ∂μ := by
  classical
  let coeff : Option (((Fin n × Fin n) × Bool) ⊕ Bool) →
      ℝ × EuclideanSpace ℝ (Fin n) → ℝ
    | none => fun _ => 1
    | some (.inl ((i, j), false)) => fun p => fderiv ℝ (A i j) p (jetDirection d)
    | some (.inl ((i, j), true)) => fun p => fderiv ℝ
        (fun q => fderiv ℝ (A i j) q (jetDirection d)) p (jetDirection (some j))
    | some (.inr false) => fun p => -fderiv ℝ ρ p (jetDirection d)
    | some (.inr true) => fun p => -fderiv ℝ
        (fun q => fderiv ℝ ρ q (jetDirection d)) p (jetDirection none)
  have hcoeff (k) : MemLp (coeff k) ∞ μ := by
    rcases k with _ | (⟨⟨i,j⟩, b⟩ | b)
    · exact memLp_top_const _
    · cases b
      · exact hDA i j
      · exact hDDA i j
    · cases b
      · exact hDρ.neg
      · exact hTDρ.neg
  obtain ⟨C, hC, hbound⟩ := finite_coefficient_source coeff hcoeff
  refine ⟨C, hC, ?_⟩
  intro U W Dt S DS D G Hess hUW hUt hDG hDH hDS hweak
  obtain ⟨S', hS', hSweak⟩ := exists_lp_weak_deriv_weighted_divergence
    (ι := Fin n × Fin n) Finset.univ hΩ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (jetDirection d) (jetDirection none) (fun ij => jetDirection (some ij.2))
    (Lp.memLp U) ((Lp.memLp W).locallyIntegrable (by norm_num)) (Lp.memLp Dt)
    (Lp.memLp DS) (fun ij _ => Lp.memLp (D ij.1))
    (fun ij _ => (Lp.memLp (G ij.1)).locallyIntegrable (by norm_num))
    (fun ij _ => Lp.memLp (Hess ij.1 ij.2)) hρ (fun ij _ => hA ij.1 ij.2)
    (fun ij _ => hDA ij.1 ij.2) (fun ij _ => hDDA ij.1 ij.2) hDρ hTDρ
    (fun φ hφ hc hs => (hUW φ hφ hc hs).2.2)
    (fun φ hφ hc hs => (hUt φ hφ hc hs).2.2)
    (fun ij _ φ hφ hc hs => (hDG ij.1 φ hφ hc hs).2.2)
    (fun ij _ φ hφ hc hs => (hDH ij.1 ij.2 φ hφ hc hs).2.2)
    (fun φ hφ hc hs => (hDS φ hφ hc hs).2.2)
    (fun φ hφ hc hs => by simpa only [Fintype.sum_prod_type] using hweak φ hφ hc hs)
  have heq : S' =ᵐ[μ] fun p => DS p +
      (∑ i, ∑ j, (fderiv ℝ (A i j) p (jetDirection d) * Hess i j p +
        fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
          (jetDirection (some j)) * D i p)) -
      (fderiv ℝ ρ p (jetDirection d) * Dt p +
        fderiv ℝ (fun q => fderiv ℝ ρ q (jetDirection d)) p (jetDirection none) * U p) := by
    simpa only [Fintype.sum_prod_type] using hS'
  refine ⟨S', heq, ?_, ?_⟩
  · let data : Option (((Fin n × Fin n) × Bool) ⊕ Bool) → Lp ℝ 2 μ
      | none => DS
      | some (.inl ((i, j), false)) => Hess i j
      | some (.inl ((i, _), true)) => D i
      | some (.inr false) => Dt
      | some (.inr true) => U
    obtain ⟨Z, hZ, hZn⟩ := hbound data
    have hz : Z = S' := by
      apply Lp.ext
      filter_upwards [hZ, heq] with p hp hsp
      rw [hp, hsp]
      simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, coeff, data, one_mul, Finset.sum_add_distrib]
      ring
    rw [hz] at hZn
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, data, Finset.sum_add_distrib] at hZn
    convert hZn using 1
    ring
  · intro φ hφ hc hs
    simpa only [Fintype.sum_prod_type] using hSweak φ hφ hc hs

private lemma smallerLp_integral {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) {S : Set Y} (hν : ν = μ.restrict S) (f : Lp ℝ 2 μ)
    {k : Y → ℝ} (hk : support k ⊆ S) :
    (∫ p, smallerLp h f p * k p ∂ν) = ∫ p, f p * k p ∂μ := by
  calc
    _ = ∫ p, f p * k p ∂ν := by
      apply integral_congr_ae
      filter_upwards [smallerLp_coeFn h f] with p hp
      exact congrArg (fun z : ℝ => z * k p) hp
    _ = _ := by
      rw [hν]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [notMem_support.mp (fun hm => hp (hk hm)), mul_zero]

omit [FiniteDimensional ℝ E] in
private lemma inner_product_measure {a b c d : ℝ} {O O₀ : Set Eucl}
    (ht : Icc c d ⊆ Icc a b) (hx : O₀ ⊆ O) :
    (volume.restrict (Icc c d)).prod (volume.restrict O₀) =
      ((volume.restrict (Icc a b)).prod (volume.restrict O)).restrict (Icc c d ×ˢ O₀) := by
  rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset ht,
    Measure.restrict_restrict_of_subset hx]


private def WeightedChartEquation {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ) (S : Lp ℝ 2 μ) : Prop :=
  ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ) =
      (∑ i, ∑ j, ∫ p, A i j p * D i p *
        fderiv ℝ φ p (jetDirection (some j)) ∂μ) - ∫ p, S p * φ p ∂μ

private lemma smallerLp_weighted_integral {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ ν : Measure Z} (h : ν ≤ μ) {K : Set Z} (hν : ν = μ.restrict K)
    (f : Lp ℝ 2 μ) (c k : Z → ℝ) (hk : tsupport k ⊆ K) :
    (∫ p, c p * smallerLp h f p * k p ∂ν) = ∫ p, c p * f p * k p ∂μ := by
  have hs : support (fun p => c p * k p) ⊆ K :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans hk)
  convert smallerLp_integral h hν f hs using 1 <;>
    congr 1 <;> ext p <;> ring

private lemma weighted_chart_equation_restrict {n : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (h : ν ≤ μ)
    {K Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω₀ ⊆ Ω) (hK : Ω₀ ⊆ K)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (U S : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (hw : WeightedChartEquation μ Ω ρ A U D S) :
    WeightedChartEquation ν Ω₀ ρ A (smallerLp h U) (fun i => smallerLp h (D i))
      (smallerLp h S) := by
  intro φ hφ hc hs
  have hd (v) : tsupport (fun p => fderiv ℝ φ p v) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ v).trans (hs.trans hK)
  rw [smallerLp_weighted_integral h hν U ρ _ (hd (jetDirection none))]
  simp_rw [smallerLp_weighted_integral h hν (D _) (A _ _) _ (hd _)]
  rw [smallerLp_integral h hν S ((subset_tsupport _).trans (hs.trans hK))]
  exact hw φ hφ hc (hs.trans hΩ)

private lemma native_local_regularity_packet
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {T : RealTimeInterval}
    (hg : MetricFamilySmoothOn T g) {a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hKT : Icc a b ⊆ T.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let hle : μ₀ ≤ μ := Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
      (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U S : Lp ℝ 2 μ)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
      WeightedChartEquation μ (Ioo a b ×ˢ O) ρ A U D S →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      ∃ Dt : Lp ℝ 2 μ₀,
        (‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
          N * (‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ∧
        (∀ i j, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
          (Hess i j) (smallerLp hle (D i)) (some j)) ∧
        HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀) Dt (smallerLp hle U) none ∧
        (Dt =ᵐ[μ₀] fun p => (ρ p)⁻¹ *
          (∑ i, ∑ j, (A i j p * Hess i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) *
              smallerLp hle (D i) p)) + (ρ p)⁻¹ * smallerLp hle S p -
                ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * smallerLp hle U p) := by
  intro μ μ₀ hle ρ A
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  let Γ := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc a b ×ˢ closure O ⊆ Γ := prod_mono hKT hOs
  have hopen : Ioo a b ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hρb : MemLp ρ ∞ μ := coefficient_jet_bounded_on_cylinder
    hO.measurableSet hOc hΓ hclosed hρ []
  have hrinv : MemLp (fun p => (ρ p)⁻¹) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed (hρ.inv hne) []
  have hrt : MemLp (fun p => fderiv ℝ ρ p (1, 0)) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed hρ [none]
  have hAb (i j) : MemLp (A i j) ∞ μ := coefficient_jet_bounded_on_cylinder
    hO.measurableSet hOc hΓ hclosed (hA i j) []
  have hDA (i j) : MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞ μ := by
    have hh := coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed
      (hA i j) [some j]
    apply hh.ae_eq
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
          exact ⟨ht, hy⟩)] with p hp
    exact (fderiv_spatial_eq_joint hΓ (hA i j) (hclosed ⟨hp.1, subset_closure hp.2⟩) _).symm
  have hSc := native_chart_scalar_bound hg hKT hpde α hO.measurableSet hOc hOs
  obtain ⟨r, har, hrb, K, hK, hKO, χ, hχ, hχc, hχΩ, hχK, hχzero, hχone⟩ :=
    spacetime_interior_cutoff hac hcd hdb hO hO₀c hO₀O
  obtain ⟨Nh, hNh, hsecond⟩ := localized_chart_hessian g₀ hg hab har hrb hac hcd hdb
    hKT hb hpde α hO hOc hOs hK hKO hO₀ hO₀O hχ hχc hχΩ hχK hχzero hχone
    (hρ.mono hopen) (fun i j => (hA i j).mono hopen) hρb hrinv hSc hAb
  have hinner : Ioo c d ×ˢ O₀ ⊆ Γ :=
    (prod_mono (Ioo_subset_Ioo hac.le hdb.le) (subset_closure.trans hO₀O)).trans hopen
  have hAs (i j) : ∀ᵐ t ∂volume.restrict (Icc c d), ContDiffOn ℝ ∞
      (fun y => A i j (t, y)) O₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
    intro y hy
    exact hclosed ⟨Icc_subset_Icc hac.le hdb.le ht,
      subset_closure ((subset_closure.trans hO₀O) hy)⟩
  obtain ⟨Nt, hNt, htime⟩ := weighted_time_packet hO₀ A (hρ.mono hinner)
    (fun p hp => hne p (hinner hp)) (hrinv.mono_measure hle)
    ((hrinv.mul hrt).mono_measure hle) (fun i j => (hAb i j).mono_measure hle)
    (fun i j => (hDA i j).mono_measure hle) hAs
  refine ⟨Nt * (1 + Nh) + Nh, by positivity, ?_⟩
  intro U S D hD hweak
  have hslice (i) := product_spatial_derivative_ae U (D i) i (hD i)
  obtain ⟨Hess, hHn, hH⟩ := hsecond U S D hslice hweak
  have hH₀ (i j) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess i j (t, y)) (fun y => smallerLp hle (D i) (t, y)) O₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (smallerLp_coeFn hle (D i))]
      with t ht he
    exact ht.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  have heq := weighted_chart_equation_restrict hle
    (inner_product_measure (Icc_subset_Icc hac.le hdb.le) (subset_closure.trans hO₀O))
    (prod_mono (Ioo_subset_Ioo hac.le hdb.le) (subset_closure.trans hO₀O))
    (prod_mono Ioo_subset_Icc_self Subset.rfl) ρ A U S D hweak
  obtain ⟨Dt, hTn, hT, hTf⟩ := htime (smallerLp hle U) (smallerLp hle S)
    (fun i => smallerLp hle (D i)) Hess hH₀ heq
  refine ⟨Hess, Dt, ?_, fun i j => product_weak_derivative_of_slice j (hH₀ i j), hT, hTf⟩
  let Z := ‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2
  have hrest : ‖smallerLp hle U‖ ^ 2 + ‖smallerLp hle S‖ ^ 2 +
      (∑ i, ‖smallerLp hle (D i)‖ ^ 2) ≤ Z := by
    have hu := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2
    have hs := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle S) 2
    have hd := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (D i)) 2)
    dsimp only [Z]
    linarith only [hu, hs, hd]
  have hTbound : ‖Dt‖ ^ 2 ≤ (Nt * (1 + Nh)) * Z := by
    calc
      _ ≤ Nt * (‖smallerLp hle U‖ ^ 2 + ‖smallerLp hle S‖ ^ 2 +
          (∑ i, ‖smallerLp hle (D i)‖ ^ 2) + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) := hTn
      _ ≤ Nt * (Z + Nh * Z) :=
        mul_le_mul_of_nonneg_left (add_le_add hrest hHn) hNt
      _ = _ := by ring
  exact (add_le_add hTbound hHn).trans_eq (by ring)

private lemma jetSubword_compl_length_lt {n : ℕ}
    (w : List (JetDirection n)) (s : Finset (Fin w.length)) (hs : s ≠ ∅) :
    (jetSubword w sᶜ).length < w.length := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have hh : ((List.finRange w.length).filter (fun j => j ∈ sᶜ)).length <
      (List.finRange w.length).length := List.length_filter_lt_length_iff_exists.mpr
    ⟨i, List.mem_finRange i, by simpa only [decide_eq_true_eq, Finset.mem_compl, not_not] using hi⟩
  simpa only [jetSubword, List.length_map, List.length_finRange] using hh

private lemma product_weak_jet_shift {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (J : List (JetDirection n) → Lp ℝ 2 μ) (hJ : HasProductWeakJet (m + 1) μ Ω u J)
    (d : JetDirection n) :
    HasProductWeakJet m μ Ω (J [d]) (fun w => J (d :: w)) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro w hw e
  have hp := product_weak_jet_perm hΩ hμΩ hJ (List.Perm.swap d e w)
    (by simp only [List.length_cons]; omega)
  change HasProductWeakDerivative μ Ω (J (d :: e :: w)) (J (d :: w)) e
  rw [← hp]
  exact hJ.2 (d :: w) (by simp only [List.length_cons]; omega) e

private lemma hessian_jet_weak {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet (m + 1) μ Ω u J)
    (hH : ∀ w, w.length ≤ m → ∀ i j,
      HasProductWeakDerivative μ Ω (Hess w i j) (J (some i :: w)) (some j))
    (i j : Fin n) :
    HasProductWeakJet m μ Ω (Hess [] i j) (fun w => Hess w i j) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro w hw d
  exact hessian_jet_derivative hΩ hμΩ J Hess hJ hH w hw d i j

private def productJetCommutator {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n)) : Lp ℝ 2 μ :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
    scalarLpMultiplier (hf (jetSubword w s)) (J (jetSubword w sᶜ))

private def productJetCommutatorDerivative {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n))
    (d : JetDirection n) : Lp ℝ 2 μ :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
    (scalarLpMultiplier (hf (jetSubword w s)) (J (d :: jetSubword w sᶜ)) +
      scalarLpMultiplier (hf (d :: jetSubword w s)) (J (jetSubword w sᶜ)))

private lemma productJetCommutator_coeFn {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n)) :
    productJetCommutator f hf J w =ᵐ[μ] fun p =>
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
        coefficientJet f (jetSubword w s) p * J (jetSubword w sᶜ) p := by
  filter_upwards [Lp.coeFn_fun_finsetSum _
      (fun s => scalarLpMultiplier (hf (jetSubword w s)) (J (jetSubword w sᶜ))),
    ae_all_iff.mpr (fun s => scalarLpMultiplier_coeFn (hf (jetSubword w s))
      (J (jetSubword w sᶜ)))] with p hp hs
  exact hp.trans (Finset.sum_congr rfl fun s _ => hs s)

private lemma productJetCommutatorDerivative_coeFn {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ) (w : List (JetDirection n))
    (d : JetDirection n) :
    productJetCommutatorDerivative f hf J w d =ᵐ[μ] fun p =>
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
        (coefficientJet f (jetSubword w s) p * J (d :: jetSubword w sᶜ) p +
          coefficientJet f (d :: jetSubword w s) p * J (jetSubword w sᶜ) p) := by
  have hterm (s : Finset (Fin w.length)) :
      scalarLpMultiplier (hf (jetSubword w s)) (J (d :: jetSubword w sᶜ)) +
        scalarLpMultiplier (hf (d :: jetSubword w s)) (J (jetSubword w sᶜ)) =ᵐ[μ]
      fun p => coefficientJet f (jetSubword w s) p * J (d :: jetSubword w sᶜ) p +
        coefficientJet f (d :: jetSubword w s) p * J (jetSubword w sᶜ) p := by
    filter_upwards [Lp.coeFn_add
        (scalarLpMultiplier (hf (jetSubword w s)) (J (d :: jetSubword w sᶜ)))
        (scalarLpMultiplier (hf (d :: jetSubword w s)) (J (jetSubword w sᶜ))),
      scalarLpMultiplier_coeFn (hf (jetSubword w s)) (J (d :: jetSubword w sᶜ)),
      scalarLpMultiplier_coeFn (hf (d :: jetSubword w s)) (J (jetSubword w sᶜ))]
      with p hp h₁ h₂
    exact hp.trans (congrArg₂ (· + ·) h₁ h₂)
  filter_upwards [Lp.coeFn_fun_finsetSum _
      (fun s => scalarLpMultiplier (hf (jetSubword w s)) (J (d :: jetSubword w sᶜ)) +
        scalarLpMultiplier (hf (d :: jetSubword w s)) (J (jetSubword w sᶜ))),
    ae_all_iff.mpr hterm] with p hp hs
  exact hp.trans (Finset.sum_congr rfl fun s _ => hs s)

private lemma productJetCommutator_weak {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ ∞ f Ω) (hfb : ∀ w, MemLp (coefficientJet f w) ∞ μ)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (J : List (JetDirection n) → Lp ℝ 2 μ) (hJ : HasProductWeakJet m μ Ω u J)
    (w : List (JetDirection n)) (hw : w.length ≤ m) (d : JetDirection n) :
    HasProductWeakDerivative μ Ω (productJetCommutatorDerivative f hfb J w d)
      (productJetCommutator f hfb J w) d := by
  have hs := product_weak_derivative_sum
    ((Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅))
    (fun s p => coefficientJet f (jetSubword w s) p * J (jetSubword w sᶜ) p)
    (fun s p => coefficientJet f (jetSubword w s) p * J (d :: jetSubword w sᶜ) p +
      coefficientJet f (d :: jetSubword w s) p * J (jetSubword w sᶜ) p) d
    (fun s hs => product_weak_derivative_mul hΩ
      ((Lp.memLp _).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
      (coefficient_jet_smooth hΩ hf (jetSubword w s))
      (hJ.2 (jetSubword w sᶜ)
        ((jetSubword_compl_length_lt w s (Finset.mem_filter.mp hs).2).trans_le hw) d))
  exact product_weak_derivative_congr hs (productJetCommutator_coeFn f hfb J w).symm
    (productJetCommutatorDerivative_coeFn f hfb J w d).symm

private lemma product_weak_jet_add {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (J K : List (JetDirection n) → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet m μ Ω u J) (hK : HasProductWeakJet m μ Ω v K) :
    HasProductWeakJet m μ Ω (fun p => u p + v p) (fun w => J w + K w) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (J []) (K []), hJ.1, hK.1] with p hp hj hk
    exact hp.trans (congrArg₂ (· + ·) hj hk)
  · intro w hw d
    exact product_weak_derivative_congr (product_weak_derivative_add (hJ.2 w hw d)
      (hK.2 w hw d)) (Lp.coeFn_add (J w) (K w)).symm
      (Lp.coeFn_add (J (d :: w)) (K (d :: w))).symm

private lemma product_weak_jet_sum {n m : ℕ} {ι : Type*}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) (u : ι → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : ι → List (JetDirection n) → Lp ℝ 2 μ)
    (hJ : ∀ i ∈ s, HasProductWeakJet m μ Ω (u i) (J i)) :
    HasProductWeakJet m μ Ω (fun p => ∑ i ∈ s, u i p) (fun w => ∑ i ∈ s, J i w) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => J i []),
      (eventually_all_finset s).mpr (fun i hi => (hJ i hi).1)]
      with p hp hj
    exact hp.trans (Finset.sum_congr rfl fun i hi => hj i hi)
  · intro w hw d
    exact product_weak_derivative_congr
      (product_weak_derivative_sum s (fun i => J i w) (fun i => J i (d :: w)) d
        (fun i hi => (hJ i hi).2 w hw d))
      (Lp.coeFn_fun_finsetSum s (fun i => J i w)).symm
      (Lp.coeFn_fun_finsetSum s (fun i => J i (d :: w))).symm

private lemma productJetNormSq_mono {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ) {m k : ℕ} (hmk : m ≤ k) :
    productJetNormSq m J ≤ productJetNormSq k J := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmk 1))
  intro i _ _
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma productJetNormSq_shift_bound {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ) (m : ℕ) (d : JetDirection n) :
    productJetNormSq m (fun w => J (d :: w)) ≤
      (∑ k ∈ Finset.range (m + 1), (Fintype.card (Fin k → JetDirection n) : ℝ)) *
        productJetNormSq (m + 1) J := by
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ _w : Fin k → JetDirection n,
        productJetNormSq (m + 1) J := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro w _
      exact word_norm_sq_le_productJetNormSq J (d :: List.ofFn w)
        (by simp only [List.length_cons, List.length_ofFn];
            exact Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]

private lemma productJetNormSq_sum_bound {n : ℕ} {ι : Type*}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (s : Finset ι) (J : ι → List (JetDirection n) → Lp ℝ 2 μ) (m : ℕ) :
    productJetNormSq m (fun w => ∑ i ∈ s, J i w) ≤
      (s.card : ℝ) * ∑ i ∈ s, productJetNormSq m (J i) := by
  have hpoint (w) : ‖∑ i ∈ s, J i w‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖J i w‖ ^ 2 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => J i w)) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖J i w‖)
    exact hn.trans (by simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] using hcs)
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n,
        (s.card : ℝ) * ∑ i ∈ s, ‖J i (List.ofFn w)‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hpoint _
    _ = _ := by
      simp only [← Finset.mul_sum, productJetNormSq]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private lemma product_weak_jet_unique {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) {u v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J K : List (JetDirection n) → Lp ℝ 2 μ}
    (hJ : HasProductWeakJet m μ Ω u J) (hK : HasProductWeakJet m μ Ω v K)
    (huv : u =ᵐ[μ] v) (w : List (JetDirection n)) (hw : w.length ≤ m) : J w = K w := by
  induction w with
  | nil => exact Lp.ext (hJ.1.trans (huv.trans hK.1.symm))
  | cons d w ih =>
      have hl : w.length < m := by simp only [List.length_cons] at hw; omega
      have he := ih hl.le
      apply product_weak_derivative_unique hΩ hμΩ (hJ.2 w hl d)
      exact product_weak_derivative_congr (hK.2 w hl d) (Lp.ext_iff.mp he.symm)
        EventuallyEq.rfl

private lemma coefficientJet_neg {n : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (w : List (JetDirection n)) :
    coefficientJet (fun p => -f p) w = fun p => -coefficientJet f w p := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      simp only [coefficientJet, ih, fderiv_fun_neg, neg_apply]

private abbrev DerivedSourceIndex (n : ℕ) := Option (Bool ⊕ ((Fin n × Fin n) × Bool))

private def derivedSourceTerms {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (a ax : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hq : ∀ w, MemLp (coefficientJet q w) ∞ μ)
    (ha : ∀ i j w, MemLp (coefficientJet (a i j) w) ∞ μ)
    (hax : ∀ i j w, MemLp (coefficientJet (ax i j) w) ∞ μ)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (d : JetDirection n) : DerivedSourceIndex n → List (JetDirection n) → Lp ℝ 2 μ
  | none => fun w => HJ (d :: w)
  | some (.inl false) => productJetMul q hq HJ
  | some (.inl true) => productJetMul (fun p => -q p)
      (fun w => by rw [coefficientJet_neg]; exact (hq w).neg) (fun w => J (none :: w))
  | some (.inr ((i, j), false)) => productJetMul (a i j) (ha i j) (fun w => Hess w i j)
  | some (.inr ((i, j), true)) => productJetMul (ax i j) (hax i j) (fun w => J (some i :: w))

private def derivedSourceJet {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (a ax : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hq : ∀ w, MemLp (coefficientJet q w) ∞ μ)
    (ha : ∀ i j w, MemLp (coefficientJet (a i j) w) ∞ μ)
    (hax : ∀ i j w, MemLp (coefficientJet (ax i j) w) ∞ μ)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (d : JetDirection n) (w : List (JetDirection n)) : Lp ℝ 2 μ :=
  ∑ k : DerivedSourceIndex n, derivedSourceTerms q a ax hq ha hax J HJ Hess d k w

private lemma product_weak_jet_of_self {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2 μ} (hJ : HasProductWeakJet m μ Ω u J) :
    HasProductWeakJet m μ Ω (J []) J := ⟨EventuallyEq.rfl, hJ.2⟩

private lemma derivedSourceJet_weak {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    (q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (a ax : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hq : ∀ w, MemLp (coefficientJet q w) ∞ μ)
    (ha : ∀ i j w, MemLp (coefficientJet (a i j) w) ∞ μ)
    (hax : ∀ i j w, MemLp (coefficientJet (ax i j) w) ∞ μ)
    (hqs : ContDiffOn ℝ ∞ q Ω)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (haxs : ∀ i j, ContDiffOn ℝ ∞ (ax i j) Ω)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet (m + 1) μ Ω (J []) J)
    (hHJ : HasProductWeakJet (m + 1) μ Ω (HJ []) HJ)
    (hHess : ∀ i j, HasProductWeakJet m μ Ω (Hess [] i j) (fun w => Hess w i j))
    (d : JetDirection n) :
    HasProductWeakJet m μ Ω
      (fun p => HJ [d] p + q p * HJ [] p +
        (∑ i, ∑ j, (a i j p * Hess [] i j p + ax i j p * J [some i] p)) -
        q p * J [none] p)
      (derivedSourceJet q a ax hq ha hax J HJ Hess d) := by
  let root : DerivedSourceIndex n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ
    | none => HJ [d]
    | some (.inl false) => fun p => q p * HJ [] p
    | some (.inl true) => fun p => -q p * J [none] p
    | some (.inr ((i,j), false)) => fun p => a i j p * Hess [] i j p
    | some (.inr ((i,j), true)) => fun p => ax i j p * J [some i] p
  have hterm (k) : HasProductWeakJet m μ Ω (root k)
      (derivedSourceTerms q a ax hq ha hax J HJ Hess d k) := by
    rcases k with _ | (b | ⟨⟨i,j⟩, b⟩)
    · exact product_weak_jet_shift hΩ hμΩ HJ hHJ d
    · cases b
      · exact product_weak_jet_mul hΩ q hqs hq _ HJ
          ⟨hHJ.1, fun w hw d => hHJ.2 w (hw.trans_le (Nat.le_succ m)) d⟩
      · exact product_weak_jet_mul hΩ (fun p => -q p) hqs.neg _ _ _
          (product_weak_jet_shift hΩ hμΩ J hJ none)
    · cases b
      · exact product_weak_jet_mul hΩ (a i j) (has i j) (ha i j) _ _ (hHess i j)
      · exact product_weak_jet_mul hΩ (ax i j) (haxs i j) (hax i j) _ _
          (product_weak_jet_shift hΩ hμΩ J hJ (some i))
  have hh := product_weak_jet_sum Finset.univ root
    (derivedSourceTerms q a ax hq ha hax J HJ Hess d) (fun k _ => hterm k)
  refine ⟨?_, hh.2⟩
  filter_upwards [hh.1] with p hp
  change derivedSourceJet q a ax hq ha hax J HJ Hess d [] p = _
  dsimp only [derivedSourceJet]
  rw [hp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, root, Finset.sum_add_distrib]
  ring

private lemma derivedSourceJet_bound {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (q : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (a ax : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hq : ∀ w, MemLp (coefficientJet q w) ∞ μ)
    (ha : ∀ i j w, MemLp (coefficientJet (a i j) w) ∞ μ)
    (hax : ∀ i j w, MemLp (coefficientJet (ax i j) w) ∞ μ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
      (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) (d : JetDirection n),
      productJetNormSq m (derivedSourceJet q a ax hq ha hax J HJ Hess d) ≤
        C * (productJetNormSq (m + 1) HJ + productJetNormSq (m + 1) J +
          ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) := by
  obtain ⟨Cq, hCq, hqbound⟩ := productJetMul_bound q hq m
  obtain ⟨Cn, hCn, hnbound⟩ := productJetMul_bound (fun p => -q p)
    (fun w => by rw [coefficientJet_neg]; exact (hq w).neg) m
  have habound (i j) := productJetMul_bound (a i j) (ha i j) m
  have haxbound (i j) := productJetMul_bound (ax i j) (hax i j) m
  choose Ca hCa habound using habound
  choose Cax hCax haxbound using haxbound
  let W : ℝ := ∑ k ∈ Finset.range (m + 1), (Fintype.card (Fin k → JetDirection n) : ℝ)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let c : DerivedSourceIndex n → ℝ
    | none => W
    | some (.inl false) => Cq
    | some (.inl true) => Cn * W
    | some (.inr ((i,j), false)) => Ca i j
    | some (.inr ((i,j), true)) => Cax i j * W
  have hc (k) : 0 ≤ c k := by
    rcases k with _ | (b | ⟨⟨i,j⟩, b⟩)
    · exact hW
    · cases b
      · exact hCq
      · exact mul_nonneg hCn hW
    · cases b
      · exact hCa i j
      · exact mul_nonneg (hCax i j) hW
  refine ⟨(Fintype.card (DerivedSourceIndex n) : ℝ) * ∑ k, c k,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => hc k), ?_⟩
  intro J HJ Hess d
  let Z := productJetNormSq (m + 1) HJ + productJetNormSq (m + 1) J +
    ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)
  have hHsum : 0 ≤ ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _
  have hJZ : productJetNormSq (m + 1) J ≤ Z := by
    dsimp only [Z]; linarith only [hHsum, productJetNormSq_nonneg (m + 1) HJ]
  have hHJZ : productJetNormSq (m + 1) HJ ≤ Z := by
    dsimp only [Z]; linarith only [hHsum, productJetNormSq_nonneg (m + 1) J]
  have hHZ (i j) : productJetNormSq m (fun w => Hess w i j) ≤ Z := by
    have h₁ := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => productJetNormSq m (fun w => Hess w i j))
      (fun _ _ => productJetNormSq_nonneg _ _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∑ j, productJetNormSq m (fun w => Hess w i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _) (Finset.mem_univ i)
    have h₃ := h₁.trans h₂
    dsimp only [Z]
    linarith only [h₃, productJetNormSq_nonneg (m + 1) HJ, productJetNormSq_nonneg (m + 1) J]
  have hterm (k) : productJetNormSq m (derivedSourceTerms q a ax hq ha hax J HJ Hess d k)
      ≤ c k * Z := by
    rcases k with _ | (b | ⟨⟨i,j⟩, b⟩)
    · exact (productJetNormSq_shift_bound HJ m d).trans
        (mul_le_mul_of_nonneg_left hHJZ hW)
    · cases b
      · exact (hqbound HJ).trans (mul_le_mul_of_nonneg_left
          ((productJetNormSq_mono HJ (Nat.le_succ m)).trans hHJZ) hCq)
      · exact ((hnbound (fun w => J (none :: w))).trans
          (mul_le_mul_of_nonneg_left ((productJetNormSq_shift_bound J m none).trans
            (mul_le_mul_of_nonneg_left hJZ hW)) hCn)).trans_eq (by simp only [c]; ring)
    · cases b
      · exact (habound i j (fun w => Hess w i j)).trans
          (mul_le_mul_of_nonneg_left (hHZ i j) (hCa i j))
      · exact ((haxbound i j (fun w => J (some i :: w))).trans
          (mul_le_mul_of_nonneg_left ((productJetNormSq_shift_bound J m (some i)).trans
            (mul_le_mul_of_nonneg_left hJZ hW)) (hCax i j))).trans_eq (by simp only [c]; ring)
  exact ((productJetNormSq_sum_bound Finset.univ
    (derivedSourceTerms q a ax hq ha hax J HJ Hess d) m).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k)
        (Nat.cast_nonneg _))).trans_eq (by
          simp only [Finset.card_univ, Finset.sum_mul, mul_assoc, Z])

private lemma coefficient_direction_comm {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ Ω)
    (v w : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun q => fderiv ℝ f q v) p w =
      fderiv ℝ (fun q => fderiv ℝ f q w) p v := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hfd.differentiableOn (by simp) p hp).differentiableAt (hΩ.mem_nhds hp)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, add_apply, ContinuousLinearMap.comp_apply,
    Pi.zero_apply, zero_apply, map_zero, zero_add]
  exact (hf.contDiffAt (hΩ.mem_nhds hp)).isSymmSndFDerivAt
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using
      (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) from by norm_cast)) w v

private lemma normalized_source_algebra {ι : Type*} [Fintype ι]
    (r rd rt rtd U W Dt H DH : ℝ) (A Ax D J : ι → ℝ) (hr : r ≠ 0) :
    (r * DH + rd * H + (rt * W + rtd * U)) +
      (∑ i, (A i * J i + Ax i * D i)) - (rd * Dt + rtd * U) =
    r * (DH + (r⁻¹ * rd) * H +
      (∑ i, ((r⁻¹ * A i) * J i + (r⁻¹ * Ax i) * D i)) -
        (r⁻¹ * rd) * Dt) + rt * W := by
  simp only [Finset.sum_add_distrib, mul_add, mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  ring

private lemma normalized_derivative_equation {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (d : JetDirection n) (hρ : ContDiffOn ℝ ∞ ρ Ω)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hne : ∀ p ∈ Ω, ρ p ≠ 0)
    (hρb : MemLp ρ ∞ μ)
    (hrd : MemLp (fun p => fderiv ℝ ρ p (jetDirection d)) ∞ μ)
    (hrt : MemLp (fun p => fderiv ℝ ρ p (jetDirection none)) ∞ μ)
    (hrtd : MemLp (fun p => fderiv ℝ
      (fun q => fderiv ℝ ρ q (jetDirection none)) p (jetDirection d)) ∞ μ)
    (U W Dt H DH N : Lp ℝ 2 μ) (D G : Fin n → Lp ℝ 2 μ)
    (Hess : Fin n → Fin n → Lp ℝ 2 μ)
    (hUW : HasProductWeakDerivative μ Ω W U d)
    (hUt : HasProductWeakDerivative μ Ω Dt U none)
    (hDG : ∀ i, HasProductWeakDerivative μ Ω (G i) (D i) d)
    (hDHess : ∀ i j, HasProductWeakDerivative μ Ω (Hess i j) (D i) (some j))
    (hHDH : HasProductWeakDerivative μ Ω DH H d)
    (hN : N =ᵐ[μ] fun p => DH p + ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * H p +
      (∑ i, ∑ j,
        (((ρ p)⁻¹ * fderiv ℝ (A i j) p (jetDirection d)) * Hess i j p +
          ((ρ p)⁻¹ * fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
            (jetDirection (some j))) * D i p)) -
      ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * Dt p)
    (hbase : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
        ∫ p, (ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂μ) :
    ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * W p * fderiv ℝ φ p (jetDirection none) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * G i p * fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
        ∫ p, (ρ p * N p + fderiv ℝ ρ p (jetDirection none) * W p) * φ p ∂μ := by
  let S := fun p => ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p
  let DS := fun p => (ρ p * DH p + fderiv ℝ ρ p (jetDirection d) * H p) +
    (fderiv ℝ ρ p (jetDirection none) * W p +
      fderiv ℝ (fun q => fderiv ℝ ρ q (jetDirection none)) p (jetDirection d) * U p)
  have hDS : MemLp DS 2 μ := ((hρb.mul (Lp.memLp DH)).add (hrd.mul (Lp.memLp H))).add
    ((hrt.mul (Lp.memLp W)).add (hrtd.mul (Lp.memLp U)))
  have hρt : ContDiffOn ℝ ∞ (fun p => fderiv ℝ ρ p (jetDirection none)) Ω :=
    (hρ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hSweak : HasProductWeakDerivative μ Ω DS S d := product_weak_derivative_add
    (product_weak_derivative_mul hΩ ((Lp.memLp H).locallyIntegrable (by norm_num))
      ((Lp.memLp DH).locallyIntegrable (by norm_num)) hρ hHDH)
    (product_weak_derivative_mul hΩ ((Lp.memLp U).locallyIntegrable (by norm_num))
      ((Lp.memLp W).locallyIntegrable (by norm_num)) hρt hUW)
  intro φ hφ hc hs
  have hh := integral_weak_deriv_weighted_divergence_eq_source
    (ι := Fin n × Fin n) Finset.univ hΩ (jetDirection d) (jetDirection none)
    (fun ij => jetDirection (some ij.2))
    ((Lp.memLp U).locallyIntegrable (by norm_num)) ((Lp.memLp W).locallyIntegrable (by norm_num))
    ((Lp.memLp Dt).locallyIntegrable (by norm_num)) (hDS.locallyIntegrable (by norm_num))
    (fun ij _ => (Lp.memLp (D ij.1)).locallyIntegrable (by norm_num))
    (fun ij _ => (Lp.memLp (G ij.1)).locallyIntegrable (by norm_num))
    (fun ij _ => (Lp.memLp (Hess ij.1 ij.2)).locallyIntegrable (by norm_num))
    hρ (fun ij _ => hA ij.1 ij.2)
    (fun ψ hψ hψc hψs => (hUW ψ hψ hψc hψs).2.2)
    (fun ψ hψ hψc hψs => (hUt ψ hψ hψc hψs).2.2)
    (fun ij _ ψ hψ hψc hψs => (hDG ij.1 ψ hψ hψc hψs).2.2)
    (fun ij _ ψ hψ hψc hψs => (hDHess ij.1 ij.2 ψ hψ hψc hψs).2.2)
    (fun ψ hψ hψc hψs => (hSweak ψ hψ hψc hψs).2.2)
    (fun ψ hψ hψc hψs => by simpa only [Fintype.sum_prod_type] using hbase ψ hψ hψc hψs)
    hφ hc hs
  simp only [Fintype.sum_prod_type] at hh
  refine hh.trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hN, hμΩ] with p hp hpΩ
  rw [hp]
  dsimp only [DS]
  rw [coefficient_direction_comm hΩ hρ hpΩ (jetDirection none) (jetDirection d)]
  congr 1
  simpa only [Fintype.sum_prod_type] using normalized_source_algebra
    (ι := Fin n × Fin n) (ρ p) (fderiv ℝ ρ p (jetDirection d))
    (fderiv ℝ ρ p (jetDirection none))
    (fderiv ℝ (fun q => fderiv ℝ ρ q (jetDirection d)) p (jetDirection none))
    (U p) (W p) (Dt p) (H p) (DH p)
    (fun ij => fderiv ℝ (A ij.1 ij.2) p (jetDirection d))
    (fun ij => fderiv ℝ (fun q => fderiv ℝ (A ij.1 ij.2) q (jetDirection d)) p
      (jetDirection (some ij.2))) (fun ij => D ij.1 p) (fun ij => Hess ij.1 ij.2 p)
    (hne p hpΩ)

private def lastJet {n : ℕ} {X : Type*} (u : X)
    (C : JetDirection n → List (JetDirection n) → X) (w : List (JetDirection n)) : X :=
  match w.reverse with
  | [] => u
  | d :: z => C d z.reverse

private lemma lastJet_nil {n : ℕ} {X : Type*} (u : X)
    (C : JetDirection n → List (JetDirection n) → X) : lastJet u C [] = u := rfl

private lemma lastJet_snoc {n : ℕ} {X : Type*} (u : X)
    (C : JetDirection n → List (JetDirection n) → X) (w : List (JetDirection n))
    (d : JetDirection n) : lastJet u C (w ++ [d]) = C d w := by
  simp only [lastJet, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse]

private lemma word_nil_or_snoc {X : Type*} (w : List X) :
    w = [] ∨ ∃ z d, w = z ++ [d] := by
  cases h : w.reverse with
  | nil => exact Or.inl (List.reverse_eq_nil_iff.mp h)
  | cons d z =>
      right
      refine ⟨z.reverse, d, ?_⟩
      have hh := congrArg List.reverse h
      simpa only [List.reverse_reverse, List.reverse_cons] using hh

private lemma lastJet_weak {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (U : Lp ℝ 2 μ) (D : JetDirection n → Lp ℝ 2 μ)
    (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (hD : ∀ d, HasProductWeakDerivative μ Ω (D d) U d)
    (hC : ∀ d, HasProductWeakJet (m + 1) μ Ω (D d) (C d)) :
    HasProductWeakJet (m + 2) μ Ω U (lastJet U C) := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  intro w hw e
  rcases word_nil_or_snoc w with rfl | ⟨z,d,rfl⟩
  · have he : lastJet U C [e] = C e [] := lastJet_snoc U C [] e
    rw [he, lastJet_nil]
    exact product_weak_derivative_congr (hD e) EventuallyEq.rfl (hC e).1.symm
  · have hz : z.length < m + 1 := by
      simp only [List.length_append, List.length_singleton] at hw
      omega
    rw [show e :: (z ++ [d]) = (e :: z) ++ [d] from rfl,
      lastJet_snoc, lastJet_snoc]
    exact (hC d).2 z hz e

private lemma lastJet_hessian {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (U : Lp ℝ 2 μ) (D : JetDirection n → Lp ℝ 2 μ)
    (H₀ : Fin n → Fin n → Lp ℝ 2 μ)
    (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (HC : JetDirection n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hH₀ : ∀ i j, HasProductWeakDerivative μ Ω (H₀ i j) (D (some i)) (some j))
    (hC : ∀ d, C d [] =ᵐ[μ] D d)
    (hHC : ∀ d w, w.length ≤ m → ∀ i j,
      HasProductWeakDerivative μ Ω (HC d w i j) (C d (some i :: w)) (some j)) :
    ∀ w, w.length ≤ m + 1 → ∀ i j, HasProductWeakDerivative μ Ω
      (lastJet (X := Lp ℝ 2 μ) (H₀ i j) (fun d w => HC d w i j) w)
      (lastJet (X := Lp ℝ 2 μ) U C (some i :: w)) (some j) := by
  intro w hw i j
  rcases word_nil_or_snoc w with rfl | ⟨z,d,rfl⟩
  · rw [lastJet_nil, show [some i] = [] ++ [some i] from rfl, lastJet_snoc]
    exact product_weak_derivative_congr (hH₀ i j) (hC (some i)).symm EventuallyEq.rfl
  · have hz : z.length ≤ m := by
      simp only [List.length_append, List.length_singleton] at hw
      omega
    rw [show some i :: (z ++ [d]) = (some i :: z) ++ [d] from rfl,
      lastJet_snoc, lastJet_snoc]
    exact hHC d z hz i j

private lemma lastJet_word_norm_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U : Lp ℝ 2 μ) (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (w : List (JetDirection n)) (hw : w.length ≤ m + 1) :
    ‖lastJet U C w‖ ^ 2 ≤ ‖U‖ ^ 2 + ∑ d, productJetNormSq m (C d) := by
  have hsum : 0 ≤ ∑ d, productJetNormSq m (C d) :=
    Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _
  rcases word_nil_or_snoc w with rfl | ⟨z,d,rfl⟩
  · simp only [lastJet_nil]
    exact le_add_of_nonneg_right hsum
  · have hz : z.length ≤ m := by
      simp only [List.length_append, List.length_singleton] at hw
      omega
    rw [lastJet_snoc]
    have hh := (word_norm_sq_le_productJetNormSq (C d) z hz).trans
      (Finset.single_le_sum (s := Finset.univ) (fun _ _ => productJetNormSq_nonneg _ _)
        (Finset.mem_univ d))
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg ‖U‖))

private lemma lastJet_norm_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U : Lp ℝ 2 μ) (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ) :
    productJetNormSq (m + 1) (lastJet U C) ≤
      (∑ k ∈ Finset.range (m + 2), (Fintype.card (Fin k → JetDirection n) : ℝ)) *
        (‖U‖ ^ 2 + ∑ d, productJetNormSq m (C d)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 2), ∑ _w : Fin k → JetDirection n,
        (‖U‖ ^ 2 + ∑ d, productJetNormSq m (C d)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro w _
      exact lastJet_word_norm_bound U C _
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]

private def NormalizedChartEquation {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ) (H : Lp ℝ 2 μ) : Prop :=
  ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) ∂μ) =
      (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
        ∫ p, (ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂μ

private def LocalJetPacket {n : ℕ} (m : ℕ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) : Prop :=
  HasProductWeakJet (m + 1) μ Ω U J ∧
  (∀ i, J [some i] = D i) ∧
  (∀ w, w.length ≤ m → ∀ i j,
    HasProductWeakDerivative μ Ω (Hess w i j) (J (some i :: w)) (some j)) ∧
  (J [none] =ᵐ[μ] fun p => (∑ i, ∑ j, B i j p * Hess [] i j p) +
    (∑ i, b i p * D i p) + H p)

private def LocalJetEstimate (m : ℕ) (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : Prop :=
  ∀ (_hg : MetricFamilySmoothOn T g) (a b c d : ℝ), a < c → c < d → d < b →
    Icc a b ⊆ T.regular → ∀ C : ℝ,
    (∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) →
    (∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t) →
    ∀ (α : M) (O O₀ : Set Eucl), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α → IsOpen O₀ → closure O₀ ⊆ O →
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    let B := fun i j p => (ρ p)⁻¹ * A i j p
    let bvec := fun i (p : ℝ × Eucl) => (ρ p)⁻¹ *
      ∑ j, fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (HJ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ),
      (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
      NormalizedChartEquation μ (Ioo a b ×ˢ O) ρ A U D (HJ []) →
      HasProductWeakJet m μ (Ioo a b ×ˢ O) (HJ []) HJ →
      ∃ hle : μ₀ ≤ μ,
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ∃ Hess : List (JetDirection (Module.finrank ℝ E)) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        LocalJetPacket m μ₀ (Ioo c d ×ˢ O₀) (smallerLp hle U) (smallerLp hle (HJ []))
          (fun i => smallerLp hle (D i)) B bvec J Hess ∧
        productJetNormSq (m + 1) J +
          (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤
            N * (‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq m HJ)

private lemma local_jet_estimate_zero (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) :
    LocalJetEstimate 0 g₀ g T := by
  intro hg a b c d hac hcd hdb hKT C hb hpde α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  have hle : μ₀ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
  obtain ⟨hΓ, hρ, _hA, _hne⟩ := native_chart_coefficients hg α
  have hsub := Set.prod_mono hKT hOs
  have hρb : MemLp ρ ∞ μ := coefficient_jet_bounded_on_cylinder
    hO.measurableSet hOc hΓ hsub hρ []
  have hrt : MemLp (fun p => fderiv ℝ ρ p (jetDirection none)) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub hρ [none]
  let Mr := scalarLpMultiplier hρb
  let Mt := scalarLpMultiplier hrt
  obtain ⟨Nh, hNh, hlocal⟩ := native_local_regularity_packet g₀ hg hac hcd hdb hKT
    hb hpde α hO hOc hOs hO₀ hO₀O
  let Cjet : ℝ := ∑ k ∈ Finset.range 2,
    (Fintype.card (Fin k → JetDirection (Module.finrank ℝ E)) : ℝ)
  let Cs := 2 * (‖Mr‖ ^ 2 + ‖Mt‖ ^ 2)
  have hCjet : 0 ≤ Cjet := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hCs : 0 ≤ Cs := by positivity
  refine ⟨(Cjet + 1) * (1 + Nh * (Cs + 1)), by positivity, ?_⟩
  intro U D HJ hD hweak _hHJ
  let S := Mr (HJ []) + Mt U
  have hS : S =ᵐ[μ] fun p => ρ p * HJ [] p + fderiv ℝ ρ p (jetDirection none) * U p := by
    filter_upwards [Lp.coeFn_add (Mr (HJ [])) (Mt U), scalarLpMultiplier_coeFn hρb (HJ []),
      scalarLpMultiplier_coeFn hrt U] with p hp hr ht
    exact hp.trans (congrArg₂ (· + ·) hr ht)
  have hw : WeightedChartEquation μ (Ioo a b ×ˢ O) ρ A U D S := by
    intro φ hφ hc hs
    refine (hweak φ hφ hc hs).trans ?_
    congr 1
    exact integral_congr_ae (hS.symm.mono fun p hp => congrArg (· * φ p) hp)
  obtain ⟨Hess, Dt, hreg, hH, htime, hTf⟩ := hlocal U S D hD hw
  have hs (i) := smaller_weak_partial
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl) hO₀
    (subset_closure.trans hO₀O) U (D i) i (product_spatial_derivative_ae U (D i) i (hD i))
  let J := firstJet (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
  have hJ := firstJet_weak (smallerLp hle U) Dt (fun i => smallerLp hle (D i)) htime
    (fun i => product_weak_derivative_of_slice i (hs i))
  have hclosed : ∀ᵐ p ∂μ₀, p ∈ Icc a b ×ˢ closure O := by
    apply ae_mono hle
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod isClosed_closure.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact ⟨ht, subset_closure hy⟩
  have hTf₀ : Dt =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * Hess i j p) +
      (∑ i, bvec i p * smallerLp hle (D i) p) + smallerLp hle (HJ []) p := by
    filter_upwards [hTf, smallerLp_coeFn hle S, ae_mono hle hS,
      smallerLp_coeFn hle U, smallerLp_coeFn hle (HJ []), hclosed] with p ht hs₀ hs hu hh hp
    rw [ht, hs₀, hs, hu, hh]
    have hn : ρ p ≠ 0 := (densityOnEuclid_pos (g p.1) α (hOs hp.2)).ne'
    dsimp only [B, bvec, ρ, A, jetDirection] at hn ⊢
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    field_simp
    ring
  refine ⟨hle, J, fun _ => Hess, ?_, ?_⟩
  · refine ⟨hJ, fun _ => rfl, ?_, hTf₀⟩
    intro w hw i j
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact hH i j
  · let Z := ‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq 0 HJ
    have hDn : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hUn : ‖U‖ ^ 2 ≤ Z := by
      dsimp only [Z]; linarith only [hDn, productJetNormSq_nonneg 0 HJ]
    have hHn : ‖HJ []‖ ^ 2 ≤ Z := by
      have hh := word_norm_sq_le_productJetNormSq HJ [] (by simp : [].length ≤ 0)
      dsimp only [Z]; linarith only [hh, hDn, sq_nonneg ‖U‖]
    have hSn : ‖S‖ ^ 2 ≤ Cs * Z := by
      have hn : ‖S‖ ≤ ‖Mr‖ * ‖HJ []‖ + ‖Mt‖ * ‖U‖ :=
        (norm_add_le _ _).trans (add_le_add (Mr.le_opNorm _) (Mt.le_opNorm _))
      have hsq := pow_le_pow_left₀ (norm_nonneg S) hn 2
      have h₁ := mul_le_mul_of_nonneg_left hHn (sq_nonneg ‖Mr‖)
      have h₂ := mul_le_mul_of_nonneg_left hUn (sq_nonneg ‖Mt‖)
      dsimp only [Cs]
      nlinarith only [hsq, h₁, h₂, sq_nonneg (‖Mr‖ * ‖HJ []‖ - ‖Mt‖ * ‖U‖)]
    have hbase : ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2 ≤ Z :=
      le_add_of_nonneg_right (productJetNormSq_nonneg 0 HJ)
    have hregZ : ‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤ (Nh * (Cs + 1)) * Z := by
      calc
        _ ≤ Nh * (‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := hreg
        _ ≤ Nh * (Cs * Z + Z) := mul_le_mul_of_nonneg_left
          (by linarith only [hSn, hbase]) hNh
        _ = _ := by ring
    have hrestr : ‖smallerLp hle U‖ ^ 2 + ∑ i, ‖smallerLp hle (D i)‖ ^ 2 ≤ Z :=
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2)
        (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (D i)) 2)).trans hbase
    have hHpos : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hj := firstJet_norm_bound 1 (smallerLp hle U) Dt (fun i => smallerLp hle (D i))
    have htop : productJetNormSq 1 J + ∑ i, ∑ j, ‖Hess i j‖ ^ 2 ≤
        (Cjet + 1) * (1 + Nh * (Cs + 1)) * Z := by
      have hmid : ‖smallerLp hle U‖ ^ 2 + ‖Dt‖ ^ 2 +
          (∑ i, ‖smallerLp hle (D i)‖ ^ 2) ≤ (1 + Nh * (Cs + 1)) * Z := by
        nlinarith only [hrestr, hregZ, hHpos]
      have ht := hj.trans (mul_le_mul_of_nonneg_left hmid hCjet)
      have hHupper : (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ (1 + Nh * (Cs + 1)) * Z := by
        have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _) hDn)
          (productJetNormSq_nonneg 0 HJ)
        nlinarith only [hregZ, sq_nonneg ‖Dt‖, hZ]
      exact (add_le_add ht hHupper).trans_eq (by ring)
    simpa only [Z, productJetNormSq, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Fintype.sum_unique, List.ofFn_zero] using htop

private lemma product_weak_jet_restrict {n m : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    {K Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω₀ ⊆ Ω) (hK : Ω₀ ⊆ K)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2 μ}
    (hJ : HasProductWeakJet m μ Ω u J) :
    HasProductWeakJet m ν Ω₀ u (fun w => smallerLp hle (J w)) := by
  refine ⟨(smallerLp_coeFn hle (J [])).trans (ae_mono hle hJ.1), ?_⟩
  intro w hw d
  have hh := product_weak_derivative_restrict hΩ hK (hJ.2 w hw d)
  rw [← hν] at hh
  exact product_weak_derivative_congr hh (smallerLp_coeFn hle (J w)).symm
    (smallerLp_coeFn hle (J (d :: w))).symm

private lemma normalized_chart_equation_restrict {n : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    {K Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω₀ ⊆ Ω) (hK : Ω₀ ⊆ K)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (hw : NormalizedChartEquation μ Ω ρ A U D H) :
    NormalizedChartEquation ν Ω₀ ρ A (smallerLp hle U)
      (fun i => smallerLp hle (D i)) (smallerLp hle H) := by
  intro φ hφ hc hs
  have hd (v) : tsupport (fun p => fderiv ℝ φ p v) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ v).trans (hs.trans hK)
  rw [smallerLp_weighted_integral hle hν U ρ _ (hd (jetDirection none))]
  simp_rw [smallerLp_weighted_integral hle hν (D _) (A _ _) _ (hd _)]
  have hsource :
      (∫ p, (ρ p * smallerLp hle H p + fderiv ℝ ρ p (jetDirection none) *
        smallerLp hle U p) * φ p ∂ν) =
      ∫ p, (ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂μ := by
    calc
      _ = ∫ p, (ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂ν := by
        apply integral_congr_ae
        filter_upwards [smallerLp_coeFn hle H, smallerLp_coeFn hle U] with p hh hu
        rw [hh, hu]
      _ = _ := by
        rw [hν]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro p hp
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hp (hK (hs hm))), mul_zero]
  rw [hsource]
  exact hw φ hφ hc (hs.trans hΩ)

private lemma localJetPacket_restrict {n m : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    {K Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω₀ ⊆ Ω) (hK : Ω₀ ⊆ K)
    {U H : Lp ℝ 2 μ} {D : Fin n → Lp ℝ 2 μ}
    {B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2 μ}
    {Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ}
    (hj : LocalJetPacket m μ Ω U H D B b J Hess) :
    LocalJetPacket m ν Ω₀ (smallerLp hle U) (smallerLp hle H)
      (fun i => smallerLp hle (D i)) B b (fun w => smallerLp hle (J w))
      (fun w i j => smallerLp hle (Hess w i j)) := by
  have hweak := product_weak_jet_restrict hle hν hΩ hK hj.1
  refine ⟨⟨hweak.1.trans (smallerLp_coeFn hle U).symm, hweak.2⟩,
    fun i => congrArg (smallerLp hle) (hj.2.1 i), ?_, ?_⟩
  · intro w hw i j
    have hh := product_weak_derivative_restrict hΩ hK (hj.2.2.1 w hw i j)
    rw [← hν] at hh
    exact product_weak_derivative_congr hh (smallerLp_coeFn hle (J (some i :: w))).symm
      (smallerLp_coeFn hle (Hess w i j)).symm
  · filter_upwards [smallerLp_coeFn hle (J [none]), ae_mono hle hj.2.2.2,
      smallerLp_coeFn hle H, ae_all_iff.mpr (fun i => smallerLp_coeFn hle (D i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => smallerLp_coeFn hle (Hess [] i j)))]
      with p ht hp hh hd hs
    simpa only [ht, hh, hd, hs] using hp

private lemma smallerLp_comp {Z : Type*} [MeasurableSpace Z]
    {μ ν κ : Measure Z} (hν : ν ≤ μ) (hκ : κ ≤ ν) (U : Lp ℝ 2 μ) :
    smallerLp hκ (smallerLp hν U) = smallerLp (hκ.trans hν) U := by
  apply Lp.ext
  filter_upwards [smallerLp_coeFn hκ (smallerLp hν U),
    ae_mono hκ (smallerLp_coeFn hν U), smallerLp_coeFn (hκ.trans hν) U] with p h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

private lemma product_measure_ae_interior {n : ℕ} {a b : ℝ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : MeasurableSet O) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O), p ∈ Ioo a b ×ˢ O := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod hO)).mpr
  have ht : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht] with t ht
  filter_upwards [ae_restrict_mem hO] with y hy
  exact ⟨ht, hy⟩

private lemma directional_source_family {n : ℕ} {a b : ℝ}
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOc : IsCompact (closure O))
    {Γ : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΓ : IsOpen Γ)
    (hsub : Icc a b ×ˢ closure O ⊆ Γ)
    {ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Γ) (hne : ∀ p ∈ Γ, ρ p ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Γ) (m : ℕ) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let Ω := Ioo a b ×ˢ O
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
      (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ),
      HasProductWeakJet (m + 1) μ Ω (J []) J →
      HasProductWeakJet (m + 1) μ Ω (HJ []) HJ →
      (∀ w, w.length ≤ m → ∀ i j,
        HasProductWeakDerivative μ Ω (Hess w i j) (J (some i :: w)) (some j)) →
      ∃ NJ : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ,
        (∀ d, HasProductWeakJet m μ Ω (NJ d []) (NJ d)) ∧
        (∀ d, productJetNormSq m (NJ d) ≤ C *
          (productJetNormSq (m + 1) HJ + productJetNormSq (m + 1) J +
            ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j))) ∧
        ∀ d, NJ d [] =ᵐ[μ] fun p => HJ [d] p +
          ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * HJ [] p +
          (∑ i, ∑ j,
            (((ρ p)⁻¹ * fderiv ℝ (A i j) p (jetDirection d)) * Hess [] i j p +
              ((ρ p)⁻¹ * fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
                (jetDirection (some j))) * J [some i] p)) -
          ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * J [none] p := by
  intro μ Ω
  let q := fun d p => (ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)
  let da := fun d i j p => (ρ p)⁻¹ * fderiv ℝ (A i j) p (jetDirection d)
  let dax := fun d i j p => (ρ p)⁻¹ *
    fderiv ℝ (fun r => fderiv ℝ (A i j) r (jetDirection d)) p (jetDirection (some j))
  have hqs (d) : ContDiffOn ℝ ∞ (q d) Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ hρ [d])
  have hdas (d i j) : ContDiffOn ℝ ∞ (da d i j) Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ (hA i j) [d])
  have hdaxs (d i j) : ContDiffOn ℝ ∞ (dax d i j) Γ :=
    (hρ.inv hne).mul (coefficient_jet_smooth hΓ (hA i j) [some j, d])
  have hq (d w) : MemLp (coefficientJet (q d) w) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub (hqs d) w
  have hda (d i j w) : MemLp (coefficientJet (da d i j) w) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub (hdas d i j) w
  have hdax (d i j w) : MemLp (coefficientJet (dax d i j) w) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hsub (hdaxs d i j) w
  have hbnd (d) := derivedSourceJet_bound (q d) (da d) (dax d) (hq d) (hda d) (hdax d) m
  choose C hC hbound using hbnd
  refine ⟨∑ d, C d, Finset.sum_nonneg fun d _ => hC d, ?_⟩
  intro J HJ Hess hJ hHJ hH
  let NJ := fun d => derivedSourceJet (q d) (da d) (dax d) (hq d) (hda d) (hdax d) J HJ Hess d
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hO
  have hΩsub : Ω ⊆ Γ := (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have hμΩ : ∀ᵐ p ∂μ, p ∈ Ω := product_measure_ae_interior hO.measurableSet
  have hderiv (d) := derivedSourceJet_weak hΩ hμΩ (q d) (da d) (dax d)
    (hq d) (hda d) (hdax d) ((hqs d).mono hΩsub)
    (fun i j => (hdas d i j).mono hΩsub) (fun i j => (hdaxs d i j).mono hΩsub)
    J HJ Hess hJ hHJ (fun i j => hessian_jet_weak hΩ hμΩ J Hess hJ hH i j) d
  refine ⟨NJ, fun d => product_weak_jet_of_self (hderiv d), ?_, fun d => (hderiv d).1⟩
  intro d
  exact (hbound d J HJ Hess d).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun d _ => hC d) (Finset.mem_univ d))
    (add_nonneg (add_nonneg (productJetNormSq_nonneg _ _) (productJetNormSq_nonneg _ _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _)))

private def wordCount (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (Fintype.card (Fin k → JetDirection n) : ℝ)

private lemma wordCount_nonneg (n m : ℕ) : 0 ≤ wordCount n m :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma lastJet_packet_norm_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (U : Lp ℝ 2 μ) (H₀ : Fin n → Fin n → Lp ℝ 2 μ)
    (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (HC : JetDirection n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) :
    productJetNormSq (m + 2) (lastJet U C) +
        (∑ i, ∑ j, productJetNormSq (m + 1)
          (lastJet (H₀ i j) (fun d w => HC d w i j))) ≤
      (wordCount n (m + 2) + wordCount n (m + 1)) *
        (‖U‖ ^ 2 + (∑ i, ∑ j, ‖H₀ i j‖ ^ 2) +
          ∑ d, (productJetNormSq (m + 1) (C d) +
            ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j))) := by
  let Z := ‖U‖ ^ 2 + (∑ i, ∑ j, ‖H₀ i j‖ ^ 2) +
    ∑ d, (productJetNormSq (m + 1) (C d) +
      ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j))
  have hH₀ : 0 ≤ ∑ i, ∑ j, ‖H₀ i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ ∑ d, productJetNormSq (m + 1) (C d) :=
    Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _
  have hHC : 0 ≤ ∑ d, ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _
  have hCJ : ‖U‖ ^ 2 + ∑ d, productJetNormSq (m + 1) (C d) ≤ Z := by
    dsimp only [Z]
    rw [Finset.sum_add_distrib]
    linarith only [hH₀, hHC]
  have hJ : productJetNormSq (m + 2) (lastJet U C) ≤ wordCount n (m + 2) * Z := by
    simpa only [wordCount, Nat.add_assoc] using
      (lastJet_norm_bound (m := m + 1) U C).trans
        (mul_le_mul_of_nonneg_left hCJ (wordCount_nonneg n (m + 2)))
  have hCH : (∑ i, ∑ j, ‖H₀ i j‖ ^ 2) +
      (∑ i, ∑ j, ∑ d, productJetNormSq m (fun w => HC d w i j)) ≤ Z := by
    have he : (∑ i, ∑ j, ∑ d, productJetNormSq m (fun w => HC d w i j)) =
        ∑ d, ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j) := by
      calc
        _ = ∑ i, ∑ d, ∑ j, productJetNormSq m (fun w => HC d w i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [he]
    dsimp only [Z]
    rw [Finset.sum_add_distrib]
    linarith only [hC, sq_nonneg ‖U‖]
  have hH : (∑ i, ∑ j, productJetNormSq (m + 1)
      (lastJet (H₀ i j) (fun d w => HC d w i j))) ≤ wordCount n (m + 1) * Z := by
    calc
      _ ≤ ∑ i, ∑ j, wordCount n (m + 1) *
          (‖H₀ i j‖ ^ 2 + ∑ d, productJetNormSq m (fun w => HC d w i j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          lastJet_norm_bound (H₀ i j) (fun d w => HC d w i j)
      _ = wordCount n (m + 1) * ((∑ i, ∑ j, ‖H₀ i j‖ ^ 2) +
          ∑ i, ∑ j, ∑ d, productJetNormSq m (fun w => HC d w i j)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCH (wordCount_nonneg _ _)
  exact (add_le_add hJ hH).trans_eq (by rw [add_mul])

private lemma hessian_column_root_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) (i : Fin n) :
    (∑ j, ‖Hess [] j i‖ ^ 2) ≤ ∑ j, ∑ k, productJetNormSq m (fun w => Hess w j k) := by
  apply Finset.sum_le_sum
  intro j _
  exact (word_norm_sq_le_productJetNormSq (m := m) (fun w => Hess w j i) [] (by simp)).trans
    (Finset.single_le_sum (s := Finset.univ)
      (f := fun k => productJetNormSq m (fun w => Hess w j k))
      (fun _ _ => productJetNormSq_nonneg _ _) (Finset.mem_univ i))

private lemma hessian_root_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) :
    (∑ i, ∑ j, ‖Hess [] i j‖ ^ 2) ≤ ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j) :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    word_norm_sq_le_productJetNormSq (m := m) (fun w => Hess w i j) [] (by simp)

private lemma normalized_chart_equation_congr {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {U U' H H' : Lp ℝ 2 μ} {D D' : Fin n → Lp ℝ 2 μ}
    (hu : U = U') (hh : H = H') (hd : ∀ i, D i = D' i)
    (hw : NormalizedChartEquation μ Ω ρ A U D H) :
    NormalizedChartEquation μ Ω ρ A U' D' H' := by
  subst U'; subst H'
  have he : D = D' := funext hd
  rwa [← he]

private lemma jet_direction_equation {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hne : ∀ p ∈ Ω, ρ p ≠ 0) (hρb : ∀ w, MemLp (coefficientJet ρ w) ∞ μ)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet (m + 1) μ Ω (J []) J)
    (hHJ : HasProductWeakJet (m + 1) μ Ω (HJ []) HJ)
    (hHess : ∀ i j, HasProductWeakDerivative μ Ω (Hess [] i j) (J [some i]) (some j))
    (hbase : NormalizedChartEquation μ Ω ρ A (J []) (fun i => J [some i]) (HJ []))
    (d : JetDirection n) (G : Fin n → Lp ℝ 2 μ) (N : Lp ℝ 2 μ)
    (hG : ∀ i, HasProductWeakDerivative μ Ω (G i) (J [some i]) d)
    (hN : N =ᵐ[μ] fun p => HJ [d] p +
      ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * HJ [] p +
      (∑ i, ∑ j,
        (((ρ p)⁻¹ * fderiv ℝ (A i j) p (jetDirection d)) * Hess [] i j p +
          ((ρ p)⁻¹ * fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
            (jetDirection (some j))) * J [some i] p)) -
      ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * J [none] p) :
    (∀ i, HasProductWeakDerivative μ Ω (G i) (J [d]) (some i)) ∧
      NormalizedChartEquation μ Ω ρ A (J [d]) G N := by
  have hfirst (e) := hJ.2 [] (by simp) e
  refine ⟨fun i => product_weak_derivative_comm (hfirst (some i)) (hfirst d) (hG i), ?_⟩
  exact normalized_derivative_equation hΩ hμΩ ρ A d hρ hA hne
    (hρb []) (hρb [d]) (hρb [none]) (hρb [d, none])
    (J []) (J [d]) (J [none]) (HJ []) (HJ [d]) N
    (fun i => J [some i]) G (Hess []) (hfirst d) (hfirst none) hG hHess
    (hHJ.2 [] (by simp) d) hN hbase

private lemma localJetPacket_next {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U H : Lp ℝ 2 μ} {D : Fin n → Lp ℝ 2 μ}
    {B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {J : List (JetDirection n) → Lp ℝ 2 μ}
    {Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ}
    (hJ : LocalJetPacket m μ Ω U H D B b J Hess)
    (C : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (HC : JetDirection n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hC : ∀ d, HasProductWeakJet (m + 1) μ Ω (J [d]) (C d))
    (hHC : ∀ d w, w.length ≤ m → ∀ i j,
      HasProductWeakDerivative μ Ω (HC d w i j) (C d (some i :: w)) (some j)) :
    LocalJetPacket (m + 1) μ Ω U H D B b (lastJet U C)
      (fun w i j => lastJet (Hess [] i j) (fun d z => HC d z i j) w) := by
  have hD (d) : HasProductWeakDerivative μ Ω (J [d]) U d :=
    product_weak_derivative_congr (hJ.1.2 [] (by simp) d) hJ.1.1 EventuallyEq.rfl
  refine ⟨lastJet_weak U (fun d => J [d]) C hD hC, ?_,
    lastJet_hessian U (fun d => J [d]) (Hess []) C HC
      (fun i j => hJ.2.2.1 [] (by simp) i j) (fun d => (hC d).1) hHC, ?_⟩
  · intro i
    rw [show [some i] = [] ++ [some i] from rfl, lastJet_snoc]
    exact (Lp.ext (hC (some i)).1).trans (hJ.2.1 i)
  · rw [show [none] = [] ++ [none] from rfl, lastJet_snoc]
    exact (hC none).1.trans hJ.2.2.2

private def FixedJetEstimate {n : ℕ} (m : ℕ)
    (μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))) (hle : ν ≤ μ)
    (Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ) : Prop :=
  ∀ (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (HJ : List (JetDirection n) → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ Ω (D i) U (some i)) →
    NormalizedChartEquation μ Ω ρ A U D (HJ []) →
    HasProductWeakJet m μ Ω (HJ []) HJ →
    ∃ J : List (JetDirection n) → Lp ℝ 2 ν,
    ∃ Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 ν,
      LocalJetPacket m ν Ω₀ (smallerLp hle U) (smallerLp hle (HJ []))
        (fun i => smallerLp hle (D i)) B b J Hess ∧
      productJetNormSq (m + 1) J + (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤
        N * (‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq m HJ)

private lemma jet_root_input_bound {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) (i : Fin n) :
    ‖J [some i]‖ ^ 2 + (∑ j, ‖Hess [] j i‖ ^ 2) ≤
      productJetNormSq (m + 1) J + ∑ j, ∑ k, productJetNormSq m (fun w => Hess w j k) :=
  add_le_add (word_norm_sq_le_productJetNormSq J [some i] (by simp))
    (hessian_column_root_bound Hess i)

private lemma spatial_children {n m : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hle : ν ≤ μ)
    {Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {A B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {N Z : ℝ} (hN : 0 ≤ N)
    (hest : FixedJetEstimate m μ ν hle Ω Ω₀ ρ A B b N)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (NJ : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (hNJ : ∀ d, HasProductWeakJet m μ Ω (NJ d []) (NJ d))
    (hderiv : ∀ i,
      (∀ j, HasProductWeakDerivative μ Ω (Hess [] j i) (J [some i]) (some j)) ∧
        NormalizedChartEquation μ Ω ρ A (J [some i]) (fun j => Hess [] j i) (NJ (some i) []))
    (hZ : productJetNormSq (m + 1) J +
      (∑ j, ∑ k, productJetNormSq m (fun w => Hess w j k)) ≤ Z)
    (hNZ : ∀ d, productJetNormSq m (NJ d) ≤ Z) :
    ∃ C : Fin n → List (JetDirection n) → Lp ℝ 2 ν,
    ∃ HC : Fin n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 ν,
      (∀ i, LocalJetPacket m ν Ω₀ (smallerLp hle (J [some i]))
        (smallerLp hle (NJ (some i) [])) (fun j => smallerLp hle (Hess [] j i)) B b (C i) (HC i)) ∧
      ∀ i, productJetNormSq (m + 1) (C i) +
        (∑ j, ∑ k, productJetNormSq m (fun w => HC i w j k)) ≤ (2 * N) * Z := by
  have hex (i) := hest (J [some i]) (fun j => Hess [] j i) (NJ (some i))
    (hderiv i).1 (hderiv i).2 (hNJ (some i))
  choose C HC hpack hbound using hex
  refine ⟨C, HC, hpack, ?_⟩
  intro i
  calc
    _ ≤ N * (‖J [some i]‖ ^ 2 + (∑ j, ‖Hess [] j i‖ ^ 2) +
        productJetNormSq m (NJ (some i))) := hbound i
    _ ≤ N * (Z + Z) := mul_le_mul_of_nonneg_left
      (add_le_add ((jet_root_input_bound J Hess i).trans hZ) (hNZ (some i))) hN
    _ = _ := by ring

private lemma jet_spatial_time_norm {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (C : Fin n → List (JetDirection n) → Lp ℝ 2 μ)
    (HC : Fin n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    {N Z : ℝ}
    (hC : ∀ i, productJetNormSq (m + 1) (C i) +
      (∑ j, ∑ k, productJetNormSq m (fun w => HC i w j k)) ≤ N * Z) :
    (∑ i, ‖C i [none]‖ ^ 2) ≤ (n : ℝ) * N * Z := by
  calc
    _ ≤ ∑ i : Fin n, N * Z := by
      apply Finset.sum_le_sum
      intro i _
      exact (word_norm_sq_le_productJetNormSq (C i) [none] (by simp)).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _)).trans (hC i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private def JetDirectionalEquations {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (NJ : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ) : Prop :=
  ∀ d (G : Fin n → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ Ω (G i) (J [some i]) d) →
    (∀ i, HasProductWeakDerivative μ Ω (G i) (J [d]) (some i)) ∧
      NormalizedChartEquation μ Ω ρ A (J [d]) G (NJ d [])

private lemma jet_next_from_estimates {n m : ℕ}
    {μ ν κ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hνμ : ν ≤ μ) (hκν : κ ≤ ν)
    {K L Ω Ω₁ Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hκ : κ = ν.restrict L)
    (hΩ₁ : Ω₁ ⊆ Ω) (hK : Ω₁ ⊆ K) (hΩ₀ : Ω₀ ⊆ Ω₁) (hL : Ω₀ ⊆ L)
    {ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {A B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {N₁ N₀ Z : ℝ} (hN₁ : 0 ≤ N₁) (hN₀ : 0 ≤ N₀)
    (hest₁ : FixedJetEstimate m μ ν hνμ Ω Ω₁ ρ A B b N₁)
    (hest₀ : FixedJetEstimate m ν κ hκν Ω₁ Ω₀ ρ A B b N₀)
    (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (NJ : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (hpack : LocalJetPacket m μ Ω U H D B b J Hess)
    (hNJ : ∀ d, HasProductWeakJet m μ Ω (NJ d []) (NJ d))
    (hdir : JetDirectionalEquations μ Ω ρ A J NJ)
    (hdirν : JetDirectionalEquations ν Ω₁ ρ A (fun w => smallerLp hνμ (J w))
      (fun d w => smallerLp hνμ (NJ d w)))
    (hZ : productJetNormSq (m + 1) J +
      (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤ Z)
    (hNZ : ∀ d, productJetNormSq m (NJ d) ≤ Z) :
    ∃ C : List (JetDirection n) → Lp ℝ 2 κ,
    ∃ HC : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 κ,
      LocalJetPacket (m + 1) κ Ω₀ (smallerLp hκν (smallerLp hνμ U))
        (smallerLp hκν (smallerLp hνμ H))
        (fun i => smallerLp hκν (smallerLp hνμ (D i))) B b C HC ∧
      productJetNormSq (m + 2) C +
        (∑ i, ∑ j, productJetNormSq (m + 1) (fun w => HC w i j)) ≤
        (wordCount n (m + 2) + wordCount n (m + 1)) *
          (1 + (n : ℝ) * (2 * N₁) + N₀ * (2 + (n : ℝ) * (2 * N₁))) * Z := by
  obtain ⟨Cs, HCs, hCs, hCsN⟩ := spatial_children hνμ hN₁ hest₁ J Hess NJ hNJ
    (fun i => hdir (some i) (fun j => Hess [] j i)
      (fun j => hpack.2.2.1 [] (by simp) j i)) hZ hNZ
  let Jν := fun w => smallerLp hνμ (J w)
  let NJν := fun d w => smallerLp hνμ (NJ d w)
  have hpackν := localJetPacket_restrict hνμ hν hΩ₁ hK hpack
  have hNJν (d) : HasProductWeakJet m ν Ω₁ (NJν d []) (NJν d) := by
    have hh := product_weak_jet_restrict hνμ hν hΩ₁ hK (hNJ d)
    exact ⟨hh.1.trans (smallerLp_coeFn hνμ (NJ d [])).symm, hh.2⟩
  have hGt (i) : HasProductWeakDerivative ν Ω₁ (Cs i [none]) (Jν [some i]) none :=
    product_weak_derivative_congr ((hCs i).1.2 [] (by simp) none) (hCs i).1.1 EventuallyEq.rfl
  obtain ⟨hG, hwt⟩ := hdirν none (fun i => Cs i [none]) hGt
  obtain ⟨Ct, HCt, hCt, hCtN⟩ := hest₀ (Jν [none]) (fun i => Cs i [none]) (NJν none)
    hG hwt (hNJν none)
  have hHnonneg : 0 ≤ ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => productJetNormSq_nonneg _ _
  have hJZ : productJetNormSq (m + 1) J ≤ Z :=
    (le_add_of_nonneg_right hHnonneg).trans hZ
  have hWt : ‖Jν [none]‖ ^ 2 ≤ Z :=
    (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hνμ (J [none])) 2).trans
      ((word_norm_sq_le_productJetNormSq J [none] (by simp)).trans hJZ)
  have hGtN := jet_spatial_time_norm Cs HCs hCsN
  have hNt : productJetNormSq m (NJν none) ≤ Z :=
    (productJetNormSq_restrict_le m hνμ (NJ none)).trans (hNZ none)
  have hTN : productJetNormSq (m + 1) Ct +
      (∑ i, ∑ j, productJetNormSq m (fun w => HCt w i j)) ≤
      (N₀ * (2 + (n : ℝ) * (2 * N₁))) * Z := by
    calc
      _ ≤ N₀ * (‖Jν [none]‖ ^ 2 + (∑ i, ‖Cs i [none]‖ ^ 2) +
          productJetNormSq m (NJν none)) := hCtN
      _ ≤ N₀ * (Z + ((n : ℝ) * (2 * N₁)) * Z + Z) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hWt hGtN) hNt) hN₀
      _ = _ := by ring
  let C : JetDirection n → List (JetDirection n) → Lp ℝ 2 κ
    | none => Ct
    | some i => fun w => smallerLp hκν (Cs i w)
  let HC : JetDirection n → List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 κ
    | none => HCt
    | some i => fun w j k => smallerLp hκν (HCs i w j k)
  let J₀ := fun w => smallerLp hκν (Jν w)
  let H₀ := fun w i j => smallerLp hκν (smallerLp hνμ (Hess w i j))
  have hp₀ := localJetPacket_restrict hκν hκ hΩ₀ hL hpackν
  have hc (d) : HasProductWeakJet (m + 1) κ Ω₀ (J₀ [d]) (C d) := by
    cases d with
    | none => exact hCt.1
    | some i =>
        have hh := product_weak_jet_restrict hκν hκ hΩ₀ hL (hCs i).1
        exact ⟨hh.1.trans (smallerLp_coeFn hκν (Jν [some i])).symm, hh.2⟩
  have hhc (d w) (hw : w.length ≤ m) (i j) :
      HasProductWeakDerivative κ Ω₀ (HC d w i j) (C d (some i :: w)) (some j) := by
    cases d with
    | none => exact hCt.2.2.1 w hw i j
    | some k => exact (localJetPacket_restrict hκν hκ hΩ₀ hL (hCs k)).2.2.1 w hw i j
  let U₀ := smallerLp hκν (smallerLp hνμ U)
  refine ⟨lastJet U₀ C, fun w i j => lastJet (H₀ [] i j) (fun d z => HC d z i j) w,
    localJetPacket_next hp₀ C HC hc hhc, ?_⟩
  have hU : ‖U₀‖ ^ 2 ≤ ‖J []‖ ^ 2 := by
    have he : J [] = U := Lp.ext hpack.1.1
    rw [he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hκν _) 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hνμ U) 2)
  have hH : (∑ i, ∑ j, ‖H₀ [] i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖Hess [] i j‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hκν _) 2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hνμ (Hess [] i j)) 2)
  have hroot : ‖U₀‖ ^ 2 + (∑ i, ∑ j, ‖H₀ [] i j‖ ^ 2) ≤ Z :=
    (add_le_add hU hH).trans ((add_le_add
      (word_norm_sq_le_productJetNormSq (m := m + 1) J [] (by simp))
      (hessian_root_bound Hess)).trans hZ)
  have hsN (i) : productJetNormSq (m + 1) (C (some i)) +
      (∑ j, ∑ k, productJetNormSq m (fun w => HC (some i) w j k)) ≤ (2 * N₁) * Z :=
    (add_le_add (productJetNormSq_restrict_le (m + 1) hκν (Cs i))
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        productJetNormSq_restrict_le m hκν (fun w => HCs i w j k))).trans (hCsN i)
  have hsum : (∑ d, (productJetNormSq (m + 1) (C d) +
      ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j))) ≤
      ((n : ℝ) * (2 * N₁) + N₀ * (2 + (n : ℝ) * (2 * N₁))) * Z := by
    rw [Fintype.sum_option]
    calc
      _ ≤ (N₀ * (2 + (n : ℝ) * (2 * N₁))) * Z + ∑ _i : Fin n, (2 * N₁) * Z :=
        add_le_add hTN (Finset.sum_le_sum fun i _ => hsN i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have htotal := add_le_add hroot hsum
  calc
    _ ≤ (wordCount n (m + 2) + wordCount n (m + 1)) *
        (‖U₀‖ ^ 2 + (∑ i, ∑ j, ‖H₀ [] i j‖ ^ 2) +
          ∑ d, (productJetNormSq (m + 1) (C d) +
            ∑ i, ∑ j, productJetNormSq m (fun w => HC d w i j))) :=
      lastJet_packet_norm_bound U₀ (H₀ []) C HC
    _ ≤ (wordCount n (m + 2) + wordCount n (m + 1)) *
        (Z + ((n : ℝ) * (2 * N₁) + N₀ * (2 + (n : ℝ) * (2 * N₁))) * Z) :=
      mul_le_mul_of_nonneg_left htotal (add_nonneg (wordCount_nonneg _ _) (wordCount_nonneg _ _))
    _ = _ := by ring

private def directionalSourceValue {n : ℕ}
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (J HJ : List (JetDirection n) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (Hess : List (JetDirection n) → Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (d : JetDirection n) (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  HJ [d] p + ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * HJ [] p +
    (∑ i, ∑ j, (((ρ p)⁻¹ * fderiv ℝ (A i j) p (jetDirection d)) * Hess [] i j p +
      ((ρ p)⁻¹ * fderiv ℝ (fun q => fderiv ℝ (A i j) q (jetDirection d)) p
        (jetDirection (some j))) * J [some i] p)) -
    ((ρ p)⁻¹ * fderiv ℝ ρ p (jetDirection d)) * J [none] p

private lemma jet_directional_equations_smaller {n m : ℕ}
    {μ ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    [IsLocallyFiniteMeasure ν] (hle : ν ≤ μ)
    {K Ω Ω₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hν : ν = μ.restrict K) (hΩ : Ω₀ ⊆ Ω) (hK : Ω₀ ⊆ K)
    (hΩ₀ : IsOpen Ω₀) (hνΩ₀ : ∀ᵐ p ∂ν, p ∈ Ω₀)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hne : ∀ p ∈ Ω, ρ p ≠ 0) (hρb : ∀ w, MemLp (coefficientJet ρ w) ∞ μ)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (NJ : JetDirection n → List (JetDirection n) → Lp ℝ 2 μ)
    (hJ : HasProductWeakJet (m + 1) μ Ω (J []) J)
    (hHJ : HasProductWeakJet (m + 1) μ Ω (HJ []) HJ)
    (hHess : ∀ i j, HasProductWeakDerivative μ Ω (Hess [] i j) (J [some i]) (some j))
    (hbase : NormalizedChartEquation μ Ω ρ A (J []) (fun i => J [some i]) (HJ []))
    (hN : ∀ d, NJ d [] =ᵐ[μ] directionalSourceValue ρ A (fun w => J w)
      (fun w => HJ w) (fun w i j => Hess w i j) d) :
    JetDirectionalEquations ν Ω₀ ρ A (fun w => smallerLp hle (J w))
      (fun d w => smallerLp hle (NJ d w)) := by
  let J₀ := fun w => smallerLp hle (J w)
  let HJ₀ := fun w => smallerLp hle (HJ w)
  let H₀ := fun w i j => smallerLp hle (Hess w i j)
  have hj := product_weak_jet_of_self (product_weak_jet_restrict hle hν hΩ hK hJ)
  have hhj := product_weak_jet_of_self (product_weak_jet_restrict hle hν hΩ hK hHJ)
  have hh (i j) : HasProductWeakDerivative ν Ω₀ (H₀ [] i j) (J₀ [some i]) (some j) := by
    have he := product_weak_derivative_restrict hΩ hK (hHess i j)
    rw [← hν] at he
    exact product_weak_derivative_congr he (smallerLp_coeFn hle (J [some i])).symm
      (smallerLp_coeFn hle (Hess [] i j)).symm
  have hw := normalized_chart_equation_restrict hle hν hΩ hK ρ A (J []) (HJ [])
    (fun i => J [some i]) hbase
  have hcJ : ∀ᵐ p ∂ν, ∀ w, J₀ w p = J w p :=
    ae_all_iff.2 fun w => smallerLp_coeFn hle (J w)
  have hcHJ : ∀ᵐ p ∂ν, ∀ w, HJ₀ w p = HJ w p :=
    ae_all_iff.2 fun w => smallerLp_coeFn hle (HJ w)
  have hcH : ∀ᵐ p ∂ν, ∀ w i j, H₀ w i j p = Hess w i j p :=
    ae_all_iff.2 fun w => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      smallerLp_coeFn hle (Hess w i j)
  have hn (d) : smallerLp hle (NJ d []) =ᵐ[ν]
      directionalSourceValue ρ A (fun w => J₀ w) (fun w => HJ₀ w) (fun w i j => H₀ w i j) d := by
    filter_upwards [smallerLp_coeFn hle (NJ d []), ae_mono hle (hN d), hcJ, hcHJ, hcH]
      with p hp hn hjp hhjp hhp
    rw [hp, hn]
    simp only [directionalSourceValue, hjp, hhjp, hhp]
  intro d G hG
  exact jet_direction_equation hΩ₀ hνΩ₀ ρ A (hρ.mono hΩ) (fun i j => (hA i j).mono hΩ)
    (fun p hp => hne p (hΩ hp)) (fun w => (hρb w).mono_measure hle)
    J₀ HJ₀ H₀ hj hhj hh hw d G (smallerLp hle (NJ d [])) hG (hn d)

omit [SigmaCompactSpace M] in
private lemma local_jet_estimate_succ {m : ℕ} (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (ih : LocalJetEstimate m g₀ g T) : LocalJetEstimate (m + 1) g₀ g T := by
  classical
  intro hg a b c d hac hcd hdb hKT C hb hpde α O O₀ hO hOc hOs hO₀ hO₀O μ μ₀ ρ A B bvec
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  obtain ⟨O₂, hO₂, h02, h2O, hO₂c⟩ := exists_open_between_and_isCompact_closure hO₀c hO hO₀O
  obtain ⟨O₁, hO₁, h21, h1O, hO₁c⟩ := exists_open_between_and_isCompact_closure hO₂c hO h2O
  let a₁ := (a + c) / 2
  let a₂ := (a₁ + c) / 2
  let b₁ := (d + b) / 2
  let b₂ := (d + b₁) / 2
  have haa₁ : a < a₁ := by dsimp only [a₁]; linarith only [hac]
  have ha₁a₂ : a₁ < a₂ := by dsimp only [a₂, a₁]; linarith only [hac]
  have ha₂c : a₂ < c := by dsimp only [a₂, a₁]; linarith only [hac]
  have hdb₂ : d < b₂ := by dsimp only [b₂, b₁]; linarith only [hdb]
  have hb₂b₁ : b₂ < b₁ := by dsimp only [b₂, b₁]; linarith only [hdb]
  have hb₁b : b₁ < b := by dsimp only [b₁]; linarith only [hdb]
  have ha₁b₁ := ha₁a₂.trans (ha₂c.trans (hcd.trans (hdb₂.trans hb₂b₁)))
  have ha₂b₂ := ha₂c.trans (hcd.trans hdb₂)
  have ht10 : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc haa₁.le hb₁b.le
  have ht21 : Icc a₂ b₂ ⊆ Icc a₁ b₁ := Icc_subset_Icc ha₁a₂.le hb₂b₁.le
  have ht02 : Icc c d ⊆ Icc a₂ b₂ := Icc_subset_Icc ha₂c.le hdb₂.le
  have hx10 : O₁ ⊆ O := subset_closure.trans h1O
  have hx21 : O₂ ⊆ O₁ := subset_closure.trans h21
  have hx02 : O₀ ⊆ O₂ := subset_closure.trans h02
  have hO₁s : closure O₁ ⊆ Chart.chartTargetEuclid (I := I) α :=
    h1O.trans (subset_closure.trans hOs)
  have hO₂s : closure O₂ ⊆ Chart.chartTargetEuclid (I := I) α :=
    h21.trans (subset_closure.trans hO₁s)
  let μ₁ := (volume.restrict (Icc a₁ b₁)).prod (volume.restrict O₁)
  let μ₂ := (volume.restrict (Icc a₂ b₂)).prod (volume.restrict O₂)
  let Ω₁ := Ioo a₁ b₁ ×ˢ O₁
  let Ω₂ := Ioo a₂ b₂ ×ˢ O₂
  have h10 : μ₁ ≤ μ := Measure.prod_mono (Measure.restrict_mono ht10 le_rfl)
    (Measure.restrict_mono hx10 le_rfl)
  have h21μ : μ₂ ≤ μ₁ := Measure.prod_mono (Measure.restrict_mono ht21 le_rfl)
    (Measure.restrict_mono hx21 le_rfl)
  have h02μ : μ₀ ≤ μ₂ := Measure.prod_mono (Measure.restrict_mono ht02 le_rfl)
    (Measure.restrict_mono hx02 le_rfl)
  have he10 : μ₁ = μ.restrict (Icc a₁ b₁ ×ˢ O₁) := inner_product_measure ht10 hx10
  have he21 : μ₂ = μ₁.restrict (Icc a₂ b₂ ×ˢ O₂) := inner_product_measure ht21 hx21
  have he02 : μ₀ = μ₂.restrict (Icc c d ×ˢ O₀) := inner_product_measure ht02 hx02
  have ho10 : Ω₁ ⊆ Ioo a b ×ˢ O := Set.prod_mono (Ioo_subset_Ioo haa₁.le hb₁b.le) hx10
  have ho21 : Ω₂ ⊆ Ω₁ := Set.prod_mono (Ioo_subset_Ioo ha₁a₂.le hb₂b₁.le) hx21
  have ho02 : Ioo c d ×ˢ O₀ ⊆ Ω₂ := Set.prod_mono (Ioo_subset_Ioo ha₂c.le hdb₂.le) hx02
  have hk10 : Ω₁ ⊆ Icc a₁ b₁ ×ˢ O₁ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hk21 : Ω₂ ⊆ Icc a₂ b₂ ×ˢ O₂ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hk02 : Ioo c d ×ˢ O₀ ⊆ Icc c d ×ˢ O₀ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have firstEstimate := ih hg a b a₁ b₁ haa₁ ha₁b₁ hb₁b hKT C hb hpde
    α O O₁ hO hOc hOs hO₁ h1O
  obtain ⟨Np, hNp, hp⟩ := firstEstimate
  have secondEstimate := ih hg a₁ b₁ a₂ b₂ ha₁a₂ ha₂b₂ hb₂b₁ (ht10.trans hKT) C
    (fun t ht => hb t (ht10 ht)) (fun t ht => hpde t (ht10 ht))
    α O₁ O₂ hO₁ hO₁c hO₁s hO₂ h21
  obtain ⟨Ns, hNs, hs⟩ := secondEstimate
  have thirdEstimate := ih hg a₂ b₂ c d ha₂c hcd hdb₂ ((ht21.trans ht10).trans hKT) C
    (fun t ht => hb t (ht10 (ht21 ht))) (fun t ht => hpde t (ht10 (ht21 ht)))
    α O₂ O₀ hO₂ hO₂c hO₂s hO₀ h02
  obtain ⟨Nt, hNt, ht⟩ := thirdEstimate
  have hsfix : FixedJetEstimate m μ₁ μ₂ h21μ Ω₁ Ω₂ ρ A B bvec Ns := by
    intro U D HJ hd hw hh
    obtain ⟨_hle, J, Hess, hp, hn⟩ := hs U D HJ hd hw hh
    exact ⟨J, Hess, hp, hn⟩
  have htfix : FixedJetEstimate m μ₂ μ₀ h02μ Ω₂ (Ioo c d ×ˢ O₀) ρ A B bvec Nt := by
    intro U D HJ hd hw hh
    obtain ⟨_hle, J, Hess, hp, hn⟩ := ht U D HJ hd hw hh
    exact ⟨J, Hess, hp, hn⟩
  obtain ⟨hΓ, hρ, hA, hne⟩ := native_chart_coefficients hg α
  have hsub := Set.prod_mono (ht10.trans hKT) hO₁s
  have hsubΩ : Ω₁ ⊆ T.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have sourceEstimate := directional_source_family hO₁ hO₁c hΓ hsub A hρ hne hA m
  obtain ⟨Nd, hNd, hdsource⟩ := sourceEstimate
  let Cd := Np + Nd * (1 + Np)
  let Cstep := (wordCount (Module.finrank ℝ E) (m + 2) + wordCount (Module.finrank ℝ E) (m + 1)) *
    (1 + (Module.finrank ℝ E : ℝ) * (2 * Ns) + Nt * (2 + (Module.finrank ℝ E : ℝ) * (2 * Ns)))
  have hCd : 0 ≤ Cd := by dsimp only [Cd]; positivity
  have hCstep : 0 ≤ Cstep := by
    exact mul_nonneg (add_nonneg (wordCount_nonneg _ _) (wordCount_nonneg _ _)) (by positivity)
  refine ⟨Cstep * Cd, mul_nonneg hCstep hCd, ?_⟩
  intro U D HJ hD hw hHJ
  have hhJ : HasProductWeakJet m μ (Ioo a b ×ˢ O) (HJ []) HJ :=
    ⟨hHJ.1, fun w hw d => hHJ.2 w (hw.trans_le (Nat.le_succ m)) d⟩
  obtain ⟨_hle, J, Hess, hpack, hbound⟩ := hp U D HJ hD hw hhJ
  let HJ₁ := fun w => smallerLp h10 (HJ w)
  have hHJ₁ : HasProductWeakJet (m + 1) μ₁ Ω₁ (HJ₁ []) HJ₁ :=
    product_weak_jet_of_self (product_weak_jet_restrict h10 he10 ho10 hk10 hHJ)
  have hJ : HasProductWeakJet (m + 1) μ₁ Ω₁ (J []) J := product_weak_jet_of_self hpack.1
  obtain ⟨NJ, hNJ, hNJn, hNJformula⟩ := hdsource J HJ₁ Hess hJ hHJ₁ hpack.2.2.1
  have hbase : NormalizedChartEquation μ₁ Ω₁ ρ A (J []) (fun i => J [some i]) (HJ₁ []) :=
    normalized_chart_equation_congr (Lp.ext hpack.1.1).symm rfl (fun i => (hpack.2.1 i).symm)
      (normalized_chart_equation_restrict h10 he10 ho10 hk10 ρ A U (HJ []) D hw)
  have hρb (w) : MemLp (coefficientJet ρ w) ∞ μ₁ :=
    coefficient_jet_bounded_on_cylinder hO₁.measurableSet hO₁c hΓ hsub hρ w
  have hdir : JetDirectionalEquations μ₁ Ω₁ ρ A J NJ := by
    intro d G hG
    exact jet_direction_equation (isOpen_Ioo.prod hO₁)
      (product_measure_ae_interior hO₁.measurableSet)
      ρ A (hρ.mono hsubΩ) (fun i j => (hA i j).mono hsubΩ) (fun p hp => hne p (hsubΩ hp))
      hρb J HJ₁ Hess hJ hHJ₁ (fun i j => hpack.2.2.1 [] (by simp) i j)
      hbase d G (NJ d []) hG (hNJformula d)
  have hdir₂ : JetDirectionalEquations μ₂ Ω₂ ρ A (fun w => smallerLp h21μ (J w))
      (fun d w => smallerLp h21μ (NJ d w)) :=
    jet_directional_equations_smaller h21μ he21 ho21 hk21 (isOpen_Ioo.prod hO₂)
      (product_measure_ae_interior hO₂.measurableSet) ρ A (hρ.mono hsubΩ)
      (fun i j => (hA i j).mono hsubΩ) (fun p hp => hne p (hsubΩ hp)) hρb
      J HJ₁ Hess NJ hJ hHJ₁ (fun i j => hpack.2.2.1 [] (by simp) i j) hbase hNJformula
  let Z := ‖U‖ ^ 2 + (∑ i, ‖D i‖ ^ 2) + productJetNormSq (m + 1) HJ
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (productJetNormSq_nonneg _ _)
  have hJbound : productJetNormSq (m + 1) J +
      (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤ Np * Z :=
    hbound.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (productJetNormSq_mono HJ (Nat.le_succ m))) hNp)
  have hHJbound : productJetNormSq (m + 1) HJ₁ ≤ Z :=
    (productJetNormSq_restrict_le (m + 1) h10 HJ).trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hNJbound (d) : productJetNormSq m (NJ d) ≤ (Nd * (1 + Np)) * Z := by
    calc
      _ ≤ Nd * (productJetNormSq (m + 1) HJ₁ + productJetNormSq (m + 1) J +
          ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) := hNJn d
      _ ≤ Nd * (Z + Np * Z) := mul_le_mul_of_nonneg_left
        (by linarith only [hHJbound, hJbound]) hNd
      _ = _ := by ring
  have hJtotal : productJetNormSq (m + 1) J +
      (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤ Cd * Z :=
    hJbound.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hNd (by positivity))) hZ)
  have hNJtotal (d) : productJetNormSq m (NJ d) ≤ Cd * Z :=
    (hNJbound d).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hNp) hZ)
  obtain ⟨J₀, Hess₀, hp₀, hn₀⟩ := jet_next_from_estimates h21μ h02μ he21 he02 ho21 hk21 ho02 hk02
    hNs hNt hsfix htfix (smallerLp h10 U) (HJ₁ []) (fun i => smallerLp h10 (D i))
    J Hess NJ hpack hNJ hdir hdir₂ hJtotal hNJtotal
  refine ⟨h02μ.trans (h21μ.trans h10), J₀, Hess₀, ?_, ?_⟩
  · simpa only [HJ₁, smallerLp_comp] using hp₀
  · exact hn₀.trans_eq (by dsimp only [Cstep, Z]; ring)

private lemma local_jet_estimate (m : ℕ) (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval) : LocalJetEstimate m g₀ g T := by
  induction m with
  | zero => exact local_jet_estimate_zero g₀ g T
  | succ m ih => exact local_jet_estimate_succ g₀ g T ih

private lemma wordConvolution_split {n : ℕ} (f g : List (JetDirection n) → ℝ)
    (w : List (JetDirection n)) :
    wordConvolution f g w = f [] * g w +
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
        f (jetSubword w s) * g (jetSubword w sᶜ) := by
  classical
  unfold wordConvolution
  rw [Finset.filter_ne']
  have hh := (Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin w.length)))
    (fun s => f (jetSubword w s) * g (jetSubword w sᶜ)) (Finset.mem_univ ∅)).symm
  simpa only [jetSubword_empty, Finset.compl_empty, jetSubword_univ] using hh

private lemma lp_sum_coe_congr {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {ι : Type*} [Fintype ι] (F : ι → Lp ℝ 2 μ) (f : ι → Z → ℝ)
    (hf : ∀ i, F i =ᵐ[μ] f i) : (∑ i, F i) =ᵐ[μ] fun p => ∑ i, f i p := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F, ae_all_iff.mpr hf] with p hp hfp
  exact hp.trans (Finset.sum_congr rfl fun i _ => hfp i)

private lemma wordConvolution_sum_split {n : ℕ}
    (B : Fin n → Fin n → List (JetDirection n) → ℝ)
    (b : Fin n → List (JetDirection n) → ℝ)
    (H : Fin n → Fin n → List (JetDirection n) → ℝ)
    (J : Fin n → List (JetDirection n) → ℝ)
    (w : List (JetDirection n)) (h : ℝ) :
    (∑ i, ∑ j, wordConvolution (B i j) (H i j) w) +
      (∑ i, wordConvolution (b i) (J i) w) + h =
    (∑ i, ∑ j, B i j [] * H i j w) + (∑ i, b i [] * J i w) + h +
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
        ((∑ i, ∑ j, B i j (jetSubword w s) * H i j (jetSubword w sᶜ)) +
          ∑ i, b i (jetSubword w s) * J i (jetSubword w sᶜ)) := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅)
  have hB : (∑ i, ∑ j, ∑ s ∈ S, B i j (jetSubword w s) * H i j (jetSubword w sᶜ)) =
      ∑ s ∈ S, ∑ i, ∑ j, B i j (jetSubword w s) * H i j (jetSubword w sᶜ) := by
    calc
      _ = ∑ i, ∑ s ∈ S, ∑ j, B i j (jetSubword w s) * H i j (jetSubword w sᶜ) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hb : (∑ i, ∑ s ∈ S, b i (jetSubword w s) * J i (jetSubword w sᶜ)) =
      ∑ s ∈ S, ∑ i, b i (jetSubword w s) * J i (jetSubword w sᶜ) := Finset.sum_comm
  simp only [wordConvolution_split, Finset.sum_add_distrib]
  change (_ + (∑ i, ∑ j, ∑ s ∈ S, B i j (jetSubword w s) * H i j (jetSubword w sᶜ))) +
    (_ + (∑ i, ∑ s ∈ S, b i (jetSubword w s) * J i (jetSubword w sᶜ))) + h = _
  rw [hB, hb]
  ring

private lemma localJetPacket_recurrence {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    {U : Lp ℝ 2 μ} {D : Fin n → Lp ℝ 2 μ}
    (B : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω)
    (hBb : ∀ i j w, MemLp (coefficientJet (B i j) w) ∞ μ)
    (hbb : ∀ i w, MemLp (coefficientJet (b i) w) ∞ μ)
    (J HJ : List (JetDirection n) → Lp ℝ 2 μ)
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ)
    (hpack : LocalJetPacket m μ Ω U (HJ []) D B b J Hess)
    (hHJ : HasProductWeakJet m μ Ω (HJ []) HJ) :
    ∀ w, w.length ≤ m → J (none :: w) =ᵐ[μ] fun p =>
      (∑ i, ∑ j, B i j p * Hess w i j p) +
      (∑ i, b i p * J (some i :: w) p) + HJ w p +
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin w.length))).filter (fun s => s ≠ ∅),
        ((∑ i, ∑ j, coefficientJet (B i j) (jetSubword w s) p * Hess (jetSubword w sᶜ) i j p) +
          ∑ i, coefficientJet (b i) (jetSubword w s) p * J (some i :: jetSubword w sᶜ) p) := by
  let PB := fun i j => productJetMul (B i j) (hBb i j) (fun w => Hess w i j)
  let Pb := fun i => productJetMul (b i) (hbb i) (fun w => J (some i :: w))
  let SB := fun w => ∑ ij : Fin n × Fin n, PB ij.1 ij.2 w
  let Sb := fun w => ∑ i, Pb i w
  let S := fun w => SB w + Sb w + HJ w
  have hJ := product_weak_jet_of_self hpack.1
  have hpB (i j) := product_weak_jet_mul hΩ (B i j) (hB i j) (hBb i j)
    (Hess [] i j) (fun w => Hess w i j)
    (hessian_jet_weak hΩ hμΩ J Hess hJ hpack.2.2.1 i j)
  have hpb (i) := product_weak_jet_mul hΩ (b i) (hb i) (hbb i)
    (J [some i]) (fun w => J (some i :: w)) (product_weak_jet_shift hΩ hμΩ J hJ (some i))
  have hSB := product_weak_jet_sum Finset.univ
    (fun ij : Fin n × Fin n => fun p => B ij.1 ij.2 p * Hess [] ij.1 ij.2 p)
    (fun ij => PB ij.1 ij.2) (fun ij _ => hpB ij.1 ij.2)
  have hSb := product_weak_jet_sum Finset.univ
    (fun i : Fin n => fun p => b i p * J [some i] p) Pb (fun i _ => hpb i)
  have hS := product_weak_jet_add (fun w => SB w + Sb w) HJ
    (product_weak_jet_add SB Sb hSB hSb) hHJ
  have hroot : J [none] =ᵐ[μ] fun p =>
      ((∑ ij : Fin n × Fin n, B ij.1 ij.2 p * Hess [] ij.1 ij.2 p) +
        ∑ i, b i p * J [some i] p) + HJ [] p := by
    filter_upwards [hpack.2.2.2] with p hp
    simpa only [Fintype.sum_prod_type, hpack.2.1] using hp
  have he (w) (hw : w.length ≤ m) : J (none :: w) = S w :=
    product_weak_jet_unique hΩ hμΩ (product_weak_jet_shift hΩ hμΩ J hJ none) hS hroot w hw
  intro w hw
  have hSBc := lp_sum_coe_congr (fun ij : Fin n × Fin n => PB ij.1 ij.2 w)
    (fun ij p => wordConvolution (fun z => coefficientJet (B ij.1 ij.2) z p)
      (fun z => Hess z ij.1 ij.2 p) w)
    (fun ij => productJetMul_coeFn (B ij.1 ij.2) (hBb ij.1 ij.2) (fun z => Hess z ij.1 ij.2) w)
  have hSbc := lp_sum_coe_congr (fun i => Pb i w)
    (fun i p => wordConvolution (fun z => coefficientJet (b i) z p)
      (fun z => J (some i :: z) p) w)
    (fun i => productJetMul_coeFn (b i) (hbb i) (fun z => J (some i :: z)) w)
  rw [he w hw]
  filter_upwards [Lp.coeFn_add (SB w + Sb w) (HJ w), Lp.coeFn_add (SB w) (Sb w), hSBc, hSbc]
    with p hp hp' hpB hpb
  change (SB w + Sb w + HJ w) p = _
  simp only [Pi.add_apply] at hp hp'
  rw [hp, hp', hpB, hpb]
  simpa only [Fintype.sum_prod_type, coefficientJet] using
    wordConvolution_sum_split (fun i j z => coefficientJet (B i j) z p)
      (fun i z => coefficientJet (b i) z p) (fun i j z => Hess z i j p)
      (fun i z => J (some i :: z) p) w (HJ w p)

omit [SigmaCompactSpace M] in
private lemma metric_density_time_fderiv {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular)
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {x : Eucl} (hx : x ∈ Chart.chartTargetEuclid (I := I) α) :
    fderiv ℝ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) (t, x) (1, 0) =
      -metricScalarAt (g t) ((extChartAt I α).symm ((toEuclidean (E := E)).symm x)) *
        densityOnEuclid (g t) α x := by
  have hx' : x ∈ toEuclidean (E := E) '' interior (extChartAt I α).target := by
    simpa only [Chart.chartTargetEuclid,
      (isOpen_extChartAt_target (I := I) α).interior_eq] using hx
  have htder := densityOnEuclid_family_fderiv_time_eq
    (G := nativeMetricFamily D g) hg ht α hx'
  change fderiv ℝ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) (t, x) (1, 0) =
    (1 / 2) * traceTimeDerivMetric (I := I) g t
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm x)) *
      densityOnEuclid (g t) α x at htder
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde] at htder
  exact htder.trans (by ring)

private lemma normalized_of_physical_identity {n : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (ρ Sc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j, ContinuousOn (A i j) Ω)
    (hρt : (fun p => fderiv ℝ ρ p (jetDirection none)) =ᵐ[μ] fun p => -Sc p * ρ p)
    (U H : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (hw : ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Integrable (fun p => ρ p * U p * fderiv ℝ φ p (jetDirection none)) μ ∧
      Integrable (fun p => ρ p * H p * φ p) μ ∧
      Integrable (fun p => ρ p * Sc p * U p * φ p) μ ∧
      (∫ p, ρ p * U p * fderiv ℝ φ p (jetDirection none) + ρ p * H p * φ p -
        ρ p * Sc p * U p * φ p -
        (∑ i, ∑ j, A i j p * D i p * fderiv ℝ φ p (jetDirection (some j))) ∂μ) = 0) :
    NormalizedChartEquation μ Ω ρ A U D H := by
  intro φ hφ hc hs
  obtain ⟨hT, hS, hC, he⟩ := hw φ hφ hc hs
  have hF (i j) : Integrable (fun p => A i j p * D i p *
      fderiv ℝ φ p (jetDirection (some j))) μ :=
    coefficient_test_integrable hΩ ((Lp.memLp (D i)).locallyIntegrable (by norm_num))
      (hA i j) ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (jetDirection (some j)))
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have hFsum := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hF i j))
  have hs₁ := integral_sub ((hT.add hS).sub hC) hFsum
  have hs₂ := integral_sub (hT.add hS) hC
  have hs₃ := integral_add hT hS
  simp only [Pi.add_apply, Pi.sub_apply] at hs₁ hs₂ hs₃
  rw [hs₁, hs₂, hs₃] at he
  have hFi : (∫ p, ∑ i, ∑ j, A i j p * D i p *
      fderiv ℝ φ p (jetDirection (some j)) ∂μ) =
      ∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (jetDirection (some j)) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hF i j)
  have hSi : (∫ p, (ρ p * H p + fderiv ℝ ρ p (jetDirection none) * U p) * φ p ∂μ) =
      (∫ p, ρ p * H p * φ p ∂μ) - ∫ p, ρ p * Sc p * U p * φ p ∂μ := by
    rw [← integral_sub hS hC]
    apply integral_congr_ae
    filter_upwards [hρt] with p hp
    rw [hp]
    ring
  rw [hFi] at he
  rw [hSi]
  linarith only [he]

private lemma hessianJetNorm_sum {n m : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (Hess : List (JetDirection n) → Fin n → Fin n → Lp ℝ 2 μ) :
    (∑ k ∈ Finset.range (m + 1), ∑ w : Fin k → JetDirection n,
      ∑ i, ∑ j, ‖Hess (List.ofFn w) i j‖ ^ 2) =
      ∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j) := by
  calc
    _ = ∑ k ∈ Finset.range (m + 1), ∑ i, ∑ j,
        ∑ w : Fin k → JetDirection n, ‖Hess (List.ofFn w) i j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k ∈ Finset.range (m + 1), ∑ j,
        ∑ w : Fin k → JetDirection n, ‖Hess (List.ofFn w) i j‖ ^ 2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [FiniteDimensional ℝ E] in
private lemma localJetPacket_conclusion {m : ℕ} {lo hi c d N v f : ℝ}
    {O O₀ : Set Eucl} (hO₀ : IsOpen O₀)
    (ht : Icc c d ⊆ Icc lo hi) (hx : O₀ ⊆ O)
    (U : Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (DU : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (HJ : List (JetDirection (Module.finrank ℝ E)) →
      Lp ℝ 2 ((volume.restrict (Icc lo hi)).prod (volume.restrict O)))
    (hHJ : HasProductWeakJet m ((volume.restrict (Icc lo hi)).prod (volume.restrict O))
      (Ioo lo hi ×ˢ O) (HJ []) HJ)
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (b : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) (Ioo c d ×ˢ O₀))
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (Ioo c d ×ˢ O₀))
    (hBb : ∀ i j w, MemLp (coefficientJet (B i j) w) ∞
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (hbb : ∀ i w, MemLp (coefficientJet (b i) w) ∞
      ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (J : List (JetDirection (Module.finrank ℝ E)) →
      Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (Hess : List (JetDirection (Module.finrank ℝ E)) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O₀)))
    (hle : (volume.restrict (Icc c d)).prod (volume.restrict O₀) ≤
      (volume.restrict (Icc lo hi)).prod (volume.restrict O))
    (hpack : LocalJetPacket m ((volume.restrict (Icc c d)).prod (volume.restrict O₀))
      (Ioo c d ×ˢ O₀) (smallerLp hle U) (smallerLp hle (HJ []))
      (fun i => smallerLp hle (DU i)) B b J Hess)
    (hn : productJetNormSq (m + 1) J + (∑ i, ∑ j, productJetNormSq m (fun w => Hess w i j)) ≤
      N * (v ^ 2 + f ^ 2 + productJetNormSq m HJ)) :
    ProductJetConclusion m N v f lo hi c d O O₀ U (fun i => DU i) B b HJ J Hess := by
  have hΩ : IsOpen (Ioo c d ×ˢ O₀) := isOpen_Ioo.prod hO₀
  have hνΩ := product_measure_ae_interior hO₀.measurableSet (a := c) (b := d)
  have ho : Ioo c d ×ˢ O₀ ⊆ Ioo lo hi ×ˢ O := by
    rintro ⟨t,y⟩ ⟨hty, hy⟩
    have hc := ht (show c ∈ Icc c d from ⟨le_rfl, (hty.1.trans hty.2).le⟩)
    have hd := ht (show d ∈ Icc c d from ⟨(hty.1.trans hty.2).le, le_rfl⟩)
    exact ⟨⟨hc.1.trans_lt hty.1, hty.2.trans_le hd.2⟩, hx hy⟩
  have hhr := product_weak_jet_of_self (product_weak_jet_restrict hle
    (inner_product_measure ht hx) ho (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) hHJ)
  refine ⟨⟨hpack.1.1.trans (smallerLp_coeFn hle U), hpack.1.2⟩, ?_, ?_,
    hpack.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hpack.2.1 i]
    exact smallerLp_coeFn hle (DU i)
  · intro w z hw _hz hp
    exact product_weak_jet_perm hΩ hνΩ hpack.1 hp hw
  · intro w hw i
    exact product_spatial_derivative_ae (J w) (J (some i :: w)) i
      (hpack.1.2 w (Nat.lt_succ_of_le hw) (some i))
  · intro w hw i j
    exact product_spatial_derivative_ae (J (some i :: w)) (Hess w i j) j (hpack.2.2.1 w hw i j)
  · intro w hw
    have hr := localJetPacket_recurrence hΩ hνΩ B b hB hb hBb hbb J
      (fun w => smallerLp hle (HJ w)) Hess hpack hhr w hw
    filter_upwards [hr, smallerLp_coeFn hle (HJ w)] with p hp hh
    simpa only [hh] using hp
  · rwa [hessianJetNorm_sum]

/-- The original physical boundary law supplies the normalized chart equation. -/
private lemma native_normalized_jet_inputs
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
 :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 g₀)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (I := I) (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (I := I) (g p.1) α i j p.2
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Q.compLpL 2 ν V)
      let DU : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd := fun i =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      let Hsrc : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (R.compLpL 2 ν F)
      (‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) ≤ N * (‖V‖ ^ 2 + ‖F‖ ^ 2)) ∧
      (∀ i, HasProductWeakDerivative μProd (Ioo lo hi ×ˢ O) (DU i) U (some i)) ∧
      NormalizedChartEquation μProd (Ioo lo hi ×ˢ O) ρ A U DU Hsrc := by
  classical
  intro μ₀ L X K ν μO μProd pt μ e R Q ρ A
  have hdatalocal := scalarWeakBoundaryChartEquation g₀ hg hlt hKD hb hpde α hO hOc hOs
  let Ng := hdatalocal.2.2.2.choose
  have hNg := hdatalocal.2.2.2.choose_spec.1
  have hdata := hdatalocal.2.2.2.choose_spec.2.2.2.2
  have hA := (native_chart_coefficients hg α).2.2.1
  have houter : Ioo lo hi ×ˢ O ⊆ D.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
    Set.prod_mono (Ioo_subset_Icc_self.trans hKD) (subset_closure.trans hOs)
  refine ⟨Ng, hNg, ?_⟩
  intro f₀ F V hw U DU Hsrc
  have data := hdata f₀ F V hw
  have hnorm := data.1
  have hpart := data.2.2.2.2.2.1
  have hweak := data.2.2.2.2.2.2.2
  refine ⟨(le_add_of_nonneg_right (sq_nonneg ‖Hsrc‖)).trans hnorm,
    fun i => product_weak_derivative_of_slice i (hpart.mono fun _ ht => ht i), ?_⟩
  let Sc := fun p : ℝ × Eucl => metricScalarAt (g p.1)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))
  have hmem : ∀ᵐ p ∂μProd, p.1 ∈ K ∧ p.2 ∈ O := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact ⟨ht, hy⟩
  have hρt : (fun p : ℝ × Eucl => fderiv ℝ ρ p (jetDirection none))
      =ᵐ[μProd] fun p => -Sc p * ρ p :=
    hmem.mono fun p hp => metric_density_time_fderiv hg (hKD hp.1) (hpde p.1 hp.1)
      α (hOs (subset_closure hp.2))
  apply normalized_of_physical_identity (isOpen_Ioo.prod hO) ρ Sc A
    (fun i j => ((hA i j).mono houter).continuousOn) hρt U Hsrc DU
  intro φ hφ hc hs
  have hhi (y) : φ (hi, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => (hs hm).1.2.false)
  have hlo (y) : φ (lo, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => (hs hm).1.1.false)
  have htest := hweak φ hφ hc
    (hs.trans (Set.prod_mono (subset_univ _) Subset.rfl)) hhi
  have he := htest.2.2.2.2.2
  refine ⟨htest.1, htest.2.1, htest.2.2.1, ?_⟩
  have hsp (p : ℝ × Eucl) (j) :
      fderiv ℝ (fun y => φ (p.1,y)) p.2 (EuclideanSpace.single j 1) =
        fderiv ℝ φ p (jetDirection (some j)) :=
    fderiv_spatial_eq_joint isOpen_univ hφ.contDiffOn (mem_univ p) _
  simpa only [μProd, ν, K, ρ, Sc, A, U, DU, Hsrc, Q, R, jetDirection,
    hlo, mul_zero, integral_zero, neg_zero, hsp] using he

/-- All finite mixed weak jets and their exact normalized Ricci-coordinate recurrence,
with geometry-first bounds on the original product-L² data. -/
theorem scalarWeakBoundaryJetBootstrap
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {c d : ℝ} (hlc : lo < c) (hcd : c < d) (hdh : d < hi)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) (m : ℕ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let ν₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 g₀)
  let ρ := fun t y => densityOnEuclid (I := I) (g t) α y
  let A := fun t i j y => weightedInvGramOnEuclid (I := I) (g t) α i j y
  let B := fun t i j y => (ρ t y)⁻¹ * A t i j y
  let b := fun t i y => (ρ t y)⁻¹ *
    (∑ j, fderiv ℝ (fun z => A t i j z) y (EuclideanSpace.single j 1))
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Q.compLpL 2 ν V)
      let DU : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd := fun i =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      let Hsrc : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (R.compLpL 2 ν F)
      ∀ HJ : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μProd,
        HasProductWeakJet m μProd (Ioo lo hi ×ˢ O) Hsrc HJ →
      ∃ J : List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 ν₀,
      ∃ Hess : List (JetDirection (Module.finrank ℝ E)) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ProductJetConclusion m N ‖V‖ ‖F‖ lo hi c d O O₀ U (fun i => DU i)
          (fun i j p => B p.1 i j p.2) (fun i p => b p.1 i p.2) HJ J Hess
 := by
  classical
  intro μ₀ L X K ν μO μProd ν₀ pt μ e R Q ρ A B bvec
  have hdatalocal := native_normalized_jet_inputs g₀ hg hlt hKD hb hpde α hO hOc hOs
  let Ng := hdatalocal.choose
  have hNg := hdatalocal.choose_spec.1
  have hdata := hdatalocal.choose_spec.2
  have hestimate := local_jet_estimate m g₀ g D hg lo hi c d hlc hcd hdh hKD C hb hpde
    α O O₀ hO hOc hOs hO₀ hO₀O
  let Nj := hestimate.choose
  have hNj := hestimate.choose_spec.1
  have hjet := hestimate.choose_spec.2
  have coeffs := native_chart_coefficients hg α
  have hΓ := coeffs.1
  have hρ := coeffs.2.1
  have hA := coeffs.2.2.1
  have hne := coeffs.2.2.2
  have hcoefs := normalized_coefficients_smooth hΓ
    (fun i j p => A p.1 i j p.2) hρ hne hA
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have htime : Icc c d ⊆ Icc lo hi := Icc_subset_Icc hlc.le hdh.le
  have hspace : O₀ ⊆ O := subset_closure.trans hO₀O
  have hclosed : Icc c d ×ˢ closure O₀ ⊆ D.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
    Set.prod_mono (htime.trans hKD) (hO₀O.trans (subset_closure.trans hOs))
  have hopen : Ioo c d ×ˢ O₀ ⊆ D.regular ×ˢ Chart.chartTargetEuclid (I := I) α :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hBbound (i j w) : MemLp (coefficientJet (fun p => B p.1 i j p.2) w) ∞ ν₀ :=
    coefficient_jet_bounded_on_cylinder hO₀.measurableSet hO₀c hΓ hclosed (hcoefs.1 i j) w
  have hbbound (i w) : MemLp (coefficientJet (fun p => bvec p.1 i p.2) w) ∞ ν₀ :=
    coefficient_jet_bounded_on_cylinder hO₀.measurableSet hO₀c hΓ hclosed (hcoefs.2 i) w
  have hNg0 : 0 ≤ Ng := zero_le_one.trans hNg
  refine ⟨1 + Nj * (Ng + 1), le_add_of_nonneg_right (mul_nonneg hNj (by positivity)), ?_⟩
  intro f₀ F V hw U DU Hsrc HJ hHJ
  have data := hdata f₀ F V hw
  have hbase := data.1
  have hDU := data.2.1
  have hnormalized := data.2.2
  have hnormalizedJ : NormalizedChartEquation μProd (Ioo lo hi ×ˢ O)
      (fun p => ρ p.1 p.2) (fun i j p => A p.1 i j p.2) U DU (HJ []) :=
    normalized_chart_equation_congr rfl (Lp.ext hHJ.1).symm (fun _ => rfl) hnormalized
  have produced := hjet U DU HJ hDU hnormalizedJ (product_weak_jet_of_self hHJ)
  let hle := produced.choose
  let J := produced.choose_spec.choose
  let Hess := produced.choose_spec.choose_spec.choose
  have hpack := produced.choose_spec.choose_spec.choose_spec.1
  have hbound := produced.choose_spec.choose_spec.choose_spec.2
  refine ⟨J, Hess, localJetPacket_conclusion hO₀ htime hspace U DU HJ
    (product_weak_jet_of_self hHJ) (fun i j p => B p.1 i j p.2) (fun i p => bvec p.1 i p.2)
    (fun i j => (hcoefs.1 i j).mono hopen) (fun i => (hcoefs.2 i).mono hopen)
    hBbound hbbound J Hess hle hpack ?_⟩
  have hdataBound : ‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) + productJetNormSq m HJ ≤
      (Ng + 1) * (‖V‖ ^ 2 + ‖F‖ ^ 2 + productJetNormSq m HJ) := by
    nlinarith only [hbase, sq_nonneg ‖V‖, sq_nonneg ‖F‖,
      mul_nonneg hNg0 (productJetNormSq_nonneg m HJ)]
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hdataBound hNj)
  have hzero := add_nonneg (add_nonneg (sq_nonneg ‖V‖) (sq_nonneg ‖F‖))
    (productJetNormSq_nonneg m HJ)
  nlinarith only [hh, hzero]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral


