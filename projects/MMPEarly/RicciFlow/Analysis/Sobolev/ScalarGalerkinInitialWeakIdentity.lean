/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinAllCompactTests
import RicciFlow.Analysis.Sobolev.ScalarGalerkinInitialProjection

/-!
# Original-data initial boundary term for one scalar Galerkin weak limit

The physical endpoint is passed along the same weak subsequence, before the
compact support controlled spatial test limit. No Bochner point value is chosen.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

section TimeTests
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

omit [InnerProductSpace ℝ H₁] in
private lemma time_memLp {lo hi : ℝ} {f : ℝ → H₁}
    (hf : ContinuousOn f (Icc lo hi)) : MemLp f 2 (volume.restrict (Icc lo hi)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ht

private lemma weighted_pair_limit {lo hi : ℝ}
    (Q : ℝ → H₁ →L[ℝ] H₁ →L[ℝ] ℝ) (X : ℕ → ℝ → H₁)
    (V : Lp H₁ 2 (volume.restrict (Icc lo hi))) (σ : ℕ → ℕ)
    (hp : ∀ B : Lp H₁ 2 (volume.restrict (Icc lo hi)),
      Integrable (fun r => Q r (V r) (B r)) (volume.restrict (Icc lo hi)) ∧
      (∀ n, Integrable (fun r => Q r (X n r) (B r)) (volume.restrict (Icc lo hi))) ∧
      Tendsto (fun n => ∫ r, Q r (X (σ n) r) (B r) ∂volume.restrict (Icc lo hi)) atTop
        (𝓝 (∫ r, Q r (V r) (B r) ∂volume.restrict (Icc lo hi))))
    (b : H₁) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * Q r (V r) b) (volume.restrict (Icc lo hi)) ∧
    (∀ n, Integrable (fun r => w r * Q r (X n r) b) (volume.restrict (Icc lo hi))) ∧
    Tendsto (fun n => ∫ r, w r * Q r (X (σ n) r) b ∂volume.restrict (Icc lo hi)) atTop
      (𝓝 (∫ r, w r * Q r (V r) b ∂volume.restrict (Icc lo hi))) := by
  have hb := time_memLp (hw.smul (continuousOn_const (c := b)))
  let B := hb.toLp (fun r => w r • b)
  have he (Y : ℝ → H₁) : (fun r => Q r (Y r) (B r)) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => w r * Q r (Y r) b) := by
    filter_upwards [hb.coeFn_toLp] with r hr
    change B r = w r • b at hr
    rw [hr, map_smul, smul_eq_mul]
  obtain ⟨hV, hX, ht⟩ := hp B
  refine ⟨hV.congr (he V), fun n => (hX n).congr (he (X n)), ?_⟩
  have hint (Y : ℝ → H₁) := integral_congr_ae (he Y)
  simpa only [hint] using ht
private lemma integrable_slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma balance_integral {μ : Measure ℝ} {d η m l e c : ℝ → ℝ}
    (hm : Integrable (fun r => d r * m r) μ)
    (hl : Integrable (fun r => η r * l r) μ)
    (he : Integrable (fun r => η r * e r) μ)
    (hc : Integrable (fun r => η r * c r) μ) :
    (∫ r, d r * m r + η r * (l r - e r - c r) ∂μ) =
      ((∫ r, d r * m r ∂μ) + ∫ r, η r * l r ∂μ) -
        (∫ r, η r * e r ∂μ) - ∫ r, η r * c r ∂μ := by
  have hf : (fun r => d r * m r + η r * (l r - e r - c r)) =
      fun r => (d r * m r + η r * l r) - η r * e r - η r * c r := by
    funext r
    ring
  have h₁ := integral_sub ((hm.add hl).sub he) hc
  have h₂ := integral_sub (hm.add hl) he
  have h₃ := integral_add hm hl
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ h₃
  rw [hf, h₁, h₂, h₃]
end TimeTests

universe uW
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected scalar measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma energy_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    let T := scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    Integrable (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (gradFun (g t) ψ x)) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b =
      ∫ x, (g t).inner x (scalarGlobalGradient (g t) (T a) x)
        (gradFun (g t) ψ x) ∂riemannianVolumeMeasure I M (g t) := by
  intro T b
  let bq := smoothToTensorH1Compl (g t) 0 0 ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have hp := scalarGlobalGradient_pairing (g t) (T a) bq
  have hc := scalarGlobalGradient_apply_core (g t) ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have he : (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (scalarGlobalGradient (g t) bq x)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x) (gradFun (g t) ψ x)) := by
    filter_upwards [hc] with x hx
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      congrArg (fun v : E => (g t).inner x (scalarGlobalGradient (g t) (T a) x) v) hx
  refine ⟨hp.1.congr he, ?_⟩
  change scalarMinimalEnergy (g t) (T a) (T b) = _
  rw [show T b = bq from scalarH1MetricEquiv_ofScalar g₀ (g t) (hb t t.property) ψ hψ hψc]
  change ⟪T a, bq⟫_ℝ - ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) bq⟫_ℝ = _
  rw [hp.2, add_sub_cancel_left]
  exact integral_congr_ae he

section Trial
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private lemma trial_smooth (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) (w : W) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction φ w) :=
  ContMDiff.sum fun i _ => contMDiff_const.mul (hφ i)

omit [SigmaCompactSpace M] in
private lemma trial_compact (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    HasCompactSupport (scalarCompactTrialFunction φ w) := by
  obtain ⟨Kx, hK, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  exact hK.of_isClosed_subset isClosed_closure (hsub w)

private lemma trial_core (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    scalarCompactTrialMap g₀ φ hφ hφc w = smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ (scalarCompactTrialFunction φ w)
        (trial_smooth φ hφ w) (trial_compact φ hφc w)⟩ := by
  apply scalarH1ToL2_injective g₀
  apply Lp.ext
  have h := (SmoothCcTensor.memLp_scalar0 g₀
    (SmoothCcTensor.ofScalar g₀ (scalarCompactTrialFunction φ w)
      (trial_smooth φ hφ w) (trial_compact φ hφc w)) 2).coeFn_toLp
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (scalarCompactTrialMap_scalar g₀ φ hφ hφc w).trans (by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using h.symm)

private lemma trial_pair_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (w : W) :
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    scalarMetricFamilyMass g₀ g hb t (scalarCompactTrialMap g₀ φ hφ hφc w) b =
      ∫ x, scalarCompactTrialFunction φ w x * ψ x ∂riemannianVolumeMeasure I M (g t) ∧
    scalarMetricFamilyEnergy g₀ g hb t (scalarCompactTrialMap g₀ φ hφ hφc w) b =
      ∫ x, (g t).inner x (gradFun (g t) (scalarCompactTrialFunction φ w) x)
        (gradFun (g t) ψ x) ∂riemannianVolumeMeasure I M (g t) := by
  intro b
  rw [trial_core]
  exact (scalarMetricFamilyForms_core g₀ g hb _ ψ (trial_smooth φ hφ w) hψ
    (trial_compact φ hφc w) hψc t).2.2
private lemma trial_test_eq (g₀ : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (w : W) (hw : scalarCompactTrialMap g₀ φ hφ hφc w =
      smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) :
    scalarCompactTrialFunction φ w = ψ := by
  let := riemannianVolumeMeasure_isOpenPosMeasure g₀
  have ha := scalarCompactTrialMap_scalar g₀ φ hφ hφc w
  rw [hw, scalarH1ToL2_smoothToTensorH1Compl] at ha
  have hb : (fun x => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) x) =ᵐ[riemannianVolumeMeasure I M g₀] ψ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2).coeFn_toLp
  rw [scalarH1ToL2_smoothToTensorH1Compl] at hb
  exact Measure.eq_of_ae_eq (ha.symm.trans hb)
    (ContMDiff.continuous (ContMDiff.sum fun i _ => contMDiff_const.mul (hφ i))) hψ.continuous

end Trial


private lemma initial_pair_limit
    (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ} (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i))
    (hd : DenseRange (fun i => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0))))
    (φ : ∀ n, Fin (Module.finrank ℝ (scalarH1CountableSpan g₀ v hv hc n)) → M → ℝ)
    (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
    (hφc : ∀ n i, HasCompactSupport (φ n i))
    (hJ : ∀ n, scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n) =
      (scalarH1CountableSpan g₀ v hv hc n).subtypeL)
    (hJi : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)))
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let s : Icc lo hi := ⟨lo,le_rfl,hlt.le⟩
    let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
      (φ n) (hφ n) (hφc n) (hJi n) s f₀
    Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
    Tendsto (fun n => ∫ x, scalarCompactTrialFunction (φ n) (u₀ n) x * ψ x
      ∂riemannianVolumeMeasure I M (g lo)) atTop
      (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) := by
  intro s u₀
  let μ₀ := riemannianVolumeMeasure I M g₀
  let μ := riemannianVolumeMeasure I M (g lo)
  have hψ0 : MemLp ψ 2 μ₀ := by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2
  have hvol := volumeMeasure_le g₀ (g lo)
    (lt_of_lt_of_le zero_lt_one (hb lo s.property).1)
    (fun x v => ((hb lo s.property).2 x (mem_univ x) v).2)
  have hfm : MemLp (f₀ : M → ℝ) 2 μ :=
    (Lp.memLp f₀).of_measure_le_smul ENNReal.ofReal_ne_top hvol
  have hψm : MemLp ψ 2 μ := hψ0.of_measure_le_smul ENNReal.ofReal_ne_top hvol
  have hI : Integrable (fun x => f₀ x * ψ x) μ := hfm.integrable_mul hψm
  let ψL := hψ0.toLp ψ
  have hψae : (ψL : M → ℝ) =ᵐ[μ] ψ :=
    (Measure.absolutelyContinuous_of_le_smul hvol).ae_eq hψ0.coeFn_toLp
  have hall := scalarGalerkinInitialProjection g₀ g hlt hb v hv hc hd φ hφ hφc hJ f₀
  have hp := hall.2.2.2 ψL
  let raw := fun n => scalarCompactTrialFunction (φ n) (u₀ n)
  have hpI (n) : Integrable (fun x => raw n x * ψ x) μ :=
    ((hall.1 n s).2.1).integrable_mul hψm
  have hres : Tendsto (fun n => ∫ x, (raw n x-f₀ x)*ψ x ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hp.2 ε hε
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_zero_right,Real.norm_eq_abs]
    have he : (∫ x, (raw n x-f₀ x)*ψL x ∂μ) = ∫ x, (raw n x-f₀ x)*ψ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hψae] with x hx
      rw [hx]
    have hh := hN n hn s
    change |∫ x, (raw n x-f₀ x)*ψL x ∂μ| < ε at hh
    rw [he] at hh
    exact hh
  have heq (n) : (∫ x, (raw n x-f₀ x)*ψ x ∂μ) + (∫ x, f₀ x*ψ x ∂μ) =
      ∫ x, raw n x*ψ x ∂μ := by
    have he : (fun x => (raw n x-f₀ x)*ψ x) =
        fun x => raw n x*ψ x-f₀ x*ψ x := by funext x; ring
    rw [he,integral_sub (hpI n) hI,sub_add_cancel]
  refine ⟨hI,?_⟩
  have hh := hres.add_const (∫ x, f₀ x*ψ x ∂μ)
  simpa only [heq,zero_add] using hh

private lemma initial_functional
    (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    ∃ ℓ : TensorH1Compl g₀ 0 0 →L[ℝ] ℝ,
      ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M q) ∧
        ℓ (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =
          ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M q := by
  have hvol := volumeMeasure_le g₀ q (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)
  let L : Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hvol
  let ℓ := (innerSL ℝ (L f₀)).comp (L.comp (scalarH1ToL2 g₀))
  refine ⟨ℓ,?_⟩
  intro ψ hψ hψc
  let a := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  have hψ0 : MemLp ψ 2 (riemannianVolumeMeasure I M g₀) := by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2
  have ha : (scalarH1ToL2 g₀ a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀] ψ := by
    dsimp only [a]
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2).coeFn_toLp
  have hf := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hvol f₀
  have hh := (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hvol
    (scalarH1ToL2 g₀ a)).trans ((Measure.absolutelyContinuous_of_le_smul hvol).ae_eq ha)
  refine ⟨((Lp.memLp f₀).of_measure_le_smul ENNReal.ofReal_ne_top hvol).integrable_mul
    (hψ0.of_measure_le_smul ENNReal.ofReal_ne_top hvol),?_⟩
  change ⟪L f₀,L (scalarH1ToL2 g₀ a)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hh] with x hx hy
  simp only [Real.inner_apply,L,hx,hy]

private abbrev generatorBoundaryConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  let pTime := projIcc lo hi hlt.le
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∀ (W : ℕ → Type uW) [∀ n, NormedAddCommGroup (W n)]
      [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
      (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
      (hφ : ∀ n i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ n i))
      (hφc : ∀ n i, HasCompactSupport (φ n i))
      (hJ : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)))
      (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
      let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
      let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
        (φ n) (hφ n) (hφc n) (hJ n) s f₀
      let U := fun n => scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb
        (φ n) (hφ n) (hφc n) (hJ n) F s (u₀ n)
      let X := fun n r => J n (U n r)
      ∀ (hX : ∀ n, MemLp (X n) 2 ν),
        let Y : ℕ → Z := fun n => (hX n).toLp (X n)
        ∀ (V : Z) (σ : ℕ → ℕ), StrictMono σ →
          (∀ ℓ : Z →L[ℝ] ℝ,
            Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) →
          (∀ B : Z,
            Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
            Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
            (∀ n,
              Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
            Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
            Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν))) →
          (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
            (hψc : HasCompactSupport ψ),
            let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
            (∀ᶠ n in atTop, ∃ w : W n, J n w = b) →
            let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
            let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
            let raw := fun n r => scalarCompactTrialFunction (φ n) (U n r)
            let Mₙ := fun n r => ∫ x, raw n r x * ψ x ∂μ r
            let Eₙ := fun n r => ∫ x, (g (pTime r)).inner x
              (gradFun (g (pTime r)) (raw n r) x) (gradFun (g (pTime r)) ψ x) ∂μ r
            let Rₙ := fun n r => ∫ x, metricScalarAt (g (pTime r)) x * raw n r x * ψ x ∂μ r
            let Mlim := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
            let Elim := fun r => ∫ x, (g (pTime r)).inner x
              (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
              (gradFun (g (pTime r)) ψ x) ∂μ r
            let Rlim := fun r => ∫ x, metricScalarAt (g (pTime r)) x *
              scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
            let L := fun r => ∫ x, F r x * ψ x ∂μ r
            Tendsto (fun n => Mₙ n lo) atTop
              (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) →
            (∀ r : ℝ,
              Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
              Integrable (fun x => (g (pTime r)).inner x
                (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                (gradFun (g (pTime r)) ψ x)) (μ r) ∧
              Integrable (fun x => metricScalarAt (g (pTime r)) x *
                scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
              Integrable (fun x => F r x * ψ x) (μ r) ∧
              m (pTime r) (V r) b = Mlim r ∧ e (pTime r) (V r) b = Elim r) ∧
            Integrable Mlim ν ∧ Integrable Elim ν ∧ Integrable Rlim ν ∧ Integrable L ν ∧
            (∀ n, Integrable (Mₙ n) ν ∧ Integrable (Eₙ n) ν ∧ Integrable (Rₙ n) ν) ∧
            (∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η hi = 0 →
              Integrable (fun r => deriv η r * Mlim r +
                η r * (L r - Elim r - Rlim r)) ν ∧
              Tendsto (fun n => ∫ r, deriv η r * Mₙ (σ n) r ∂ν) atTop
                (𝓝 (∫ r, deriv η r * Mlim r ∂ν)) ∧
              Tendsto (fun n => ∫ r, η r * Eₙ (σ n) r ∂ν) atTop
                (𝓝 (∫ r, η r * Elim r ∂ν)) ∧
              Tendsto (fun n => ∫ r, η r * Rₙ (σ n) r ∂ν) atTop
                (𝓝 (∫ r, η r * Rlim r ∂ν)) ∧
              (∀ᶠ n in atTop,
                (∫ r, deriv η r * Mₙ (σ n) r +
                  η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν) = -η lo * Mₙ (σ n) lo) ∧
              (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) =
                -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)))



private lemma generator_boundary
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    :
    generatorBoundaryConclusion g₀ hg hlt hKD hb hpde := by
  classical
  unfold generatorBoundaryConclusion
  intro μ₀ ν H₁ Z s pt m e W instN instI instF φ hφ hφc hJ f₀ F J u₀ U X hX Y V σ hσ hweak hpairs
    ψ hψ hψc b had μ T raw Mₙ Eₙ Rₙ Mlim Elim Rlim L hinit
  obtain ⟨B, R, _, hRp, _, _, _, _, hRw⟩ :=
    scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  obtain ⟨k, w, hw⟩ := had.exists
  have hraw := trial_test_eq g₀ (φ k) (hφ k) (hφc k) ψ hψ hψc w hw
  have hload (r : ℝ) : Integrable (fun x => F r x * ψ x) (μ r) := by
    simpa only [hraw] using
      (scalarFiniteL2SourceLoad_pair g₀ g hb (φ k) (hφ k) (hφc k) (pt r) (F r) w).1
  have hfinite := scalarFiniteCompactWeakTest g₀ hg hlt hKD hb hpde
    (φ k) (hφ k) (hφc k) (hJ k) ψ hψ hψc ⟨w, hw⟩ F s (u₀ k)
  have hLi : Integrable L ν := hfinite.2.2.2.2.2.1
  have hMV (r : ℝ) : m (pt r) (V r) b = Mlim r := (hRp (pt r) (V r)).2.1
  have hEV (r : ℝ) : e (pt r) (V r) b = Elim r :=
    (energy_physical g₀ g hb ψ hψ hψc (pt r) (V r)).2
  have hRV (r : ℝ) : R (pt r) (V r) = -Rlim r := (hRp (pt r) (V r)).2.2.2.1
  have hMX (n : ℕ) (r : ℝ) : m (pt r) (X n r) b = Mₙ n r :=
    (trial_pair_physical g₀ g hb (φ n) (hφ n) (hφc n) ψ hψ hψc (pt r) (U n r)).1
  have hEX (n : ℕ) (r : ℝ) : e (pt r) (X n r) b = Eₙ n r :=
    (trial_pair_physical g₀ g hb (φ n) (hφ n) (hφc n) ψ hψ hψc (pt r) (U n r)).2
  have hRX (n : ℕ) (r : ℝ) : R (pt r) (X n r) = -Rₙ n r := by
    have hvol := volumeMeasure_le g₀ (g (pt r))
      (lt_of_lt_of_le zero_lt_one (hb (pt r) (pt r).property).1)
      (fun x v => ((hb (pt r) (pt r).property).2 x (mem_univ x) v).2)
    have ha := (Measure.absolutelyContinuous_of_le_smul hvol).ae_eq
      (scalarCompactTrialMap_scalar g₀ (φ n) (hφ n) (hφc n) (U n r))
    refine ((hRp (pt r) (X n r)).2.2.2.1).trans (congrArg Neg.neg ?_)
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  have hmweighted (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Icc lo hi)) :
      Integrable (fun r => weight r * Mlim r) ν ∧
      (∀ n, Integrable (fun r => weight r * Mₙ n r) ν) ∧
      Tendsto (fun n => ∫ r, weight r * Mₙ (σ n) r ∂ν) atTop
        (𝓝 (∫ r, weight r * Mlim r ∂ν)) := by
    have hh := weighted_pair_limit (fun r => m (pt r)) X V σ
      (fun B => ⟨(hpairs B).1, fun n => ((hpairs B).2.2.1 n).1,
        (hpairs B).2.2.2.1⟩) b weight hweight
    simpa only [hMV, hMX] using hh
  have heweighted (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Icc lo hi)) :
      Integrable (fun r => weight r * Elim r) ν ∧
      (∀ n, Integrable (fun r => weight r * Eₙ n r) ν) ∧
      Tendsto (fun n => ∫ r, weight r * Eₙ (σ n) r ∂ν) atTop
        (𝓝 (∫ r, weight r * Elim r ∂ν)) := by
    have hh := weighted_pair_limit (fun r => e (pt r)) X V σ
      (fun B => ⟨(hpairs B).2.1, fun n => ((hpairs B).2.2.1 n).2,
        (hpairs B).2.2.2.2⟩) b weight hweight
    simpa only [hEV, hEX] using hh
  have hrweighted (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Icc lo hi)) :
      Integrable (fun r => weight r * Rlim r) ν ∧
      (∀ n, Integrable (fun r => weight r * Rₙ n r) ν) ∧
      Tendsto (fun n => ∫ r, weight r * Rₙ (σ n) r ∂ν) atTop
        (𝓝 (∫ r, weight r * Rlim r ∂ν)) := by
    have hweightLp := time_memLp hweight.neg
    let η := hweightLp.toLp (fun r => -weight r)
    obtain ⟨ℓ, hℓ, htℓ⟩ := hRw η
    have heV : (fun r => η r * R (pt r) (V r)) =ᵐ[ν] (fun r => weight r * Rlim r) := by
      filter_upwards [hweightLp.coeFn_toLp] with r hr
      change η r = -weight r at hr
      rw [hr, hRV]
      ring
    have heX (n : ℕ) : (fun r => η r * R (pt r) (Y n r)) =ᵐ[ν]
        (fun r => weight r * Rₙ n r) := by
      filter_upwards [hweightLp.coeFn_toLp, (hX n).coeFn_toLp] with r hr hx
      change η r = -weight r at hr
      change Y n r = X n r at hx
      rw [hr, hx, hRX]
      ring
    refine ⟨((hℓ V).1).congr heV, fun n => ((hℓ (Y n)).1).congr (heX n), ?_⟩
    have ht := htℓ (fun n => Y (σ n)) V hweak
    change Tendsto (fun n => ∫ r, η r * R (pt r) (Y (σ n) r) ∂ν) atTop
      (𝓝 (∫ r, η r * R (pt r) (V r) ∂ν)) at ht
    have hintV := integral_congr_ae heV
    have hintX (n : ℕ) := integral_congr_ae (heX n)
    simpa only [hintV, hintX] using ht
  have hm1 := hmweighted (fun _ => 1) continuousOn_const
  have he1 := heweighted (fun _ => 1) continuousOn_const
  have hr1 := hrweighted (fun _ => 1) continuousOn_const
  simp only [one_mul] at hm1 he1 hr1
  refine ⟨fun r => ⟨(hRp (pt r) (V r)).1,
    (energy_physical g₀ g hb ψ hψ hψc (pt r) (V r)).1,
    (hRp (pt r) (V r)).2.2.1, hload r, hMV r, hEV r⟩,
    hm1.1, he1.1, hr1.1, hLi, fun n => ⟨hm1.2.1 n, he1.2.1 n, hr1.2.1 n⟩, ?_⟩
  intro η hη hηhi
  have hmη := hmweighted (deriv η) hη.continuous_deriv_one.continuousOn
  have heη := heweighted η hη.continuous.continuousOn
  have hrη := hrweighted η hη.continuous.continuousOn
  have hlη := integrable_slab_mul hLi hη.continuous.continuousOn
  have hdint : Integrable (fun r => deriv η r * Mlim r +
      η r * (L r - Elim r - Rlim r)) ν := by
    convert ((hmη.1.add hlη).sub heη.1).sub hrη.1 using 1
    funext r
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hz : ∀ᶠ n in atTop,
      (∫ r, deriv η r * Mₙ (σ n) r + η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν) =
        -η lo * Mₙ (σ n) lo := by
    filter_upwards [hσ.tendsto_atTop.eventually had] with n hn
    have hh := scalarFiniteCompactWeakTest g₀ hg hlt hKD hb hpde
      (φ (σ n)) (hφ (σ n)) (hφc (σ n)) (hJ (σ n)) ψ hψ hψc hn F s (u₀ (σ n))
    have hi := (hh.2.2.2.2.2.2.2 η hη lo hi
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)).2
    rw [hηhi, zero_mul, zero_sub,
      intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc] at hi
    simpa only [neg_mul] using hi.symm
  have hlim : Tendsto
      (fun n => ∫ r, deriv η r * Mₙ (σ n) r + η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν)
      atTop (𝓝 (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν)) := by
    have h := ((hmη.2.2.add (tendsto_const_nhds (x := ∫ r, η r * L r ∂ν))).sub heη.2.2).sub hrη.2.2
    have hV := balance_integral hmη.1 hlη heη.1 hrη.1
    have hX (n : ℕ) := balance_integral (hmη.2.1 n) hlη (heη.2.1 n) (hrη.2.1 n)
    simpa only [hV, hX] using h
  refine ⟨hdint, hmη.2.2, heη.2.2, hrη.2.2, hz, ?_⟩
  exact tendsto_nhds_unique hlim
    (((hinit.comp hσ.tendsto_atTop).const_mul (-η lo)).congr' (hz.mono fun _ hn => hn.symm))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_sub (q : SmoothRiemannianMetric I M) (f h : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    gradFun q (fun y => f y - h y) x = gradFun q f x - gradFun q h x := by
  have he : (fun y => f y - h y) = f + (-1 : ℝ) • h := by
    ext y
    simp [sub_eq_add_neg]
  rw [he, gradFun_add q (hf.mdifferentiable (by simp)).mdifferentiableAt
    ((hh.mdifferentiable (by simp)).mdifferentiableAt.const_smul (-1)),
    gradFun_const_smul q (-1) (hh.mdifferentiable (by simp)).mdifferentiableAt]
  simp [sub_eq_add_neg]

private lemma subtract_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f d h : α → ℝ} (hf : Integrable f μ) (hdI : Integrable d μ)
    (hd : ∀ x, d x = f x - h x) :
    Integrable h μ ∧ (∫ x, d x ∂μ) = (∫ x, f x ∂μ) - ∫ x, h x ∂μ := by
  have hh : Integrable h μ := (hf.sub hdI).congr (ae_of_all _ fun x => by
    change f x - d x = h x
    rw [hd]
    ring)
  refine ⟨hh, ?_⟩
  rw [show d = fun x => f x - h x from funext hd]
  exact integral_sub hf hh

private lemma slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hR r hr


private abbrev initialWeakConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (_hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  let pTime := projIcc lo hi hlt.le
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
  let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧
    ∃ (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
      (hc : ∀ i, HasCompactSupport (v i)),
      let a := fun i => smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0)
      let W := fun n => scalarH1CountableSpan g₀ v hv hc n
      DenseRange a ∧ DenseRange (fun i => scalarH1ToL2 g₀ (a i)) ∧
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        ∃ (L : Set M) (τ : ℕ → ℕ), IsCompact L ∧ tsupport ψ ⊆ L ∧
          (∀ k, tsupport (v (τ k)) ⊆ L) ∧
          Tendsto (fun k => a (τ k)) atTop
            (𝓝 (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩))) ∧
      ∃ (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
        (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
        (hφc : ∀ n i, HasCompactSupport (φ n i))
        (hJ : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n))),
        let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
        (∀ n, J n = (W n).subtypeL) ∧
        (∀ n, LinearMap.range (J n).toLinearMap = W n) ∧
        (∀ n i, tsupport (φ n i) ⊆ ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ n (w : W n), tsupport (scalarCompactTrialFunction (φ n) w) ⊆
          ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ i, ∀ᶠ n in atTop, ∃ w : W n, J n w = a i) ∧
        (∀ m n (hmn : m ≤ n) (w : W m),
          scalarCompactTrialFunction (φ n)
            (Submodule.inclusion (scalarH1CountableSpan_mono g₀ v hv hc hmn) w) =
          scalarCompactTrialFunction (φ m) w) ∧
        ∀ (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
        let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
          (φ n) (hφ n) (hφc n) (hJ n) s f₀
        let U := fun n => scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb
          (φ n) (hφ n) (hφc n) (hJ n) F s (u₀ n)
        let X := fun n r => J n (U n r)
        let data := ‖f₀‖^2 + ‖F‖^2
        ∃ hX : ∀ n, MemLp (X n) 2 ν,
          let Y : ℕ → Z := fun n => (hX n).toLp (X n)
          ∃ (V : Z) (σ : ℕ → ℕ), StrictMono σ ∧
            (∀ ℓ : Z →L[ℝ] ℝ,
              Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) ∧
            ‖V‖^2 ≤ Filter.liminf (fun n => ‖Y n‖^2) atTop ∧
            Filter.liminf (fun n => ‖Y n‖^2) atTop ≤ A * data ∧
            (∀ B : Z,
              Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
              (∀ n, Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
                Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
              Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
              Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν))) ∧
            ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
              let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
              let Mlim := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let Elim := fun r => ∫ x, (g (pTime r)).inner x
                (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                (gradFun (g (pTime r)) ψ x) ∂μ r
              let Rlim := fun r => ∫ x, metricScalarAt (g (pTime r)) x *
                scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let L := fun r => ∫ x, F r x * ψ x ∂μ r
              (∀ r : ℝ,
                Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => (g (pTime r)).inner x
                  (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                  (gradFun (g (pTime r)) ψ x)) (μ r) ∧
                Integrable (fun x => metricScalarAt (g (pTime r)) x *
                  scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => F r x * ψ x) (μ r) ∧
                m (pTime r) (V r) b = Mlim r ∧ e (pTime r) (V r) b = Elim r) ∧
              Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
              Integrable Mlim ν ∧ Integrable Elim ν ∧ Integrable Rlim ν ∧ Integrable L ν ∧
              ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
                Integrable (fun r => deriv η r * Mlim r + η r * (L r - Elim r - Rlim r)) ν ∧
                (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) =
                  -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)

/-- The same produced Galerkin weak limit satisfies the original-data initial boundary identity. -/
theorem scalarGalerkinInitialWeakIdentity
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    initialWeakConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold initialWeakConclusion
  intro μ₀ ν H₁ Z s pt μ T m e
  obtain ⟨A,hA,v,hv,hc,hd,hdL,happ,φ,hφ,hφc,hJi,hJ,hJr,hφsup,hwsup,had,hcoh,hall⟩ :=
    scalarGalerkinAllCompactTests g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A,hA,v,hv,hc,?_⟩
  intro a W
  refine ⟨hd,hdL,happ,φ,hφ,hφc,hJi,?_⟩
  intro J
  refine ⟨hJ,hJr,hφsup,hwsup,had,hcoh,?_⟩
  intro f₀ F u₀ U X data
  obtain ⟨hX,V,σ,hσ,hweak,hlo,hhi,hpairs,_htests⟩ := hall f₀ F
  refine ⟨hX,?_⟩
  intro Y
  refine ⟨V,σ,hσ,hweak,hlo,hhi,hpairs,?_⟩
  intro ψ hψ hψc b Mlim Elim Rlim Lload
  obtain ⟨K, τ, hK, hψK, hτ, ht⟩ := happ ψ hψ hψc
  let χ := fun k => v (τ k)
  have hχ (k) : ContMDiff I 𝓘(ℝ) ∞ (χ k) := hv (τ k)
  have hχc (k) : HasCompactSupport (χ k) := hc (τ k)
  let d := fun k x => χ k x - ψ x
  let md := fun k r => ∫ x, scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
  let ed := fun k r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
    (gradFun (g (pt r)) (d k) x) ∂μ r
  let rd := fun k r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
  let ld := fun k r => ∫ x, F r x * d k x ∂μ r
  let mg := fun k r => ∫ x, scalarH1ToL2 g₀ (V r) x * χ k x ∂μ r
  let eg := fun k r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
    (gradFun (g (pt r)) (χ k) x) ∂μ r
  let rg := fun k r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V r) x * χ k x ∂μ r
  let lg := fun k r => ∫ x, F r x * χ k x ∂μ r
  have hu (n) : U n lo = u₀ n :=
    scalarFiniteL2ForcedEvolution_initial g₀ hg hlt hKD hb
      (φ n) (hφ n) (hφc n) (hJi n) F s (u₀ n)
  have hptlo : (pt lo : ℝ) = lo := by simp only [pt,projIcc_left]
  have hinit (k) : Tendsto (fun n => ∫ x, scalarCompactTrialFunction (φ n) (U n lo) x * χ k x
      ∂μ lo) atTop (𝓝 (∫ x, f₀ x * χ k x ∂riemannianVolumeMeasure I M (g lo))) := by
    have hh := (initial_pair_limit g₀ g hlt hb v hv hc hdL φ hφ hφc hJ hJi f₀
      (χ k) (hχ k) (hχc k)).2
    simpa only [hu,μ,hptlo] using hh
  have hgen (k) := generator_boundary g₀ hg hlt hKD hb hpde
    (fun n => ↥(W n)) φ hφ hφc hJi f₀ F hX V σ hσ hweak hpairs
    (χ k) (hχ k) (hχc k) (had (τ k)) (hinit k)
  obtain ⟨ℓ,hℓ⟩ := initial_functional g₀ (g lo) (hb lo s.property) f₀
  have hi0 := (hℓ ψ hψ hψc).1
  have hbd : Tendsto (fun k => ∫ x, f₀ x * χ k x ∂riemannianVolumeMeasure I M (g lo))
      atTop (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) := by
    have hh := (ℓ.continuous.tendsto b).comp ht
    have hχeq (k) := (hℓ (χ k) (hχ k) (hχc k)).2
    have hψeq := (hℓ ψ hψ hψc).2
    change Tendsto (fun k => ℓ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ (χ k) (hχ k) (hχc k)⟩)) atTop
      (𝓝 (ℓ (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩))) at hh
    simpa only [hχeq,hψeq] using hh
  obtain ⟨Q, _, _, hpass⟩ := physical_compactTest_passage g₀ hg hlt hKD hb hpde K hK
  obtain ⟨hdspace, hdtime, _, _, _, _, hdweight⟩ :=
    hpass ψ hψ hψc χ hχ hχc hψK hτ ht V F
  have hs (k : ℕ) (r : ℝ) :
      Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
      Integrable (fun x => (g (pt r)).inner x
        (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
        (gradFun (g (pt r)) ψ x)) (μ r) ∧
      Integrable (fun x => metricScalarAt (g (pt r)) x *
        scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
      Integrable (fun x => F r x * ψ x) (μ r) ∧
      md k r = mg k r - Mlim r ∧ ed k r = eg k r - Elim r ∧
      rd k r = rg k r - Rlim r ∧ ld k r = lg k r - Lload r := by
    have hm := subtract_integrable ((hgen k).1 r).1 (hdspace k r).1
      (h := fun x => scalarH1ToL2 g₀ (V r) x * ψ x)
      (fun x => by dsimp [d]; ring)
    have he := subtract_integrable ((hgen k).1 r).2.1 (hdspace k r).2.1
      (h := fun x => (g (pt r)).inner x
        (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
        (gradFun (g (pt r)) ψ x)) (fun x => by
          change (g (pt r)).inner x _ (gradFun (g (pt r)) (fun y => χ k y - ψ y) x) = _
          rw [grad_sub _ _ _ (hχ k) hψ, map_sub])
    have hr := subtract_integrable ((hgen k).1 r).2.2.1 (hdspace k r).2.2.1
      (h := fun x => metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x)
      (fun x => by dsimp [d]; ring)
    have hl := subtract_integrable ((hgen k).1 r).2.2.2.1 (hdspace k r).2.2.2.1
      (h := fun x => F r x * ψ x) (fun x => by dsimp [d]; ring)
    exact ⟨hm.1, he.1, hr.1, hl.1, hm.2, he.2, hr.2, hl.2⟩
  have hmEq (k r) : md k r = mg k r - Mlim r := (hs k r).2.2.2.2.1
  have heEq (k r) : ed k r = eg k r - Elim r := (hs k r).2.2.2.2.2.1
  have hrEq (k r) : rd k r = rg k r - Rlim r := (hs k r).2.2.2.2.2.2.1
  have hlEq (k r) : ld k r = lg k r - Lload r := (hs k r).2.2.2.2.2.2.2
  have hmI : Integrable Mlim ν :=
    (subtract_integrable (hgen 0).2.1 (hdtime 0).1 (hmEq 0)).1
  have heI : Integrable Elim ν :=
    (subtract_integrable (hgen 0).2.2.1 (hdtime 0).2.1 (heEq 0)).1
  have hrI : Integrable Rlim ν :=
    (subtract_integrable (hgen 0).2.2.2.1 (hdtime 0).2.2.1 (hrEq 0)).1
  have hlI : Integrable Lload ν :=
    (subtract_integrable (hgen 0).2.2.2.2.1 (hdtime 0).2.2.2 (hlEq 0)).1
  obtain ⟨_, _, _, hmass, _⟩ := scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  refine ⟨fun r => ⟨(hs 0 r).1, (hs 0 r).2.1, (hs 0 r).2.2.1,
    (hs 0 r).2.2.2.1, (hmass (pt r) (V r)).2.1,
    (energy_physical g₀ g hb ψ hψ hψc (pt r) (V r)).2⟩,
    hi0, hmI, heI, hrI, hlI, ?_⟩
  intro η hη hηhi
  have hmη := slab_mul hmI hη.continuous_deriv_one.continuousOn
  have heη := slab_mul heI hη.continuous.continuousOn
  have hrη := slab_mul hrI hη.continuous.continuousOn
  have hlη := slab_mul hlI hη.continuous.continuousOn
  have hi : Integrable (fun r => deriv η r * Mlim r +
      η r * (Lload r - Elim r - Rlim r)) ν := by
    convert ((hmη.add hlη).sub heη).sub hrη using 1
    funext r
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  refine ⟨hi, ?_⟩
  obtain ⟨hdI, hdlim⟩ := hdweight η hη
  have hbalance (k) : (∫ r, deriv η r * mg k r +
      η r * (lg k r - eg k r - rg k r) ∂ν) =
      -η lo * ∫ x, f₀ x * χ k x ∂riemannianVolumeMeasure I M (g lo) :=
    ((hgen k).2.2.2.2.2.2 η hη hηhi).2.2.2.2.2
  have hint (k) : (∫ r, deriv η r * md k r +
      η r * (ld k r - ed k r - rd k r) ∂ν) =
      (-η lo * ∫ x, f₀ x * χ k x ∂riemannianVolumeMeasure I M (g lo)) -
      (∫ r, deriv η r * Mlim r + η r * (Lload r - Elim r - Rlim r) ∂ν) := by
    have hgi := ((hgen k).2.2.2.2.2.2 η hη hηhi).1
    have hx : (fun r => deriv η r * md k r + η r * (ld k r - ed k r - rd k r)) =
        fun r => (deriv η r * mg k r + η r * (lg k r - eg k r - rg k r)) -
          (deriv η r * Mlim r + η r * (Lload r - Elim r - Rlim r)) := by
      funext r
      rw [hmEq, heEq, hrEq, hlEq]
      ring
    rw [hx, integral_sub hgi hi, hbalance]
  have hbound := (hbd.const_mul (-η lo)).sub_const
    (∫ r, deriv η r * Mlim r + η r * (Lload r - Elim r - Rlim r) ∂ν)
  have hh := tendsto_nhds_unique hdlim
    (hbound.congr' (Eventually.of_forall fun k => (hint k).symm))
  exact (sub_eq_zero.mp hh.symm).symm


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
