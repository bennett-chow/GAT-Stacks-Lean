/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteCompactWeakTest
import RicciFlow.Analysis.Sobolev.ScalarGalerkinWeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy

/-!
# Physical compact weak identities on the same Galerkin subsequence

The produced native weak limit satisfies every eventually range-admissible compact
physical test, with actual gradient and curvature terms and no further extraction.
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

private abbrev compactWeakLimitConclusion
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
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧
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
      let data := ‖f₀‖ ^ 2 + ‖F‖ ^ 2
      ∃ hX : ∀ n, MemLp (X n) 2 ν,
        let Y : ℕ → Z := fun n => (hX n).toLp (X n)
        ∃ (V : Z) (σ : ℕ → ℕ), StrictMono σ ∧
          (∀ ℓ : Z →L[ℝ] ℝ,
            Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) ∧
          ‖V‖ ^ 2 ≤ Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ∧
          Filter.liminf (fun n => ‖Y n‖ ^ 2) atTop ≤ A * data ∧
          (∀ B : Z,
            Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
            Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
            (∀ n,
              Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
            Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
            Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν)
              atTop (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν))) ∧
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
            (∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → η lo = 0 → η hi = 0 →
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
                  η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν) = 0) ∧
              (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) = 0))


/-- One produced Galerkin weak subsequence satisfies every eventually admissible
compact physical test, preserving the original norm liminf and all Bochner pairings. -/
theorem scalarGalerkinCompactWeakLimit
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    compactWeakLimitConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold compactWeakLimitConclusion
  intro μ₀ ν H₁ Z s pt m e
  obtain ⟨A, hA, hall⟩ := scalarGalerkinWeakCompactness g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A, hA, ?_⟩
  intro W instN instI instF φ hφ hφc hJ f₀ F J u₀ U X data
  obtain ⟨hX, V, σ, hσ, hweak, hlo, hhi, hpairs⟩ := hall W φ hφ hφc hJ f₀ F
  refine ⟨hX, ?_⟩
  intro Y
  refine ⟨V, σ, hσ, hweak, hlo, hhi, hpairs, ?_⟩
  intro ψ hψ hψc b had μ T raw Mₙ Eₙ Rₙ Mlim Elim Rlim L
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
  intro η hη hηlo hηhi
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
      (∫ r, deriv η r * Mₙ (σ n) r + η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν) = 0 := by
    filter_upwards [hσ.tendsto_atTop.eventually had] with n hn
    have hh := scalarFiniteCompactWeakTest g₀ hg hlt hKD hb hpde
      (φ (σ n)) (hφ (σ n)) (hφc (σ n)) (hJ (σ n)) ψ hψ hψc hn F s (u₀ (σ n))
    have hi := (hh.2.2.2.2.2.2.2 η hη lo hi
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)).2
    rw [hηlo, hηhi, zero_mul, zero_mul, sub_self,
      intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc] at hi
    exact hi.symm
  have hlim : Tendsto
      (fun n => ∫ r, deriv η r * Mₙ (σ n) r + η r * (L r - Eₙ (σ n) r - Rₙ (σ n) r) ∂ν)
      atTop (𝓝 (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν)) := by
    have h := ((hmη.2.2.add (tendsto_const_nhds (x := ∫ r, η r * L r ∂ν))).sub heη.2.2).sub hrη.2.2
    have hV := balance_integral hmη.1 hlη heη.1 hrη.1
    have hX (n : ℕ) := balance_integral (hmη.2.1 n) hlη (heη.2.1 n) (hrη.2.1 n)
    simpa only [hV, hX] using h
  refine ⟨hdint, hmη.2.2, heη.2.2, hrη.2.2, hz, ?_⟩
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hz.mono fun _ hn => hn.symm))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
