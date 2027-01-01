/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinInitialWeakIdentity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Canonical scalar compact-test representatives

The actual weak-limit physical mass has a unique scalar absolutely continuous
representative, anchored at the original initial datum.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma ac_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith (Real.toNNReal (max 0 R)) f (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd
    intro t ht
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.coe_toNNReal' (max 0 R), max_eq_left (le_max_left 0 R)] using
      (hR t ht).trans (le_max_right 0 R)
  rw [← uIcc_of_le hab] at hl
  exact hl.absolutelyContinuousOnInterval

private lemma slab_mul {lo hi : ℝ} {f w : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Icc lo hi)))
    (hw : ContinuousOn w (Icc lo hi)) :
    Integrable (fun r => w r * f r) (volume.restrict (Icc lo hi)) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  apply hf.bdd_mul (c := R) (hw.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hR t ht

private lemma ac_balance {lo hi : ℝ} (hlt : lo < hi) {f d : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f lo hi)
    (hd : Integrable d (volume.restrict (Icc lo hi)))
    (hder : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    Integrable (fun r => deriv η r * f r + η r * d r) (volume.restrict (Icc lo hi)) ∧
    (∫ r in Icc lo hi, deriv η r * f r + η r * d r) = η hi * f hi - η lo * f lo := by
  have hfc : ContinuousOn f (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hf.continuousOn
  have hηac : AbsolutelyContinuousOnInterval η lo hi :=
    ac_of_deriv hlt.le (fun t _ => (hη.differentiable (by decide) t).hasDerivAt.hasDerivWithinAt)
      hη.continuous_deriv_one.continuousOn
  refine ⟨(slab_mul hfc.integrableOn_Icc hη.continuous_deriv_one.continuousOn).add
    (slab_mul hd hη.continuous.continuousOn),?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
  calc
    _ = ∫ r in lo..hi, deriv η r * f r + η r * deriv f r := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hs : uIoc lo hi ⊆ Icc lo hi := by
        rw [uIoc_of_le hlt.le]
        exact Ioc_subset_Icc_self
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hder] with r hr
      rw [hr.deriv]
    _ = _ := hηac.integral_deriv_mul_eq_sub hf

private lemma scalar_trace {lo hi : ℝ} (hlt : lo < hi) {M d : ℝ → ℝ}
    (hM : Integrable M (volume.restrict (Icc lo hi)))
    (hd : Integrable d (volume.restrict (Icc lo hi))) (I₀ : ℝ)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
      Integrable (fun r => deriv η r * M r + η r * d r) (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, deriv η r * M r + η r * d r) = -η lo * I₀) :
    let f := fun t => I₀ + ∫ r in lo..t, d r
    AbsolutelyContinuousOnInterval f lo hi ∧ ContinuousOn f (Icc lo hi) ∧
    M =ᵐ[volume.restrict (Icc lo hi)] f ∧ f lo = I₀ ∧
    (∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r) ∧
    (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, f t - f s = ∫ r in s..t, d r) ∧
    Tendsto f (𝓝[Icc lo hi] lo) (𝓝 I₀) ∧
    (∀ t ∈ Icc lo hi, Tendsto f (𝓝[Icc lo hi] t) (𝓝 (f t))) ∧
    (∀ z : ℝ → ℝ, ContinuousOn z (Icc lo hi) → z =ᵐ[volume.restrict (Icc lo hi)] M →
      EqOn z f (Icc lo hi)) ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r * M r + η r * d r) (volume.restrict (Icc lo hi)) ∧
      (∫ r in Icc lo hi, deriv η r * M r + η r * d r) = η hi * f hi - η lo * I₀ := by
  let f := fun t => I₀ + ∫ r in lo..t, d r
  have hint : IntervalIntegrable d volume lo hi := by
    rw [intervalIntegrable_iff', uIcc_of_le hlt.le]
    exact hd
  have hlo : lo ∈ uIcc lo hi := by simp
  have hac : AbsolutelyContinuousOnInterval f lo hi :=
    ((LipschitzWith.const I₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral hlo)
  have hfc : ContinuousOn f (Icc lo hi) := by
    simpa only [uIcc_of_le hlt.le] using hac.continuousOn
  have hf0 : f lo = I₀ := by simp [f]
  have hfder : ∀ᵐ r ∂volume.restrict (Icc lo hi), HasDerivAt f (d r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with r hr hrK
    exact (hr (by simpa only [uIcc_of_le hlt.le] using hrK) lo hlo).const_add I₀
  have heq : M =ᵐ[volume.restrict (Icc lo hi)] f := by
    apply ae_eq_of_integral_contDiff_smul_eq hM.locallyIntegrable
      hfc.integrableOn_Icc.locallyIntegrable
    intro φ hφ _hφc
    let η := fun t => ∫ r in hi..t, φ r
    have hηd (r : ℝ) : HasDerivAt η (φ r) r :=
      (hφ.continuous.integral_hasStrictDerivAt hi r).hasDerivAt
    have hηder : deriv η = φ := funext (fun r => (hηd r).deriv)
    have hη : ContDiff ℝ 1 η := contDiff_one_iff_deriv.mpr
      ⟨fun r => (hηd r).differentiableAt, hηder.symm ▸ hφ.continuous⟩
    have hηhi : η hi = 0 := by simp [η]
    have ha := (hw η hη hηhi).2
    have hb := (ac_balance hlt hac hd hfder η hη).2
    rw [hηhi,zero_mul,zero_sub,hf0] at hb
    have hMm := slab_mul hM hη.continuous_deriv_one.continuousOn
    have hfm := slab_mul hfc.integrableOn_Icc hη.continuous_deriv_one.continuousOn
    have hdm := slab_mul hd hη.continuous.continuousOn
    rw [integral_add hMm hdm] at ha
    rw [integral_add hfm hdm] at hb
    have hh : (∫ r in Icc lo hi, deriv η r * M r) = ∫ r in Icc lo hi, deriv η r * f r := by
      linarith
    simpa only [smul_eq_mul,hηder] using hh
  refine ⟨hac,hfc,heq,hf0,hfder,?_,?_,fun t ht => hfc t ht,?_,?_⟩
  · intro s hs t ht
    have hsint : IntervalIntegrable d volume lo s :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hd (uIcc_subset_Icc ⟨le_rfl,hlt.le⟩ hs))
    have htint : IntervalIntegrable d volume s t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hd (uIcc_subset_Icc hs ht))
    dsimp only [f]
    have h := intervalIntegral.integral_add_adjacent_intervals hsint htint
    linarith
  · change Tendsto f (𝓝[Icc lo hi] lo) (𝓝 I₀)
    rw [← hf0]
    exact hfc lo ⟨le_rfl,hlt.le⟩
  · intro z hz hzm
    exact Measure.eqOn_Icc_of_ae_eq volume hlt.ne (hzm.trans heq) hz hfc
  · intro η hη
    have hbal := ac_balance hlt hac hd hfder η hη
    have hfun : (fun r => deriv η r * M r + η r * d r) =ᵐ[volume.restrict (Icc lo hi)]
        (fun r => deriv η r * f r + η r * d r) := by
      filter_upwards [heq] with r hr
      rw [hr]
    refine ⟨hbal.1.congr hfun.symm, (integral_congr_ae hfun).trans ?_⟩
    simpa only [hf0] using hbal.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the native Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev compactTraceConclusion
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
              (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
                Integrable (fun r => deriv η r * Mlim r + η r * (L r - Elim r - Rlim r)) ν ∧
                (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) =
                  -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) ∧
              let I₀ := ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
              let rhs := fun r => L r - Elim r - Rlim r
              let mhat := fun t => I₀ + ∫ r in lo..t, rhs r
              Integrable rhs ν ∧
              AbsolutelyContinuousOnInterval mhat lo hi ∧
              ContinuousOn mhat (Icc lo hi) ∧
              Mlim =ᵐ[ν] mhat ∧
              mhat lo = I₀ ∧
              (∀ᵐ r ∂ν, HasDerivAt mhat (rhs r) r) ∧
              (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi,
                mhat t - mhat s = ∫ r in s..t, rhs r) ∧
              Tendsto mhat (𝓝[Icc lo hi] lo) (𝓝 I₀) ∧
              (∀ t ∈ Icc lo hi, Tendsto mhat (𝓝[Icc lo hi] t) (𝓝 (mhat t))) ∧
              (∀ z : ℝ → ℝ, ContinuousOn z (Icc lo hi) → z =ᵐ[ν] Mlim →
                EqOn z mhat (Icc lo hi)) ∧
              ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
                Integrable (fun r => deriv η r * Mlim r + η r * rhs r) ν ∧
                (∫ r, deriv η r * Mlim r + η r * rhs r ∂ν) =
                  η hi * mhat hi - η lo * I₀


/-- The actual same-subsequence physical compact-test mass has its canonical scalar
absolutely continuous representative, original lower value and both endpoint terms. -/
theorem scalarGalerkinCompactTrace
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    compactTraceConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold compactTraceConclusion
  intro μ₀ ν H₁ Z s pt μ T m e
  obtain ⟨A,hA,v,hv,hc,hd,hdL,happ,φ,hφ,hφc,hJi,hJ,hJr,hφsup,hwsup,had,hcoh,hall⟩ :=
    scalarGalerkinInitialWeakIdentity g₀ hg hlt hKD hb hpde κ hκ hR
  refine ⟨A,hA,v,hv,hc,?_⟩
  intro a W
  refine ⟨hd,hdL,happ,φ,hφ,hφc,hJi,?_⟩
  intro J
  refine ⟨hJ,hJr,hφsup,hwsup,had,hcoh,?_⟩
  intro f₀ F u₀ U X data
  obtain ⟨hX,V,σ,hσ,hweak,hlo,hhi,hpairs,htests⟩ := hall f₀ F
  refine ⟨hX,?_⟩
  intro Y
  refine ⟨V,σ,hσ,hweak,hlo,hhi,hpairs,?_⟩
  intro ψ hψ hψc b Mlim Elim Rlim Lload
  obtain ⟨hsp,hinit,hM,hE,hRint,hL,hw⟩ := htests ψ hψ hψc
  refine ⟨hsp,hinit,hM,hE,hRint,hL,hw,?_⟩
  intro I₀ rhs mhat
  have hrhs : Integrable rhs ν := (hL.sub hE).sub hRint
  exact ⟨hrhs,scalar_trace hlt hM hrhs I₀ hw⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
