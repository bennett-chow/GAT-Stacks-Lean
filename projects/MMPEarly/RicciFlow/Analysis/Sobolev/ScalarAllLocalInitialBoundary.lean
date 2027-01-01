/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarAllLocalCompactness
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactTest
import RicciFlow.Analysis.Sobolev.ScalarGalerkinWeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarH1CompactCutoff
import DifferentialGeometry.Analysis.Integration.Lp.Steklov

/-!
# Original initial data in an all-local weak limit

The same selected source and native H¹ field retain every compact cutoff limit and the
physical weak equation with its original lower boundary datum. No time-Lp point trace is used.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma holder_mixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ} (η : Lp ℝ 2 μ) (f : Lp V 2 μ) :
    (∫ x, ‖η x‖ * ‖f x‖ ∂μ) ≤ ‖η‖ * ‖f‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖η x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp η).norm)
    (show MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp f).norm)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [norm_norm, Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma exists_weighted_load {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : ℝ → V →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × V => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖) (μ : Measure ℝ) (η : Lp ℝ 2 μ) :
    ∃ ℓ : Lp V 2 μ →L[ℝ] ℝ, ∀ f : Lp V 2 μ,
      Integrable (fun r => η r * R r (f r)) μ ∧
      ℓ f = ∫ r, η r * R r (f r) ∂μ ∧ |ℓ f| ≤ B * ‖η‖ * ‖f‖ := by
  have hmeas (f : Lp V 2 μ) : AEStronglyMeasurable (fun r => η r * R r (f r)) μ :=
    (Lp.memLp η).aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp f).aestronglyMeasurable))
  have hpoint (f : Lp V 2 μ) (r : ℝ) : ‖η r * R r (f r)‖ ≤ B * (‖η r‖ * ‖f r‖) := by
    rw [norm_mul, Real.norm_eq_abs (R r (f r))]
    calc
      _ ≤ ‖η r‖ * (B * ‖f r‖) := mul_le_mul_of_nonneg_left (hb r (f r)) (norm_nonneg _)
      _ = _ := by ring
  have hi (f : Lp V 2 μ) : Integrable (fun r => η r * R r (f r)) μ := by
    apply (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B).mono' (hmeas f)
    exact ae_of_all _ (hpoint f)
  have hbound (f : Lp V 2 μ) : |∫ r, η r * R r (f r) ∂μ| ≤ B * ‖η‖ * ‖f‖ := by
    calc
      _ ≤ ∫ r, ‖η r * R r (f r)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ r, B * (‖η r‖ * ‖f r‖) ∂μ := integral_mono (hi f).norm
        (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B) (hpoint f)
      _ = B * (∫ r, ‖η r‖ * ‖f r‖ ∂μ) := integral_const_mul _ _
      _ ≤ B * (‖η‖ * ‖f‖) := mul_le_mul_of_nonneg_left (holder_mixed η f) hB
      _ = _ := by ring
  let L : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ r, η r * R r (f r) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (hi f) (hi k)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with r hr
        simp only [hr, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with r hr
        simp only [hr, Pi.smul_apply, map_smul, smul_eq_mul]
        ring }
  let ℓ := L.mkContinuous (B * ‖η‖) (fun f => hbound f)
  exact ⟨ℓ, fun f => ⟨hi f, rfl, hbound f⟩⟩

private lemma weighted_limit {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {lo hi : ℝ} (R : ℝ → Y →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × Y => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖)
    (z : ℕ → Lp Y 2 (volume.restrict (Icc lo hi)))
    (a : Lp Y 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ ℓ : Lp Y 2 (volume.restrict (Icc lo hi)) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (z n)) atTop (𝓝 (ℓ a)))
    (η : ℝ → ℝ) (hη : ContinuousOn η (Icc lo hi)) :
    Integrable (fun r => η r * R r (a r)) (volume.restrict (Icc lo hi)) ∧
    (∀ n, Integrable (fun r => η r * R r (z n r)) (volume.restrict (Icc lo hi))) ∧
    Tendsto (fun n => ∫ r, η r * R r (z n r) ∂volume.restrict (Icc lo hi)) atTop
      (𝓝 (∫ r, η r * R r (a r) ∂volume.restrict (Icc lo hi))) := by
  have hηp : MemLp η 2 (volume.restrict (Icc lo hi)) :=
by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
    apply MemLp.of_bound (hη.aestronglyMeasurable measurableSet_Icc) C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hC r hr
  let h := hηp.toLp η
  obtain ⟨ℓ,hℓ⟩ := exists_weighted_load R hc hB hb (volume.restrict (Icc lo hi)) h
  have he (v : Lp Y 2 (volume.restrict (Icc lo hi))) :
      (fun r => h r * R r (v r)) =ᵐ[volume.restrict (Icc lo hi)]
        (fun r => η r * R r (v r)) := by
    filter_upwards [hηp.coeFn_toLp] with r hr
    rw [hr]
  have hh (v : Lp Y 2 (volume.restrict (Icc lo hi))) :=
    (hℓ v).2.1.trans (integral_congr_ae (he v))
  refine ⟨(hℓ a).1.congr (he a),fun n => (hℓ (z n)).1.congr (he (z n)),?_⟩
  simpa only [hh] using hw ℓ


private lemma weighted_limit_ae {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {lo hi : ℝ} (R : ℝ → Y →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × Y => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖)
    (z : ℕ → Lp Y 2 (volume.restrict (Icc lo hi)))
    (a : Lp Y 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ ℓ : Lp Y 2 (volume.restrict (Icc lo hi)) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (z n)) atTop (𝓝 (ℓ a)))
    (zn : ℕ → ℝ → ℝ) (v : ℝ → ℝ)
    (hz : ∀ n, zn n =ᵐ[volume.restrict (Icc lo hi)] (fun r => R r (z n r)))
    (hv : v =ᵐ[volume.restrict (Icc lo hi)] (fun r => R r (a r)))
    (η : ℝ → ℝ) (hη : ContinuousOn η (Icc lo hi)) :
    Integrable (fun r => η r * v r) (volume.restrict (Icc lo hi)) ∧
    (∀ n, Integrable (fun r => η r * zn n r) (volume.restrict (Icc lo hi))) ∧
    Tendsto (fun n => ∫ r, η r * zn n r ∂volume.restrict (Icc lo hi)) atTop
      (𝓝 (∫ r, η r * v r ∂volume.restrict (Icc lo hi))) := by
  have he : (fun r => η r * v r) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => η r * R r (a r)) := by
    filter_upwards [hv] with r hr
    rw [hr]
  have hen (n : ℕ) : (fun r => η r * zn n r) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => η r * R r (z n r)) := by
    filter_upwards [hz n] with r hr
    rw [hr]
  obtain ⟨hi,hin,hl⟩ := weighted_limit R hc hB hb z a hw η hη
  refine ⟨hi.congr he.symm,fun n => (hin n).congr (hen n).symm,?_⟩
  simpa only [integral_congr_ae he, integral_congr_ae (hen _)] using hl

private lemma integrable_four {μ : Measure ℝ}
    {p l e c : ℝ → ℝ} (hp : Integrable p μ) (hl : Integrable l μ)
    (he : Integrable e μ) (hc : Integrable c μ) :
    Integrable (fun r => p r + (l r-e r-c r)) μ :=
  hp.add ((hl.sub he).sub hc)

private lemma integral_four {μ : Measure ℝ}
    {p l e c : ℝ → ℝ} (hp : Integrable p μ) (hl : Integrable l μ)
    (he : Integrable e μ) (hc : Integrable c μ) :
    (∫ r, p r + (l r-e r-c r) ∂μ) =
      (∫ r, p r ∂μ) + ((∫ r, l r ∂μ)-(∫ r, e r ∂μ)-(∫ r, c r ∂μ)) := by
  have h1 := integral_sub hl he
  have h2 := integral_sub (hl.sub he) hc
  have h3 := integral_add hp ((hl.sub he).sub hc)
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [h1] at h2
  rw [h2] at h3
  exact h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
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

omit [I.Boundaryless] in
private lemma source_test_map
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
    ∃ B : ℝ, 0 ≤ B ∧ ∃ S : ℝ → L →L[ℝ] ℝ,
      Continuous (fun p : ℝ × L => S p.1 p.2) ∧
      (∀ r f, |S r f| ≤ B * ‖f‖) ∧
      ∀ r f, Integrable (fun x => f x * ψ x)
          (riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) ∧
        S r f = ∫ x, f x * ψ x
          ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)) := by
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let pt := projIcc lo hi hlt.le
  have hψp : MemLp ψ 2 μ₀ := by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2
  let fψ := hψp.toLp ψ
  let J := fun r => (scalarMetricMassEquiv g₀ g hb (pt r)).toContinuousLinearMap
  let S := fun r => (J r).flip fψ
  let c := Real.sqrt (C ^ Module.finrank ℝ E)
  refine ⟨c * ‖fψ‖,mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),S,?_,?_,?_⟩
  · exact (((scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1.comp
      ((continuous_projIcc (h := hlt.le)).prodMap continuous_id)).clm_apply continuous_const)
  · intro r f
    change |J r f fψ| ≤ _
    calc
      _ ≤ ‖J r‖ * ‖f‖ * ‖fψ‖ := by simpa only [Real.norm_eq_abs] using (J r).le_opNorm₂ f fψ
      _ ≤ c * ‖f‖ * ‖fψ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scalarMetricMassEquiv_bounds g₀ g hb (pt r)).1
          (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · intro r f
    have hv : riemannianVolumeMeasure I M (g (pt r)) ≤ ENNReal.ofReal c • μ₀ :=
      volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
        (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
    have he : (fun x => f x * fψ x) =ᵐ[riemannianVolumeMeasure I M (g (pt r))]
        (fun x => f x * ψ x) := by
      filter_upwards [Measure.absolutelyContinuous_of_le_smul hv hψp.coeFn_toLp] with x hx
      rw [hx]
    have hp := scalarMetricMassEquiv_pair g₀ g hb (pt r) f fψ
    exact ⟨hp.1.congr he,hp.2.1.trans (integral_congr_ae he)⟩

private lemma family_test_continuous
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (b : TensorH1Compl g₀ 0 0) :
    Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le p.1) p.2 b) ∧
    Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le p.1) p.2 b) := by
  have hm : Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      (projIcc lo hi hlt.le p.1, (p.2, b))) :=
    ((continuous_projIcc (h := hlt.le)).comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)
  have hc := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  constructor
  · exact Continuous.comp
      (g := fun p : Icc lo hi × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
        scalarMetricFamilyMass g₀ g hb p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × TensorH1Compl g₀ 0 0 => (projIcc lo hi hlt.le p.1, (p.2, b)))
      hc.1 hm
  · exact Continuous.comp
      (g := fun p : Icc lo hi × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
        scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × TensorH1Compl g₀ 0 0 => (projIcc lo hi hlt.le p.1, (p.2, b)))
      hc.2 hm

private lemma test_maps
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
    let X := TensorH1Compl g₀ 0 0
    let pt := projIcc lo hi hlt.le
    let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
    let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    ∃ BM BR BL : ℝ, 0 ≤ BM ∧ 0 ≤ BR ∧ 0 ≤ BL ∧
      ∃ P Q R : ℝ → X →L[ℝ] ℝ, ∃ S : ℝ → L →L[ℝ] ℝ,
      Continuous (fun p : ℝ × X => P p.1 p.2) ∧
      Continuous (fun p : ℝ × X => Q p.1 p.2) ∧
      Continuous (fun p : ℝ × X => R p.1 p.2) ∧
      Continuous (fun p : ℝ × L => S p.1 p.2) ∧
      (∀ r a, |P r a| ≤ BM * ‖a‖) ∧ (∀ r a, |Q r a| ≤ BM * ‖a‖) ∧
      (∀ r a, |R r a| ≤ BR * ‖a‖) ∧ (∀ r f, |S r f| ≤ BL * ‖f‖) ∧
      (∀ r a,
        Integrable (fun x => scalarH1ToL2 g₀ a x * ψ x) (μ r) ∧
        P r a = ∫ x, scalarH1ToL2 g₀ a x * ψ x ∂μ r ∧
        Integrable (fun x => (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) a) x) (gradFun (g (pt r)) ψ x)) (μ r) ∧
        Q r a = ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) a) x) (gradFun (g (pt r)) ψ x) ∂μ r ∧
        Q r a = scalarMetricFamilyEnergy g₀ g hb (pt r) a bψ ∧
        Integrable (fun x => metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ a x * ψ x) (μ r) ∧
        R r a = ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ a x * ψ x ∂μ r) ∧
      (∀ r f, Integrable (fun x => f x * ψ x) (μ r) ∧ S r f = ∫ x, f x * ψ x ∂μ r) := by
  intro L X pt μ bψ T
  obtain ⟨BR,R0,hBR,hphys,hRc,_,_,_,_⟩ :=
    scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  obtain ⟨BL,hBL,S,hSc,hSb,hSp⟩ := source_test_map g₀ hg hlt hKD hb ψ hψ hψc
  let BM := Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖bψ‖
  have hC : 0 ≤ C := le_trans zero_le_one (hb lo (left_mem_Icc.mpr hlt.le)).1
  have hBM : 0 ≤ BM := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (norm_nonneg _)
  let P := fun r => (scalarMetricFamilyMass g₀ g hb (pt r)).flip bψ
  let Q := fun r => (scalarMetricFamilyEnergy g₀ g hb (pt r)).flip bψ
  let R := fun r => -R0 (pt r)
  refine ⟨BM,BR,BL,hBM,hBR,hBL,P,Q,R,S,?_,?_,?_,hSc,?_,?_,?_,hSb,?_,hSp⟩
  · exact (family_test_continuous g₀ hg hlt hKD hb bψ).1
  · exact (family_test_continuous g₀ hg hlt hKD hb bψ).2
  · exact (hRc.comp ((continuous_projIcc (h := hlt.le)).prodMap continuous_id)).neg
  · intro r a
    simpa only [P,ContinuousLinearMap.flip_apply,BM,mul_assoc,mul_left_comm,mul_comm] using
      (scalarMetricFamilyForms_bound g₀ g hb (pt r) a bψ).1
  · intro r a
    simpa only [Q,ContinuousLinearMap.flip_apply,BM,mul_assoc,mul_left_comm,mul_comm] using
      (scalarMetricFamilyForms_bound g₀ g hb (pt r) a bψ).2
  · intro r a
    simpa only [R,neg_apply,abs_neg] using (hphys (pt r) a).2.2.2.2
  · intro r a
    have he := energy_physical g₀ g hb ψ hψ hψc (pt r) a
    refine ⟨(hphys (pt r) a).1,(hphys (pt r) a).2.1,he.1,he.2,rfl,
      (hphys (pt r) a).2.2.1,?_⟩
    change -(R0 (pt r) a) = _
    rw [(hphys (pt r) a).2.2.2.1,neg_neg]

private lemma initial_test_closure
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (f : ℕ → L) (f₀ : L),
      (∀ ℓ : L →L[ℝ] ℝ, Tendsto (fun n => ℓ (f n)) atTop (𝓝 (ℓ f₀))) →
      ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f n x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      ∀ (Flim : Lp L 2 ν) (Vlim : Lp X 2 ν),
        (∀ ℓ : Lp L 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (F n)) atTop (𝓝 (ℓ Flim))) →
        (∀ ℓ : Lp X 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (V n)) atTop (𝓝 (ℓ Vlim))) →
        ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
          let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
          let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
          let w := fun r => scalarH1ToL2 g₀ (Vlim r)
          let P := fun r => ∫ x, w r x * ψ x ∂μ r
          let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
          let Energy := fun r => ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
            (gradFun (g (pt r)) ψ x) ∂μ r
          let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
          let Pn := fun n r => ∫ x, u n (pt r) x * ψ x ∂μ r
          let Ln := fun n r => ∫ x, F n r x * ψ x ∂μ r
          let En := fun n r => e (pt r) (V n r) bψ
          let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
          (∀ r : ℝ,
            Integrable (fun x => w r x * ψ x) (μ r) ∧
            Integrable (fun x => Flim r x * ψ x) (μ r) ∧
            Integrable (fun x => (g (pt r)).inner x
              (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
              (gradFun (g (pt r)) ψ x)) (μ r) ∧
            Integrable (fun x => metricScalarAt (g (pt r)) x * w r x * ψ x) (μ r) ∧
            e (pt r) (Vlim r) bψ = Energy r) ∧
          Integrable P ν ∧ Integrable Load ν ∧ Integrable Energy ν ∧ Integrable Curv ν ∧
          (∀ n, Integrable (Pn n) ν ∧ Integrable (Ln n) ν ∧
            Integrable (En n) ν ∧ Integrable (Rn n) ν) ∧
          Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
          (∀ n, Integrable (fun x => f n x * ψ x)
            (riemannianVolumeMeasure I M (g lo))) ∧
          Tendsto (fun n => ∫ x, f n x * ψ x ∂riemannianVolumeMeasure I M (g lo))
            atTop (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
            Integrable (fun r => deriv η r * P r) ν ∧
            Integrable (fun r => η r * Load r) ν ∧
            Integrable (fun r => η r * Energy r) ν ∧
            Integrable (fun r => η r * Curv r) ν ∧
            (∀ n, Integrable (fun r => deriv η r * Pn n r) ν ∧
              Integrable (fun r => η r * Ln n r) ν ∧
              Integrable (fun r => η r * En n r) ν ∧
              Integrable (fun r => η r * Rn n r) ν) ∧
            Tendsto (fun n => ∫ r, deriv η r * Pn n r ∂ν) atTop
              (𝓝 (∫ r, deriv η r * P r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Ln n r ∂ν) atTop
              (𝓝 (∫ r, η r * Load r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * En n r ∂ν) atTop
              (𝓝 (∫ r, η r * Energy r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Rn n r ∂ν) atTop
              (𝓝 (∫ r, η r * Curv r ∂ν)) ∧
            Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν ∧
            (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) =
              -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo) := by
  intro μ₀ L X K ν pt μ e f f₀ hf F V u hae hw Flim Vlim hF hV ψ hψ hψc
  dsimp only
  let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let w := fun r => scalarH1ToL2 g₀ (Vlim r)
  let P := fun r => ∫ x, w r x * ψ x ∂μ r
  let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
  let Energy := fun r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
    (gradFun (g (pt r)) ψ x) ∂μ r
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
  let Pn := fun n r => ∫ x, u n (pt r) x * ψ x ∂μ r
  let Ln := fun n r => ∫ x, F n r x * ψ x ∂μ r
  let En := fun n r => e (pt r) (V n r) bψ
  let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
  obtain ⟨BM,BR,BL,hBM,hBR,hBL,Pm,Qm,Rm,Sm,hPc,hQc,hRc,hSc,hPb,hQb,hRb,hSb,hp,hs⟩ :=
    test_maps g₀ hg hlt hKD hb hpde ψ hψ hψc
  have hPe : P =ᵐ[ν] (fun r => Pm r (Vlim r)) := ae_of_all _ fun r => (hp r (Vlim r)).2.1.symm
  have hLe : Load =ᵐ[ν] (fun r => Sm r (Flim r)) := ae_of_all _ fun r => (hs r (Flim r)).2.symm
  have hEe : Energy =ᵐ[ν] (fun r => Qm r (Vlim r)) :=
    ae_of_all _ fun r => (hp r (Vlim r)).2.2.2.1.symm
  have hCe : Curv =ᵐ[ν] (fun r => Rm r (Vlim r)) :=
    ae_of_all _ fun r => (hp r (Vlim r)).2.2.2.2.2.2.symm
  have hPne (n : ℕ) : Pn n =ᵐ[ν] (fun r => Pm r (V n r)) := by
    filter_upwards [hae n] with r hr
    change (∫ x, u n (pt r) x * ψ x ∂μ r) = _
    rw [hr]
    exact (hp r (V n r)).2.1.symm
  have hLne (n : ℕ) : Ln n =ᵐ[ν] (fun r => Sm r (F n r)) :=
    ae_of_all _ fun r => (hs r (F n r)).2.symm
  have hEne (n : ℕ) : En n =ᵐ[ν] (fun r => Qm r (V n r)) :=
    ae_of_all _ fun r => (hp r (V n r)).2.2.2.2.1.symm
  have hRne (n : ℕ) : Rn n =ᵐ[ν] (fun r => Rm r (V n r)) :=
    ae_of_all _ fun r => (hp r (V n r)).2.2.2.2.2.2.symm
  have hpw := weighted_limit_ae Pm hPc hBM hPb V Vlim hV Pn P hPne hPe
  have hlw := weighted_limit_ae Sm hSc hBL hSb F Flim hF Ln Load hLne hLe
  have hew := weighted_limit_ae Qm hQc hBM hQb V Vlim hV En Energy hEne hEe
  have hrw := weighted_limit_ae Rm hRc hBR hRb V Vlim hV Rn Curv hRne hCe
  have hpi : Integrable P ν := by simpa only [one_mul] using (hpw (fun _ => 1) continuousOn_const).1
  have hli : Integrable Load ν :=
    by simpa only [one_mul] using (hlw (fun _ => 1) continuousOn_const).1
  have hei : Integrable Energy ν :=
    by simpa only [one_mul] using (hew (fun _ => 1) continuousOn_const).1
  have hri : Integrable Curv ν :=
    by simpa only [one_mul] using (hrw (fun _ => 1) continuousOn_const).1
  have hslo (z : L) : Integrable (fun x => z x * ψ x)
      (riemannianVolumeMeasure I M (g lo)) ∧
      Sm lo z = ∫ x, z x * ψ x ∂riemannianVolumeMeasure I M (g lo) := by
    simpa only [μ,pt,projIcc_of_mem hlt.le (left_mem_Icc.mpr hlt.le)] using hs lo z
  have hinit : Tendsto (fun n => ∫ x, f n x * ψ x ∂riemannianVolumeMeasure I M (g lo))
      atTop (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) := by
    simpa only [(hslo _).2] using hf (Sm lo)
  refine ⟨?_,hpi,hli,hei,hri,?_,(hslo f₀).1,fun n => (hslo (f n)).1,hinit,?_⟩
  · intro r
    exact ⟨(hp r (Vlim r)).1,(hs r (Flim r)).1,(hp r (Vlim r)).2.2.1,
      (hp r (Vlim r)).2.2.2.2.2.1,
      ((hp r (Vlim r)).2.2.2.2.1).symm.trans (hp r (Vlim r)).2.2.2.1⟩
  · intro n
    exact ⟨by simpa only [one_mul] using (hpw (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hlw (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hew (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hrw (fun _ => 1) continuousOn_const).2.1 n⟩
  · intro η hη hηhi
    have hdc : ContinuousOn (deriv η) K := (hη.continuous_deriv le_rfl).continuousOn
    obtain ⟨hpd,hpnd,hpl⟩ := hpw (deriv η) hdc
    obtain ⟨hlη,hlnη,hll⟩ := hlw η hη.continuous.continuousOn
    obtain ⟨heη,henη,hel⟩ := hew η hη.continuous.continuousOn
    obtain ⟨hrη,hrnη,hrl⟩ := hrw η hη.continuous.continuousOn
    have hni (n : ℕ) := And.intro (hpnd n) (And.intro (hlnη n) (And.intro (henη n) (hrnη n)))
    have hsum := hpl.add ((hll.sub hel).sub hrl)
    have hboundary : Tendsto (fun n =>
        (∫ r, deriv η r * Pn n r ∂ν) +
        ((∫ r, η r * Ln n r ∂ν)-(∫ r, η r * En n r ∂ν)-(∫ r, η r * Rn n r ∂ν)))
        atTop (𝓝 (-η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) := by
      have heq (n : ℕ) :
          (∫ r, deriv η r * Pn n r ∂ν) +
          ((∫ r, η r * Ln n r ∂ν)-(∫ r, η r * En n r ∂ν)-(∫ r, η r * Rn n r ∂ν)) =
          -η lo * ∫ x, f n x * ψ x ∂riemannianVolumeMeasure I M (g lo) := by
        rw [← integral_four (hpnd n) (hlnη n) (henη n) (hrnη n)]
        simpa only [mul_sub] using (hw n ψ hψ hψc η hη hηhi).2
      simpa only [heq] using tendsto_const_nhds.mul hinit
    have hii : Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν := by
      simpa only [mul_sub] using integrable_four hpd hlη heη hrη
    have heq : (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) =
        -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo) := by
      simp only [mul_sub]
      exact (integral_four hpd hlη heη hrη).trans (tendsto_nhds_unique hsum hboundary)
    exact ⟨hpd,hlη,heη,hrη,hni,hpl,hll,hel,hrl,hii,heq⟩

private abbrev allLocalInitialBoundaryConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (f : ℕ → L) (f₀ : L),
      (∀ ℓ : L →L[ℝ] ℝ, Tendsto (fun n => ℓ (f n)) atTop (𝓝 (ℓ f₀))) →
      ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, ∀ b : L, Continuous (fun t => ⟪u n t, b⟫_ℝ)) →
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f n x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      ∀ R : ℝ, 0 ≤ R → (∀ n, ‖F n‖^2 + ‖V n‖^2 ≤ R^2) →
      ∃ (σ : ℕ → ℕ) (Flim : Lp L 2 ν) (Vlim : Lp X 2 ν),
        StrictMono σ ∧ ‖Flim‖ ≤ R ∧ ‖Vlim‖ ≤ R ∧
        (∀ ℓ : Lp L 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (F (σ n))) atTop (𝓝 (ℓ Flim))) ∧
        (∀ ℓ : Lp X 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (V (σ n))) atTop (𝓝 (ℓ Vlim))) ∧
        (∀ (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (_hρc : HasCompactSupport ρ),
          ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
          ∃ ha : ∀ x, |ρ x| ≤ A,
          ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x)) ≤ B,
          let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad
          let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp Lρ
          IsCompactOperator Kρ ∧
          let b := Kρ.compLp Vlim
          ‖b‖ ≤ ‖Kρ‖ * R ∧
          (∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
            (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x)) ∧
          (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0) ∧
          Tendsto (fun n => Kρ.compLp (V (σ n))) atTop (𝓝 b) ∧
          (let err := fun n r x => ρ x * u (σ n) (pt r) x - b r x
           let Err₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
           let Err := fun n r => ∫ x, (err n r x)^2 ∂μ r
           (∀ n,
             (∀ r : ℝ,
               MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
               Integrable (fun x => (err n r x)^2) μ₀ ∧
               Integrable (fun x => (err n r x)^2) (μ r) ∧
               0 ≤ Err₀ n r ∧ 0 ≤ Err n r) ∧
             Integrable (Err₀ n) ν ∧ Integrable (Err n) ν ∧
             ‖Kρ.compLp (V (σ n)) - b‖^2 = ∫ r, Err₀ n r ∂ν) ∧
           Tendsto (fun n => ∫ r, Err₀ n r ∂ν) atTop (𝓝 0) ∧
           Tendsto (fun n => ∫ r, Err n r ∂ν) atTop (𝓝 0)) ∧
          (∀ (ψ : M → ℝ) (_hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (_hψc : HasCompactSupport ψ),
            tsupport ψ ⊆ {x | ρ x = 1} →
              (∀ᵐ r ∂ν, Integrable (fun x => b r x * ψ x) (μ r) ∧
                (∫ x, b r x * ψ x ∂μ r) =
                  ∫ x, scalarH1ToL2 g₀ (Vlim r) x * ψ x ∂μ r))) ∧
        ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
          let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
          let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
          let w := fun r => scalarH1ToL2 g₀ (Vlim r)
          let P := fun r => ∫ x, w r x * ψ x ∂μ r
          let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
          let Energy := fun r => ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
            (gradFun (g (pt r)) ψ x) ∂μ r
          let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
          let Pn := fun n r => ∫ x, u (σ n) (pt r) x * ψ x ∂μ r
          let Ln := fun n r => ∫ x, F (σ n) r x * ψ x ∂μ r
          let En := fun n r => e (pt r) (V (σ n) r) bψ
          let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V (σ n) r) x * ψ x ∂μ r
          (∀ r : ℝ,
            Integrable (fun x => w r x * ψ x) (μ r) ∧
            Integrable (fun x => Flim r x * ψ x) (μ r) ∧
            Integrable (fun x => (g (pt r)).inner x
              (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
              (gradFun (g (pt r)) ψ x)) (μ r) ∧
            Integrable (fun x => metricScalarAt (g (pt r)) x * w r x * ψ x) (μ r) ∧
            e (pt r) (Vlim r) bψ = Energy r) ∧
          Integrable P ν ∧ Integrable Load ν ∧ Integrable Energy ν ∧ Integrable Curv ν ∧
          (∀ n, Integrable (Pn n) ν ∧ Integrable (Ln n) ν ∧
            Integrable (En n) ν ∧ Integrable (Rn n) ν) ∧
          Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
          (∀ n, Integrable (fun x => f (σ n) x * ψ x)
            (riemannianVolumeMeasure I M (g lo))) ∧
          Tendsto (fun n => ∫ x, f (σ n) x * ψ x ∂riemannianVolumeMeasure I M (g lo))
            atTop (𝓝 (∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo))) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
            Integrable (fun r => deriv η r * P r) ν ∧
            Integrable (fun r => η r * Load r) ν ∧
            Integrable (fun r => η r * Energy r) ν ∧
            Integrable (fun r => η r * Curv r) ν ∧
            (∀ n, Integrable (fun r => deriv η r * Pn n r) ν ∧
              Integrable (fun r => η r * Ln n r) ν ∧
              Integrable (fun r => η r * En n r) ν ∧
              Integrable (fun r => η r * Rn n r) ν) ∧
            Tendsto (fun n => ∫ r, deriv η r * Pn n r ∂ν) atTop
              (𝓝 (∫ r, deriv η r * P r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Ln n r ∂ν) atTop
              (𝓝 (∫ r, η r * Load r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * En n r ∂ν) atTop
              (𝓝 (∫ r, η r * Energy r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Rn n r ∂ν) atTop
              (𝓝 (∫ r, η r * Curv r ∂ν)) ∧
            Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν ∧
            (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) =
              -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)

/-- An arbitrary bounded family retains its original weakly convergent initial data in
the same all-local scalar limit's physical boundary law, without asserting a time-point trace. -/
theorem scalarWeakEvolutionAllLocalInitialBoundary
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    : allLocalInitialBoundaryConclusion g₀ hg hlt hKD hb hpde := by
  unfold allLocalInitialBoundaryConclusion
  dsimp only
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  intro f f₀ hf F V u huc hae hw R hR hbound
  have hwi (n : ℕ) :
      ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0 := by
    intro ψ hψ hψc b P Q η hη _hηc hηs
    have h0 : η lo = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).1.false)
    have h1 : η hi = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hηs h).2.false)
    simpa only [h0,neg_zero,zero_mul] using
      hw n ψ hψ hψc η (hη.of_le (by norm_num)) h1
  obtain ⟨σ,Flim,Vlim,hσ,hFn,hVn,hFw,hVw,hcut,_⟩ :=
    scalarWeakEvolutionAllLocalCompactness g₀ hg hlt hKD hb hpde F V u huc hae hwi R hR hbound
  refine ⟨σ,Flim,Vlim,hσ,hFn,hVn,hFw,hVw,hcut,?_⟩
  exact initial_test_closure g₀ hg hlt hKD hb hpde
    (fun n => f (σ n)) f₀ (fun ℓ => (hf ℓ).comp hσ.tendsto_atTop)
    (fun n => F (σ n)) (fun n => V (σ n)) (fun n => u (σ n))
    (fun n => hae (σ n)) (fun n => hw (σ n)) Flim Vlim hFw hVw

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
