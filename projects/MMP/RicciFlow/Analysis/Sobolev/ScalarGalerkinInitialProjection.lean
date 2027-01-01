/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinTrials
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source

/-!
# Uniform convergence of the actual finite scalar initial projections

The literal moving-mass coefficient is best among the native prefix trials.
A single dense generator controls the errors for the entire comparable slab.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The native scalar measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩


private lemma lp_sub_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f h : Lp ℝ 2 μ) : (∫ x, (f x - h x)^2 ∂μ) = ‖f-h‖^2 := by
  have hn : (∫ x, ((f-h) x)^2 ∂μ) = ‖f-h‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  rw [← hn]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f h] with x hx
  rw [hx]
  rfl

omit [I.Boundaryless] in
private lemma volume_bound (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    riemannianVolumeMeasure I M r ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
      riemannianVolumeMeasure I M q :=
  volumeMeasure_le q r (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)

omit [I.Boundaryless] in
private lemma moving_memLp (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) {f : M → ℝ}
    (hf : MemLp f 2 (riemannianVolumeMeasure I M q)) :
    MemLp f 2 (riemannianVolumeMeasure I M r) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (volume_bound q r hb)

omit [I.Boundaryless] in
private lemma square_compare (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) {f : M → ℝ}
    (hf : MemLp f 2 (riemannianVolumeMeasure I M q)) :
    (∫ x, (f x)^2 ∂riemannianVolumeMeasure I M r) ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * ∫ x, (f x)^2 ∂riemannianVolumeMeasure I M q := by
  have hh := integral_mono_measure (volume_bound q r hb)
    (ae_of_all _ (fun x => sq_nonneg (f x)))
    (hf.integrable_sq.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    smul_eq_mul] using hh

omit [I.Boundaryless] in
private lemma moving_pair_bound (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    Integrable (fun x => f x * h x) (riemannianVolumeMeasure I M r) ∧
    |∫ x, f x * h x ∂riemannianVolumeMeasure I M r| ≤
      ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2 * ‖f‖ * ‖h‖ := by
  let L : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M r) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb)
  have he : (∫ x, f x * h x ∂riemannianVolumeMeasure I M r) = ⟪L f,L h⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb) f,
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb) h] with x hf hh
    simp only [Real.inner_apply, L, hf, hh]
  have hN (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      ‖L u‖ ≤ (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖u‖ := by
    apply (L.le_opNorm u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    simpa [L] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
      ENNReal.ofReal_ne_top (volume_bound q r hb)
  refine ⟨(moving_memLp q r hb (Lp.memLp f)).integrable_mul
    (moving_memLp q r hb (Lp.memLp h)), ?_⟩
  rw [he]
  calc
    _ ≤ ‖L f‖ * ‖L h‖ := abs_real_inner_le_norm _ _
    _ ≤ ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖f‖) *
        ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖h‖) := by gcongr; exacts [hN f,hN h]
    _ = _ := by ring

section Raw
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
omit [I.Boundaryless] in
private lemma raw_memLp (q : SmoothRiemannianMetric I M)
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    MemLp (scalarCompactTrialFunction φ w) 2 (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hc : Continuous (scalarCompactTrialFunction φ w) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hφ i).continuous
  obtain ⟨S, hS, hsub⟩ := scalarCompactTrialFunction_support φ hφc
  exact hc.memLp_of_hasCompactSupport (hS.of_isClosed_subset isClosed_closure (hsub w))


end Raw

private abbrev initialProjectionConclusion
    (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
    (_hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i))
    (_hd : DenseRange (fun i => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0))))
    (φ : ∀ n, Fin (Module.finrank ℝ (scalarH1CountableSpan g₀ v hv hc n)) → M → ℝ)
    (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
    (hφc : ∀ n i, HasCompactSupport (φ n i))
    (hJ : ∀ n, scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n) =
      (scalarH1CountableSpan g₀ v hv hc n).subtypeL) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let μ := fun t : Icc lo hi => riemannianVolumeMeasure I M (g t)
  let W := fun n => scalarH1CountableSpan g₀ v hv hc n
  let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
  let hJi : ∀ n, Injective (J n) := fun n => by
    rw [show J n = (W n).subtypeL from hJ n]
    exact Subtype.val_injective
  ∀ f : Lp ℝ 2 μ₀,
    let b := fun n t => scalarFiniteL2SourceCoefficient g₀ g hb
      (φ n) (hφ n) (hφc n) (hJi n) t f
    let p := fun n t => scalarCompactTrialFunction (φ n) (b n t)
    let P := fun n t => scalarH1ToL2 g₀ (J n (b n t))
    (∀ n (t : Icc lo hi),
      MemLp (p n t) 2 μ₀ ∧ MemLp (p n t) 2 (μ t) ∧
      ((P n t : M → ℝ) =ᵐ[μ₀] p n t) ∧
      Integrable (fun x => (f x - p n t x)^2) (μ t) ∧
      (∫ x, (f x)^2 ∂μ t) =
        (∫ x, (f x - p n t x)^2 ∂μ t) + ∫ x, (p n t x)^2 ∂μ t ∧
      (∫ x, (p n t x)^2 ∂μ t) ≤ ∫ x, (f x)^2 ∂μ t ∧
      (∀ w : W n,
        Integrable (fun x => (f x - p n t x) * scalarCompactTrialFunction (φ n) w x) (μ t) ∧
        (∫ x, (f x - p n t x) * scalarCompactTrialFunction (φ n) w x ∂μ t) = 0 ∧
        Integrable (fun x => (f x - scalarCompactTrialFunction (φ n) w x)^2) (μ t) ∧
        (∫ x, (f x - p n t x)^2 ∂μ t) ≤
          ∫ x, (f x - scalarCompactTrialFunction (φ n) w x)^2 ∂μ t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc lo hi,
      ‖P n t - f‖ < ε ∧ (∫ x, (f x - p n t x)^2 ∂μ t) < ε) ∧
    (∀ t : Icc lo hi, Tendsto (fun n => P n t) atTop (𝓝 f)) ∧
    (∀ ψ : Lp ℝ 2 μ₀,
      (∀ n (t : Icc lo hi), Integrable (fun x => (p n t x - f x) * ψ x) (μ t)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc lo hi,
        |∫ x, (p n t x - f x) * ψ x ∂μ t| < ε)

/-- Actual finite moving-mass prefix projections converge uniformly in the slab metrics. -/
theorem scalarGalerkinInitialProjection
    (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C : ℝ}
    (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i))
    (hd : DenseRange (fun i => scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0))))
    (φ : ∀ n, Fin (Module.finrank ℝ (scalarH1CountableSpan g₀ v hv hc n)) → M → ℝ)
    (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
    (hφc : ∀ n i, HasCompactSupport (φ n i))
    (hJ : ∀ n, scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n) =
      (scalarH1CountableSpan g₀ v hv hc n).subtypeL) :
    initialProjectionConclusion g₀ g hlt hb v hv hc hd φ hφ hφc hJ := by
  classical
  unfold initialProjectionConclusion
  intro μ₀ μ W J hJi f b p P
  let B := Real.sqrt (C ^ Module.finrank ℝ E)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hPae (n) (t : Icc lo hi) : (P n t : M → ℝ) =ᵐ[μ₀] p n t :=
    scalarCompactTrialMap_scalar g₀ (φ n) (hφ n) (hφc n) (b n t)
  have hp0 (n) (t : Icc lo hi) : MemLp (p n t) 2 μ₀ :=
    raw_memLp g₀ (φ n) (hφ n) (hφc n) (b n t)
  have hpt (n) (t : Icc lo hi) : MemLp (p n t) 2 (μ t) :=
    raw_memLp (g t) (φ n) (hφ n) (hφc n) (b n t)
  have hft (t : Icc lo hi) : MemLp (f : M → ℝ) 2 (μ t) :=
    moving_memLp g₀ (g t) (hb t t.property) (Lp.memLp f)
  have hproj (n) (t : Icc lo hi) :=
    scalarFiniteL2SourceProjection g₀ g hb (φ n) (hφ n) (hφc n) (hJi n) t f
  let err := fun n t => ∫ x, (f x - p n t x)^2 ∂μ t
  have href (n) (t : Icc lo hi) : (∫ x, (f x - p n t x)^2 ∂μ₀) = ‖P n t-f‖^2 := by
    calc
      _ = ∫ x, (f x - P n t x)^2 ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [hPae n t] with x hx
        rw [hx]
      _ = ‖f-P n t‖^2 := lp_sub_square f (P n t)
      _ = _ := by rw [norm_sub_rev]
  have hbase (n) (t : Icc lo hi) : ‖P n t-f‖^2 ≤ B * err n t := by
    have hh := square_compare (g t) g₀ (metricUniformEquivalentOn_symm (hb t t.property))
      ((hft t).sub (hpt n t))
    change (∫ x, (f x - p n t x)^2 ∂μ₀) ≤ B * err n t at hh
    rw [href] at hh
    exact hh
  have hupper (i n : ℕ) (hin : i < n) (t : Icc lo hi) :
      err n t ≤ B * ‖f - scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
        ⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩)‖^2 := by
    let ai := smoothToTensorH1Compl g₀ 0 0
      (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0)
    have hai : ai ∈ W n := Submodule.subset_span ⟨⟨i,hin⟩,rfl⟩
    let w : W n := ⟨ai,hai⟩
    have hw : J n w = ai := by rw [show J n = (W n).subtypeL from hJ n]; rfl
    have ha := scalarCompactTrialMap_scalar g₀ (φ n) (hφ n) (hφc n) w
    change (fun x => scalarH1ToL2 g₀ (J n w) x) =ᵐ[μ₀] _ at ha
    rw [hw] at ha
    have hsq : (∫ x, (f x - scalarCompactTrialFunction (φ n) w x)^2 ∂μ₀) =
        ‖f-scalarH1ToL2 g₀ ai‖^2 := by
      rw [← lp_sub_square]
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx]
    have hu := square_compare g₀ (g t) (hb t t.property)
      ((Lp.memLp f).sub (raw_memLp g₀ (φ n) (hφ n) (hφc n) w))
    change (∫ x, (f x - scalarCompactTrialFunction (φ n) w x)^2 ∂μ t) ≤
      B * (∫ x, (f x - scalarCompactTrialFunction (φ n) w x)^2 ∂μ₀) at hu
    rw [hsq] at hu
    exact ((hproj n t).2.2.2.2 w).2.trans hu
  have huniform (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ t : Icc lo hi,
      ‖P n t-f‖ < ε ∧ err n t < ε := by
    have hB1 : 0 < B+1 := by positivity
    have hδ : 0 < min ε 1 / (B+1) := div_pos (lt_min hε zero_lt_one) hB1
    obtain ⟨i,hi⟩ := hd.exists_dist_lt f hδ
    rw [dist_eq_norm] at hi
    let r := ‖f-scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩)‖
    have hr : 0 ≤ r := norm_nonneg _
    have hsmall : r*(B+1) < min ε 1 := (lt_div_iff₀ hB1).mp hi
    have hrε : r < ε := by nlinarith [min_le_left ε 1, mul_nonneg hB hr]
    have hBrε : B*r < ε := by nlinarith [min_le_left ε 1]
    have hBr1 : B*r ≤ 1 := by nlinarith [min_le_right ε 1]
    refine ⟨i+1,fun n hn t => ?_⟩
    have hu : err n t ≤ B*r^2 := hupper i n (Nat.lt_of_succ_le hn) t
    have hn2 : ‖P n t-f‖^2 ≤ (B*r)^2 := by
      calc
        _ ≤ B*err n t := hbase n t
        _ ≤ B*(B*r^2) := mul_le_mul_of_nonneg_left hu hB
        _ = _ := by ring
    have hn1 : ‖P n t-f‖ ≤ B*r := by
      nlinarith [norm_nonneg (P n t-f),mul_nonneg hB hr]
    refine ⟨hn1.trans_lt hBrε,?_⟩
    have hh := mul_le_mul_of_nonneg_right hBr1 hr
    have her : err n t ≤ r := by nlinarith
    exact her.trans_lt hrε
  refine ⟨?_,huniform,?_,?_⟩
  · intro n t
    exact ⟨hp0 n t,hpt n t,hPae n t,(hproj n t).2.1,(hproj n t).2.2.1,
      (hproj n t).2.2.2.1,fun w => ⟨((hproj n t).1 w).1,((hproj n t).1 w).2,
        ((hproj n t).2.2.2.2 w).1,((hproj n t).2.2.2.2 w).2⟩⟩
  · intro t
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := huniform ε hε
    exact ⟨N,fun n hn => by simpa only [dist_eq_norm] using (hN n hn t).1⟩
  · intro ψ
    let Q := ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2 * ‖ψ‖
    have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hint (n) (t : Icc lo hi) :
        Integrable (fun x => (p n t x-f x)*ψ x) (μ t) :=
      ((hpt n t).sub (hft t)).integrable_mul
        (moving_memLp g₀ (g t) (hb t t.property) (Lp.memLp ψ))
    have hbound (n) (t : Icc lo hi) : |∫ x, (p n t x-f x)*ψ x ∂μ t| ≤ Q*‖P n t-f‖ := by
      have he : (fun x => (P n t-f) x * ψ x) =ᵐ[μ t]
          (fun x => (p n t x-f x)*ψ x) := by
        have ha : (fun x => (P n t-f) x) =ᵐ[μ₀] (fun x => p n t x-f x) := by
          filter_upwards [Lp.coeFn_sub (P n t) f,hPae n t] with x hx hp
          rw [hx,Pi.sub_apply,hp]
        filter_upwards [(Measure.absolutelyContinuous_of_le_smul
          (volume_bound g₀ (g t) (hb t t.property))).ae_eq ha] with x hx
        rw [hx]
      have hh := (moving_pair_bound g₀ (g t) (hb t t.property) (P n t-f) ψ).2
      rw [integral_congr_ae he] at hh
      calc
        _ ≤ ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2 * ‖P n t-f‖ * ‖ψ‖ := hh
        _ = _ := by dsimp only [Q]; ring
    refine ⟨hint,?_⟩
    intro ε hε
    have hQ1 : 0 < Q+1 := by positivity
    obtain ⟨N,hN⟩ := huniform (ε/(Q+1)) (div_pos hε hQ1)
    refine ⟨N,fun n hn t => ?_⟩
    have hh := (lt_div_iff₀ hQ1).mp (hN n hn t).1
    have hb := hbound n t
    nlinarith [norm_nonneg (P n t-f)]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
