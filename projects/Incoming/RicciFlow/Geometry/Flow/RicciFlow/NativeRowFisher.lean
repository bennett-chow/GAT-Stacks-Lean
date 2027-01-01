/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.RowAdjointDivergence
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Entropy and Fisher energy of a conjugate row on a proper slab -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

/-- Proper-slab geometric bounds in reverse time. The cutoff energy is unweighted. -/
def rowSlabBounds {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T K B : ℝ) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let μ := fun r => riemannianVolumeMeasure I M (g r)
  0 ≤ K ∧ 0 ≤ B ∧
  (∀ r ∈ Icc 0 T, IsFiniteMeasure (μ r) ∧ (∫ x, k (c - r) x ∂μ r) = 1 ∧
    ∀ x, k (c - r) x ≤ K ∧ -B ≤ metricScalarAt (g r) x) ∧
  ∃ χ : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (χ j)) ∧
    (∀ j x, χ j x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ j r, r ∈ Icc 0 T →
      (∫ x, (g r).inner x (gradFun (g r) (χ j) x) (gradFun (g r) (χ j) x) ∂μ r) ≤ a j

/-- Spatial Fisher density for the actual Riemannian volume. -/
def rowFisherDensity (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  (ρ x)⁻¹ * g.inner x (gradFun g ρ x) (gradFun g ρ x)

/-- Integrability at almost every clock, time integral estimate and weighted cutoffs. -/
def rowFisherEstimate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (c T B : ℝ) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let μ := fun r => riemannianVolumeMeasure I M (g r)
  let ρ := fun r => k (c - r)
  let F := fun r => rowFisherDensity (g r) (ρ r)
  let A := fun r => ∫ x, F r x ∂μ r
  let H := fun r => ∫ x, ρ r x * Real.log (ρ r x) ∂μ r
  (∀ r ∈ Icc 0 T, Integrable (ρ r) (μ r) ∧
    Integrable (fun x => ρ r x * Real.log (ρ r x)) (μ r) ∧ hasRowCutoffs (g r) (ρ r)) ∧
  (∀ᵐ r ∂timeMeasure T, Integrable (F r) (μ r)) ∧
  Integrable A (timeMeasure T) ∧
  (∫ r, A r ∂timeMeasure T) ≤ 2 * (H 0 - H T + B * T)

/-- The only dynamical inputs are the Ricci solution and its positive conjugate row. -/
def nativeRowFisherContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  IsSolutionOn S →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
  (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
  (∀ t ∈ D.regular, ∀ x,
    HasDerivAt (fun s => k s x)
      (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
  ∀ c T K B : ℝ, 0 < T → (∀ r ∈ Icc 0 T, c - r ∈ D.regular) →
    rowSlabBounds S k c T K B → rowFisherEstimate S k c T B

open DifferentialGeometry.Analysis

open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

private lemma log_bound (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioc 0 K, y * Real.log y ^ 2 ≤ C := by
  have hc : Continuous (fun y : ℝ => (2 * (Real.sqrt y * Real.log (Real.sqrt y))) ^ 2) :=
    (continuous_const.mul (Real.continuous_mul_log.comp Real.continuous_sqrt)).pow 2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := K)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hC y ⟨hy.1.le, hy.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.log_sqrt hy.1.le] at h
  apply le_trans _ (le_max_left C 0)
  convert h using 1
  linear_combination -(Real.log y ^ 2) * Real.sq_sqrt hy.1.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma entropy_integrable {μ : Measure M} [IsFiniteMeasure μ]
    (ρ : C^∞⟮I, M; ℝ⟯) {K : ℝ} (hr : ∀ x, 0 < ρ x) (hb : ∀ x, ρ x ≤ K) :
    Integrable (fun x => ρ x * Real.log (ρ x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := K)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  exact (integrable_const C).mono'
    (Real.continuous_mul_log.comp ρ.contMDiff.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => hC (ρ x) ⟨(hr x).le, hb x⟩)

private lemma cutoff_integrable (g : SmoothRiemannianMetric I M)
    (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) :
    Integrable (fun x => g.inner x (gradFun g h x) (gradFun g h x))
      (riemannianVolumeMeasure I M g) := by
  have he := compact_scalar_green g (gradG g h) h hh
  exact he.1

private lemma weighted_cutoffs (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    {K : ℝ} (hr : ∀ x, 0 < ρ x) (hb : ∀ x, ρ x ≤ K)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯) (hs : ∀ j, HasCompactSupport (χ j))
    (hu : ∀ j x, χ j x ∈ Icc 0 1) (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (hK : 0 ≤ K)
    (he : ∀ j, (∫ x, g.inner x (gradFun g (χ j) x) (gradFun g (χ j) x)
      ∂riemannianVolumeMeasure I M g) ≤ a j) : hasRowCutoffs g ρ := by
  unfold hasRowCutoffs
  intro μ
  refine ⟨χ, hs, hu, ht, ?_⟩
  have hz : Tendsto (fun j => K * a j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul K
  refine squeeze_zero (fun j => integral_nonneg fun x =>
    mul_nonneg (hr x).le (metric_inner_self_nonneg g x _)) (fun j => ?_) hz
  let w := fun x => g.inner x (gradFun g (χ j) x) (gradFun g (χ j) x)
  have hi : Integrable w μ := cutoff_integrable g _ (hs j)
  have hle (x : M) : ρ x * w x ≤ K * w x :=
    mul_le_mul_of_nonneg_right (hb x) (metric_inner_self_nonneg g x _)
  have hp : Integrable (fun x => ρ x * w x) μ := by
    refine (hi.const_mul K).mono' (ρ.contMDiff.continuous.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
    filter_upwards [] with x
    change ‖ρ x * w x‖ ≤ K * w x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr x).le (metric_inner_self_nonneg g x _))]
    exact hle x
  have h := integral_mono hp (hi.const_mul K) hle
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (he j) hK)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma cutoff_point (g : SmoothRiemannianMetric I M)
    (ρ χ : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < ρ x)
    (hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)))
    (x : M) (C : ℝ) (hC : ρ x * Real.log (ρ x) ^ 2 ≤ C) :
    χ x ^ 2 * rowFisherDensity g ρ x ≤
      2 * g.inner x (gradFun g ρ x)
        (gradFun g (fun y => χ y * χ y * Real.log (ρ y)) x) +
      4 * C * g.inner x (gradFun g χ x) (gradFun g χ x) := by
  have hχ := χ.contMDiff.mdifferentiable (by simp) x
  have hχ2 : MDifferentiableAt I 𝓘(ℝ) (fun y => χ y * χ y) x := hχ.mul hχ
  have hlog := Real.hasDerivAt_log (hr x).ne'
  have he : gradFun g (fun y => Real.log (ρ y)) x = (ρ x)⁻¹ • gradFun g ρ x := by
    rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
      hlog.deriv]
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ2
    (hl.mdifferentiable (by simp) x), he,
    Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ hχ]
  let u := gradFun g ρ x
  let v := gradFun g χ x
  have hq := pointwise_quadratic g x u ((2 * ρ x * Real.log (ρ x)) • v) (ρ x)⁻¹
    (χ x) (inv_pos.mpr (hr x))
  have hm := mul_le_mul_of_nonneg_right hC (metric_inner_self_nonneg g x v)
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, rowFisherDensity, u, v] at hq hm ⊢
  have hrx := hr x
  field_simp at hq ⊢
  linarith only [hq, mul_le_mul_of_nonneg_left hm (hr x).le]

private lemma scalar_error {R B v y : ℝ} (hb : 0 ≤ B) (hR : -B ≤ R)
    (hv : v ∈ Icc (0 : ℝ) 1) (hy : 0 < y) : -(v ^ 2 * (R * y)) ≤ B * y := by
  have h : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hh := mul_le_mul_of_nonneg_left hR (sq_nonneg v)
  have he : -(v ^ 2 * R) ≤ B := by linarith only [hh, mul_le_of_le_one_right hb h]
  simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonneg_right he hy.le

private lemma spatial_rate (g : SmoothRiemannianMetric I M) (ρ χ : C^∞⟮I, M; ℝ⟯)
    (hr : ∀ x, 0 < ρ x) (hs : HasCompactSupport χ) (hu : ∀ x, χ x ∈ Icc 0 1)
    (hm : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    {C B a : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hlb : ∀ x, ρ x * Real.log (ρ x) ^ 2 ≤ C)
    (hR : ∀ x, -B ≤ metricScalarAt g x)
    (ha : (∫ x, g.inner x (gradFun g χ x) (gradFun g χ x)
      ∂riemannianVolumeMeasure I M g) ≤ a)
    (hd : Integrable (fun x => χ x ^ 2 * (Real.log (ρ x) * ΔG g ρ x - metricScalarAt g x * ρ x))
      (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    let D := fun x => χ x ^ 2 * (Real.log (ρ x) * ΔG g ρ x - metricScalarAt g x * ρ x)
    (∫ x, χ x ^ 2 * rowFisherDensity g ρ x ∂μ) ≤
      2 * (B - ∫ x, D x ∂μ) + 4 * C * a := by
  intro μ D
  have hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)) :=
    fun y => (Real.contDiffAt_log.mpr (hr y).ne').contMDiffAt.comp y (ρ.contMDiff y)
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x * χ x * Real.log (ρ x),
    (χ.contMDiff.mul χ.contMDiff).mul hl⟩
  have hh : HasCompactSupport h := (hs.mul_right (f' := (χ : M → ℝ))).mul_right
  let p := fun x => g.inner x (gradFun g ρ x) (gradFun g h x)
  let b := fun x => h x * ΔG g ρ x
  let e := fun x => g.inner x (gradFun g χ x) (gradFun g χ x)
  obtain ⟨hp, hb, hg⟩ : Integrable p μ ∧ Integrable b μ ∧
      (∫ x, p x ∂μ) = -(∫ x, b x ∂μ) := compact_scalar_green g (gradG g ρ) h hh
  have he : Integrable e μ := cutoff_integrable g χ hs
  have hi : Integrable ρ μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hm)
  have hiD : Integrable D μ := hd
  have hF : Integrable (fun x => χ x ^ 2 * rowFisherDensity g ρ x) μ := by
    have hf : Continuous (rowFisherDensity g ρ) :=
      (ρ.contMDiff.continuous.inv₀ (fun x => (hr x).ne')).mul
        (contMDiff_g_inner_of_smooth_sections g (gradG g ρ) (gradG g ρ)).continuous
    have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
      simp only [sq]
      exact hs.mul_right
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ.contMDiff.continuous.pow 2).mul hf) hsq.mul_right
  have h1 := integral_mono hF ((hp.const_mul 2).add (he.const_mul (4 * C)))
    (fun x => cutoff_point g ρ χ hr hl x C (hlb x))
  have h2 := integral_mono (hiD.sub hb) (hi.const_mul B) (fun x => by
    change D x - b x ≤ B * ρ x
    change χ x ^ 2 * (Real.log (ρ x) * ΔG g ρ x - metricScalarAt g x * ρ x) -
      χ x * χ x * Real.log (ρ x) * ΔG g ρ x ≤ B * ρ x
    linarith only [scalar_error hB (hR x) (hu x) (hr x)])
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [integral_add (hp.const_mul 2) (he.const_mul (4 * C)), integral_const_mul,
    integral_const_mul, hg] at h1
  rw [integral_sub hiD hb, integral_const_mul, hm] at h2
  have h3 : (∫ x, e x ∂μ) ≤ a := ha
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hC]

private def cutH (ρ χ : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  χ x ^ 2 * (ρ x * Real.log (ρ x) - ρ x)

private def cutD (g : SmoothRiemannianMetric I M) (ρ χ : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  χ x ^ 2 * (Real.log (ρ x) * ΔG g ρ x - metricScalarAt g x * ρ x)

private lemma moving_entropy_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) (χ : C^∞⟮I, M; ℝ⟯) (c r : ℝ) (ht : c - r ∈ D.regular)
    (x : M) (hp : 0 < k (c - r) x)
    (hk : HasDerivAt (fun t => k t x)
      (-ΔG (S.family.metric (c - r)) (k (c - r)) x +
        metricScalarAt (S.family.metric (c - r)) x * k (c - r) x) (c - r)) :
    let g := fun s => S.family.metric (c - s)
    HasDerivAt (fun s => riemannianVolumeDensity q (g s) x * cutH (k (c - s)) χ x)
      (riemannianVolumeDensity q (g r) x * cutD (g r) (k (c - r)) χ x) r := by
  intro g
  have hv := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q ht x
  have h := (hv.mul (((hk.mul (hk.log hp.ne')).sub hk).const_mul (χ x ^ 2))).scomp r
    ((hasDerivAt_const r c).sub (hasDerivAt_id r))
  convert h using 1
  · rfl
  dsimp only [cutD, g, SolutionOn.scalar, SolutionFamily.scalar]
  simp only [SolutionOn.family_metric, zero_sub, neg_smul, one_smul, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma compact_ftc {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {J : Set ℝ}
    (hJ : IsOpen J) (F Q : ℝ → M → ℝ) {K : Set M} (hK : IsCompact K)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)))
    (hs : ∀ r x, r ∈ J → x ∉ K → F r x = 0)
    (hz : ∀ r x, r ∈ J → x ∉ K → Q r x = 0)
    (hd : ∀ r ∈ J, ∀ x, HasDerivAt (fun t => F t x) (Q r x) r)
    {T : ℝ} (hT : 0 < T) (hreg : Icc 0 T ⊆ J) :
    Integrable (fun t => ∫ x, Q t x ∂μ) (timeMeasure T) ∧
    (∫ t, ∫ x, Q t x ∂μ ∂timeMeasure T) = (∫ x, F T x ∂μ) - ∫ x, F 0 x ∂μ := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hq : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ (univ : Set M)) := by
    have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => deriv (fun s => F s p.2) p.1) (J ×ˢ (univ : Set M)) := by
      intro p hp
      exact (timeDeriv_smoothAt
        ((hf p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
        (by simp)).contMDiffWithinAt
    exact hθ.continuousOn.congr fun p hp => (hd p.1 hp.1 p.2).deriv.symm
  have hQ := (continuousOn_integral_of_compact_support (μ := μ) (f := Q) hK hq hz).mono hreg
  refine ⟨hQ.integrableOn_Icc, ?_⟩
  change (∫ t in Icc (0 : ℝ) T, ∫ x, Q t x ∂μ) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hT.le]
    exact fun t ht => hasDerivAt_integral_of_compact_support
      (μ := μ) (f := F) (f' := Q) hJ hK hs hf.continuousOn hq hd (hreg ht)
  · exact hQ.intervalIntegrable_of_Icc hT.le

private lemma compact_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hh : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let A := fun r => ∫ x, cutD (g r) (k (c - r)) χ x ∂μ r
    Integrable A (timeMeasure T) ∧
      (∫ r, A r ∂timeMeasure T) = (∫ x, cutH (k (c - T)) χ x ∂μ T) -
        ∫ x, cutH (k (c - 0)) χ x ∂μ 0 := by
  intro g μ A
  let q := S.family.metric c
  let ν := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let J := {r | c - r ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hm : Set.MapsTo (fun p : ℝ × M => (c - p.1, p.2)) (J ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p ht => ⟨ht.1, mem_univ _⟩
  let F := fun r x => riemannianVolumeDensity q (g r) x * cutH (k (c - r)) χ x
  let Q := fun r x => riemannianVolumeDensity q (g r) x * cutD (g r) (k (c - r)) χ x
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
    have hv := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).comp hrev.contMDiffOn hm
    have hκ := hk.comp hrev.contMDiffOn hm
    have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => χ p.2) (J ×ˢ (univ : Set M)) :=
      (χ.contMDiff.comp contMDiff_snd).contMDiffOn
    have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Real.log (k (c - p.1) p.2)) (J ×ˢ (univ : Set M)) := by
      intro p ht
      exact (Real.contDiffAt_log.mpr (hp _ ht.1 p.2).ne').contMDiffAt.comp_contMDiffWithinAt
        p (hκ p ht)
    simp only [F, cutH, sq]
    exact hv.mul ((hχ.mul hχ).mul ((hκ.mul hl).sub hκ))
  have ht := compact_ftc (μ := ν) hJ F Q (K := tsupport χ) hs hf
    (fun r x _ hx => by simp [F, cutH, image_eq_zero_of_notMem_tsupport hx])
    (fun r x _ hx => by simp [Q, cutD, image_eq_zero_of_notMem_tsupport hx])
    (fun r hr x => moving_entropy_rate S hS q k χ c r hr x (hp _ hr x) (hh _ hr x))
    hT (fun r hr => hreg r hr)
  have he (r : ℝ) : A r = ∫ x, Q r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  have he' (r : ℝ) : (∫ x, cutH (k (c - r)) χ x ∂μ r) = ∫ x, F r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  rw [funext he, he', he']
  exact ht

omit [I.Boundaryless] in
private lemma cut_F_time {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {c T : ℝ} (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    Integrable (fun r => ∫ x, χ x ^ 2 * rowFisherDensity (g r) (k (c - r)) x ∂μ r)
      (timeMeasure T) := by
  intro g μ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsq := gradSq_joint S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j) (fun s x => k s x) hk
  let f := fun s x => χ x ^ 2 * rowFisherDensity (S.family.metric s) (k s) x
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hχ : Continuous (fun p : ℝ × M => χ p.2) := χ.contMDiff.continuous.comp continuous_snd
    exact (hχ.pow 2).continuousOn.mul
      ((hk.continuousOn.inv₀ (fun p h => (hp _ h.1 _).ne')).mul hsq.continuousOn)
  have he := continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j).continuousOn) f hf (K := tsupport χ) hs
    (fun t _ x hx => by simp [f, image_eq_zero_of_notMem_tsupport hx])
  exact (he.comp (continuous_const.sub continuous_id).continuousOn hreg).integrableOn_Icc

private lemma cutD_integrable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular)
    (ρ χ : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < ρ x) (hs : HasCompactSupport χ) :
    Integrable (cutD (S.family.metric t) ρ χ)
      (riemannianVolumeMeasure I M (S.family.metric t)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have slice (f : ℝ × M → ℝ) (hf : ContinuousOn f (D.regular ×ˢ (univ : Set M))) :
      Continuous (fun x => f (t, x)) := by
    exact continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hsc : Continuous (metricScalarAt (S.family.metric t)) :=
    slice _ hS.smoothMetric.metricScalar_continuousOn
  have hc := ρ.contMDiff.continuous
  have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [sq]
    exact hs.mul_right
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (S.family.metric t)
    ((χ.contMDiff.continuous.pow 2).mul (((hc.log (fun x => (hr x).ne')).mul
      (Δ_g_contMDiff (S.family.metric t) ρ).continuous).sub (hsc.mul hc))) hsq.mul_right

private lemma slab_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hh : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hu : ∀ x, χ x ∈ Icc 0 1)
    {C B a : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Icc 0 T,
      let g := S.family.metric (c - r)
      let μ := riemannianVolumeMeasure I M g
      let ρ := k (c - r)
      (∫ x, ρ x ∂μ) = 1 ∧ (∀ x, ρ x * Real.log (ρ x) ^ 2 ≤ C) ∧
      (∀ x, -B ≤ metricScalarAt g x) ∧
      (∫ x, g.inner x (gradFun g χ x) (gradFun g χ x) ∂μ) ≤ a) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let H := fun r => ∫ x, cutH (k (c - r)) χ x ∂μ r
    let A := fun r => ∫ x, χ x ^ 2 * rowFisherDensity (g r) (k (c - r)) x ∂μ r
    Integrable A (timeMeasure T) ∧
      (∫ r, A r ∂timeMeasure T) ≤ 2 * (H 0 - H T + B * T) + 4 * C * a * T := by
  intro g μ H A
  have hA : Integrable A (timeMeasure T) := cut_F_time S hS k hk hp hreg χ hs
  refine ⟨hA, ?_⟩
  let R := fun r => ∫ x, cutD (g r) (k (c - r)) χ x ∂μ r
  obtain ⟨hi, he⟩ : Integrable R (timeMeasure T) ∧ (∫ r, R r ∂timeMeasure T) = H T - H 0 :=
    compact_rate S hS k hk hp hh hT hreg χ hs
  have hi' : Integrable (fun r => 2 * (B - R r) + 4 * C * a) (timeMeasure T) :=
    (((integrable_const B).sub hi).const_mul 2).add (integrable_const _)
  have hle : ∀ᵐ r ∂timeMeasure T, A r ≤ 2 * (B - R r) + 4 * C * a := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r ht
    obtain ⟨hm, hl, hR, ha⟩ := hb r ht
    have hr := hp _ (hreg r ht)
    apply spatial_rate (g r) (k (c - r)) χ hr hs hu hm hC hB hl hR ha
    exact cutD_integrable S hS (hreg r ht) _ χ hr hs
  have hv := integral_mono_ae hA hi' hle
  have hsub : Integrable (fun r => B - R r) (timeMeasure T) := (integrable_const B).sub hi
  rw [integral_add (hsub.const_mul 2) (integrable_const (4 * C * a)),
    integral_const_mul, integral_sub (integrable_const B) hi, he,
    integral_const, integral_const, timeMeasure_real_univ hT.le, smul_eq_mul, smul_eq_mul] at hv
  linarith only [hv]

open scoped ENNReal

private lemma time_fatou {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (G : ℕ → Y → ℝ) (hG : ∀ j, Integrable (G j) ν)
    (hn : ∀ j, ∀ᵐ y ∂ν, 0 ≤ G j y)
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ j, (∫ y, G j y ∂ν) ≤ u j) :
    let L := fun y => liminf (fun j => ENNReal.ofReal (G j y)) atTop
    (∀ᵐ y ∂ν, L y < ⊤) ∧ (∫⁻ y, L y ∂ν) ≤ ENNReal.ofReal b := by
  intro L
  have hm (j : ℕ) : AEMeasurable (fun y => ENNReal.ofReal (G j y)) ν :=
    (hG j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h : (∫⁻ y, L y ∂ν) ≤ ENNReal.ofReal b := by
    apply (lintegral_liminf_le' hm).trans
    rw [← (ENNReal.tendsto_ofReal hu).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [] with j
    rw [← ofReal_integral_eq_lintegral_ofReal (hG j) (hn j)]
    exact ENNReal.ofReal_le_ofReal (hb j)
  exact ⟨ae_lt_top' (AEMeasurable.liminf hm) (h.trans_lt ENNReal.ofReal_lt_top).ne, h⟩

private lemma exhaust_slice {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (η : ℕ → X → ℝ) (hh : ∀ j x, η j x ∈ Icc 0 1)
    (ht : ∀ x, Tendsto (fun j => η j x) atTop (𝓝 1))
    (hi : ∀ j, Integrable (fun x => η j x * f x) μ)
    (hlim : liminf (fun j => ENNReal.ofReal (∫ x, η j x * f x ∂μ)) atTop < ⊤) :
    Integrable f μ ∧
      Tendsto (fun j => ∫ x, η j x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hn (j : ℕ) (x : X) : 0 ≤ η j x * f x := mul_nonneg (hh j x).1 (hp x)
  have hpoint (x : X) :
      liminf (fun j => ENNReal.ofReal (η j x * f x)) atTop = ENNReal.ofReal (f x) := by
    apply Tendsto.liminf_eq
    apply ENNReal.tendsto_ofReal
    simpa only [one_mul] using (ht x).mul_const (f x)
  have hfat := lintegral_liminf_le' (u := (atTop : Filter ℕ)) (fun j =>
    (hi j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  simp only [hpoint, ← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall (hn _))]
    at hfat
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr (hfat.trans_lt hlim)⟩
  refine ⟨hfi, ?_⟩
  apply tendsto_integral_of_dominated_convergence f (fun j => (hi j).aestronglyMeasurable) hfi
  · intro j
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hn j x)]
    exact mul_le_of_le_one_left (hp x) (hh j x).2
  · filter_upwards [] with x
    simpa only [one_mul] using (ht x).mul_const (f x)

private lemma exhaustion {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure X) (F : Y → X → ℝ) (η : ℕ → X → ℝ)
    (hh : ∀ j x, η j x ∈ Icc 0 1)
    (ht : ∀ x, Tendsto (fun j => η j x) atTop (𝓝 1))
    (hf : ∀ᵐ y ∂ν, Measurable (F y) ∧ (∀ x, 0 ≤ F y x) ∧
      ∀ j, Integrable (fun x => η j x * F y x) (μ y))
    {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝 b))
    (hb : ∀ j,
      let G := fun y => ∫ x, η j x * F y x ∂μ y
      Integrable G ν ∧ (∫ y, G y ∂ν) ≤ u j) :
    let A := fun y => ∫ x, F y x ∂μ y
    (∀ᵐ y ∂ν, Integrable (F y) (μ y)) ∧ Integrable A ν ∧ (∫ y, A y ∂ν) ≤ b := by
  intro A
  let G := fun j y => ∫ x, η j x * F y x ∂μ y
  have hn (j : ℕ) : ∀ᵐ y ∂ν, 0 ≤ G j y :=
    hf.mono fun y hy => integral_nonneg fun x => mul_nonneg (hh j x).1 (hy.2.1 x)
  obtain ⟨hfin, hbd⟩ := time_fatou ν G (fun j => (hb j).1) hn hu (fun j => (hb j).2)
  have hlim : ∀ᵐ y ∂ν, Integrable (F y) (μ y) ∧
      Tendsto (fun j => G j y) atTop (𝓝 (A y)) := by
    filter_upwards [hf, hfin] with y hy h
    exact exhaust_slice (μ y) (F y) hy.1 hy.2.1 η hh ht hy.2.2 h
  have hfat : (∫⁻ y, ENNReal.ofReal (A y) ∂ν) ≤ ENNReal.ofReal b := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hbd
    filter_upwards [hlim] with y hy
    exact (ENNReal.tendsto_ofReal hy.2).liminf_eq.symm
  have hp : ∀ᵐ y ∂ν, 0 ≤ A y := hf.mono fun y hy => integral_nonneg hy.2.1
  have hA : Integrable A ν :=
    ⟨aestronglyMeasurable_of_tendsto_ae (f := G) atTop
      (fun j => (hb j).1.aestronglyMeasurable) (hlim.mono fun _ h => h.2),
      (hasFiniteIntegral_iff_ofReal hp).mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb0 : 0 ≤ b := ge_of_tendsto' hu fun j =>
    (integral_nonneg_of_ae (hn j)).trans (hb j).2
  rw [← ofReal_integral_eq_lintegral_ofReal hA hp] at hfat
  exact ⟨hlim.mono fun _ h => h.1, hA, (ENNReal.ofReal_le_ofReal_iff hb0).mp hfat⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma entropy_limit {μ : Measure M} (ρ : C^∞⟮I, M; ℝ⟯)
    (hρ : Integrable ρ μ) (hi : Integrable (fun x => ρ x * Real.log (ρ x)) μ)
    (hm : (∫ x, ρ x ∂μ) = 1) (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hu : ∀ j x, χ j x ∈ Icc 0 1) (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, cutH ρ (χ j) x ∂μ) atTop
      (𝓝 ((∫ x, ρ x * Real.log (ρ x) ∂μ) - 1)) := by
  rw [← hm, ← integral_sub hi hρ]
  apply tendsto_integral_of_dominated_convergence _ _ (hi.sub hρ).norm
  · intro j
    filter_upwards [] with x
    unfold cutH
    rw [norm_mul, Real.norm_eq_abs (χ j x ^ 2), abs_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    nlinarith [(hu j x).1, (hu j x).2]
  · filter_upwards [] with x
    simpa only [cutH, one_pow, one_mul] using
      ((ht x).pow 2).mul_const (ρ x * Real.log (ρ x) - ρ x)
  · intro j
    exact ((χ j).contMDiff.continuous.pow 2).aestronglyMeasurable.mul
      (hi.sub hρ).aestronglyMeasurable

private lemma fisher_spatial (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, 0 < ρ x) (χ : ℕ → C^∞⟮I, M; ℝ⟯) (hs : ∀ j, HasCompactSupport (χ j)) :
    Measurable (rowFisherDensity g ρ) ∧ (∀ x, 0 ≤ rowFisherDensity g ρ x) ∧
      ∀ j, Integrable (fun x => χ j x ^ 2 * rowFisherDensity g ρ x)
        (riemannianVolumeMeasure I M g) := by
  have hf : Continuous (rowFisherDensity g ρ) :=
    (ρ.contMDiff.continuous.inv₀ (fun x => (hp x).ne')).mul
      (contMDiff_g_inner_of_smooth_sections g (gradG g ρ) (gradG g ρ)).continuous
  refine ⟨hf.measurable, fun x =>
    mul_nonneg (inv_nonneg.mpr (hp x).le) (metric_inner_self_nonneg g x _), fun j => ?_⟩
  have hsq : HasCompactSupport (fun x => χ j x ^ 2) := by
    simp only [sq]
    exact (hs j).mul_right
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (((χ j).contMDiff.continuous.pow 2).mul hf) hsq.mul_right

/-- The integrated Fisher bound for the positive solution on the original proper slab. -/
theorem native_row_fisher {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : nativeRowFisherContract S k := by
  unfold nativeRowFisherContract
  intro hS hk hp hh c T K B hT hreg hslab
  unfold rowSlabBounds at hslab
  obtain ⟨hK, hB, hr, χ, hs, hu, ht, a, ha, he⟩ := hslab
  unfold rowFisherEstimate
  intro g μ ρ F A H
  have hrow (r : ℝ) (h : r ∈ Icc 0 T) : Integrable (ρ r) (μ r) ∧
      Integrable (fun x => ρ r x * Real.log (ρ r x)) (μ r) ∧ hasRowCutoffs (g r) (ρ r) := by
    obtain ⟨hv, hm, hb⟩ := hr r h
    let : IsFiniteMeasure (μ r) := hv
    have hi : Integrable (ρ r) (μ r) := by
      by_contra hn
      exact zero_ne_one ((integral_undef hn).symm.trans hm)
    have hpos := hp _ (hreg r h)
    exact ⟨hi, entropy_integrable _ hpos (fun x => (hb x).1),
      weighted_cutoffs _ _ hpos (fun x => (hb x).1) χ hs hu ht a ha hK (fun j => he j r h)⟩
  refine ⟨hrow, ?_⟩
  obtain ⟨C, hC, hc⟩ := log_bound K
  let Eχ := fun j r => ∫ x, cutH (ρ r) (χ j) x ∂μ r
  have hlim (r : ℝ) (h : r ∈ Icc 0 T) :
      Tendsto (fun j => Eχ j r) atTop (𝓝 (H r - 1)) :=
    entropy_limit _ (hrow r h).1 (hrow r h).2.1 (hr r h).2.1 χ hu ht
  let u := fun j => 2 * (Eχ j 0 - Eχ j T + B * T) + 4 * C * a j * T
  have hub : Tendsto u atTop (𝓝 (2 * (H 0 - H T + B * T))) := by
    have h0 := hlim 0 ⟨le_rfl, hT.le⟩
    have h1 := hlim T ⟨hT.le, le_rfl⟩
    have hz := (((h0.sub h1).add_const (B * T)).const_mul 2).add
      ((ha.const_mul (4 * C)).mul_const T)
    simpa only [sub_sub_sub_cancel_right, mul_zero, zero_mul, add_zero] using hz
  refine exhaustion (timeMeasure T) μ F (fun j x => χ j x ^ 2) ?_ ?_ ?_ hub ?_
  · intro j x
    exact ⟨sq_nonneg _, by nlinarith [(hu j x).1, (hu j x).2]⟩
  · intro x
    simpa only [one_pow] using (ht x).pow 2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r h
    exact fisher_spatial _ _ (hp _ (hreg r h)) χ hs
  · intro j
    refine slab_rate S hS k hk hp hh hT hreg (χ j) (hs j) (hu j) hC hB (a := a j) ?_
    intro r h
    obtain ⟨_, hm, hb⟩ := hr r h
    exact ⟨hm, fun x => hc _ ⟨hp _ (hreg r h) x, (hb x).1⟩, fun x => (hb x).2, he j r h⟩

end DifferentialGeometry.PDE.RicciFlow
end
