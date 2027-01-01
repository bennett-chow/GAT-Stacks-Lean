module

public import GenericTypeI.Defs.PendingBamEntropy
public import GenericTypeI.Entropy.BamCor38
public import GenericTypeI.Entropy.PerelmanHarnack
public import DGExt.Analysis.Measure.Wasserstein.Basic
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
public import DifferentialGeometry.Geometry.Metric.Lipschitz
public import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
public import DifferentialGeometry.Geometry.Metric.LipschitzApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.LocalLipschitz
public import DifferentialGeometry.Geometry.Metric.Variation.GradientNorm
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
public import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
public import DifferentialGeometry.Geometry.Operator.Laplacian.LocalRestriction
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral

/-!
# Bamler's Lemma 2.7 (`W_1`-Wasserstein Monotonicity along Ricci Flow)

Formalizes R. H. Bamler, *Entropy and heat kernel bounds on a Ricci flow background*,
arXiv:2008.07093v3 (`HK08-arxiv-3.tex`, lines 376–431, Lemmas 2.6 and 2.7,
`BamEntropyLem2_7Statement` in `GenericTypeI/Defs/PendingBamEntropy.lean`):

1. **Part 2 from Part 1 (`wassersteinOne_conjHeatKernel_le_of_monotone`)**: unconditional deduction
   of `W_1^{g_t}(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d_{t₀}(x₁, x₂)` for all `t ≤ t₀` in `D.carrier` from
   Part 1 (`W_1` monotonicity for smooth conjugate heat densities).
2. **Bochner gradient-norm contraction along Ricci flow**: unconditional proof on open regular
   intervals (`normGradSqFun_le_of_isHeat_open`) that for any smooth solution `u` of
   `□ u = ∂_t u - Δ_{g(t)} u = 0` along a Ricci flow `∂_t g = -2 Ric` on a closed manifold,
   `(∂_t - Δ) |∇ u|²_{g(t)} = -2 |∇² u|² ≤ 0`, hence
   `sup_M |∇ u(t₂)|_{g(t₂)} ≤ sup_M |∇ u(t₁)|_{g(t₁)}` via the scalar parabolic weak maximum
   principle; `normGradSqFun_le_of_isHeatOn` and `lipschitzWith_of_isHeatOn` extend this up to
   closed endpoints `[a, b]` under the boundary `C¹` continuity hypothesis `hN_cont`.
3. **Conjugate-heat / forward-heat pairing + `W_1` monotonicity (Part 1)**: unconditional proof of
   `d/dt ∫ u(t) v(t) dg_t = 0` for `□ u = 0`, `□* v = 0`, smooth `1`-Lipschitz approximation on a
   closed Riemannian manifold, and conditional reductions `bamEntropy_lem2_7_of_forwardHeatExists`
   (from `ForwardHeatSmoothExistsStatement`, which packages `IsHeatOn` existence together with
   endpoint `C¹` continuity of `|∇ u|²`) and `bamEntropy_lem2_7_of_heatKernel` (from
   `HeatKernelExistsUniqueStatement` plus the currently unproved short-time gradient preservation
   `HeatKernelFwdGradientBoundStatement`).

## References

* Bamler, arXiv:2008.07093v3, Section 2.3–2.4, Lemmas 2.6 and 2.7 (`Lem_Lipschitz_preserved`,
  `Lem_monotonicity_W1`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open _root_.Bundle Filter MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff _root_.Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

/-! ## Section 1: Part 2 from Part 1 (Unconditional) -/

section Part2FromPart1

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

local instance instMeasurableSpaceBamLem27 : MeasurableSpace M := borel M
local instance instBorelSpaceBamLem27 : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
/-- At the base time `t₀`, the `W_1`-distance between two conjugate heat kernel measures is the
`t₀`-Riemannian distance of their base points:
`W_1^{g_{t₀}}(ν_{x₁,t₀;t₀}, ν_{x₂,t₀;t₀}) = d_{t₀}(x₁, x₂)`. -/
theorem wassersteinOne_conjHeatKernelProba_self
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
    wassersteinOne
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t₀ ht₀ ht₀ le_rfl)
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t₀ ht₀ ht₀ le_rfl) =
      riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₀)
  rw [conjHeatKernelProba_self S K hK hpos hmass x₁ ht₀,
    conjHeatKernelProba_self S K hK hpos hmass x₂ ht₀,
    wassersteinOne_diracProba, inducedMetricSpace_dist,
    ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (S.base.metric t₀) x₁ x₂)]

omit [BoundarylessManifold I M] in
/-- **Terminal limit of `W_1^{g_s}(ν_{x₁,t₀;s}, ν_{x₂,t₀;s})` as `s ↗ t₀`:**
for every `ε > 0`, eventually for `s < t₀` in `D.carrier` close to `t₀`,
`W_1^{g_s}(ν_{x₁,t₀;s}, ν_{x₂,t₀;s}) ≤ d_{t₀}(x₁, x₂) + ε`. -/
theorem eventually_wassersteinOne_conjHeatKernelProba_le
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ : Real} (ht₀ : t₀ ∈ D.carrier) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ s : Real in 𝓝[D.carrier ∩ Set.Iio t₀] t₀,
      ∀ (hs : s ∈ D.carrier) (hst : s < t₀),
        (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
         wassersteinOne
           (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ hs hst.le)
           (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ hs hst.le)) ≤
          riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ + (ε : ℝ≥0∞) := by
  set d₀ : Real := (riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂).toReal with hd₀def
  have hd₀_nonneg : 0 ≤ d₀ := ENNReal.toReal_nonneg
  have hεpos : (0 : Real) < (ε : Real) := by exact_mod_cast hε
  let φ₁ : M → Real := fun y => (riemannianEDistOf (I := I) (S.base.metric t₀) x₁ y).toReal
  let φ₂ : M → Real := fun y => (riemannianEDistOf (I := I) (S.base.metric t₀) x₂ y).toReal
  have hφ₁_cont : Continuous φ₁ :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t₀)).comp
      (continuous_const.prodMk continuous_id)
  have hφ₂_cont : Continuous φ₂ :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t₀)).comp
      (continuous_const.prodMk continuous_id)
  have hφ₁_x₁ : φ₁ x₁ = 0 := by
    simp only [φ₁, riemannianEDistOf_self, ENNReal.toReal_zero]
  have hφ₂_x₂ : φ₂ x₂ = 0 := by
    simp only [φ₂, riemannianEDistOf_self, ENNReal.toReal_zero]
  have hlim₁ := hK.conj_heat_terminal x₁ t₀ ht₀ φ₁ hφ₁_cont
  have hlim₂ := hK.conj_heat_terminal x₂ t₀ ht₀ φ₂ hφ₂_cont
  rw [hφ₁_x₁] at hlim₁
  rw [hφ₂_x₂] at hlim₂
  have hcontδ : Continuous (fun δ : Real => Real.exp (δ / 2) * (d₀ + (ε : Real) / 4)) := by
    fun_prop
  have hδev : ∀ᶠ δ : Real in 𝓝 (0 : Real),
      Real.exp (δ / 2) * (d₀ + (ε : Real) / 4) ≤ d₀ + (ε : Real) / 2 := by
    refine hcontδ.continuousAt.eventually (eventually_le_nhds ?_)
    have h0 : Real.exp ((0 : Real) / 2) * (d₀ + (ε : Real) / 4) = d₀ + (ε : Real) / 4 := by
      simp
    linarith
  obtain ⟨δ, hδsmall, hδpos⟩ :=
    (hδev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin :
      ∀ᶠ δ : Real in 𝓝[>] (0 : Real), 0 < δ) |>.exists
  have hdist_cmp := eventually_edist_comparison (I := I) hD S hS ht₀ hδpos
  have hsmall₁ : ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀,
      ∫ y, φ₁ y * K x₁ t₀ y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) ≤ (ε : Real) / 8 :=
    hlim₁.eventually (eventually_le_nhds (by positivity))
  have hsmall₂ : ∀ᶠ s in 𝓝[D.carrier ∩ Set.Iio t₀] t₀,
      ∫ y, φ₂ y * K x₂ t₀ y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) ≤ (ε : Real) / 8 :=
    hlim₂.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hdist_cmp, hsmall₁, hsmall₂] with s hs_cmp hs₁ hs₂ hsc hst
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  let ν₁ := conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ hsc hst.le
  let ν₂ := conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ hsc hst.le
  have hds_le (a b : M) :
      (riemannianEDistOf (I := I) (S.base.metric s) a b).toReal ≤
        Real.exp (δ / 2) * (riemannianEDistOf (I := I) (S.base.metric t₀) a b).toReal := by
    have h1 := (hs_cmp a b).1
    have hfin : ENNReal.ofReal (Real.exp (δ / 2)) *
        riemannianEDistOf (I := I) (S.base.metric t₀) a b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ a b)
    have h2 := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  have hI₁_eq : ∫ y, φ₁ y ∂(ν₁ : Measure M) =
      ∫ y, φ₁ y * K x₁ t₀ y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) :=
    integral_conjHeatKernelMeasure_of_lt (I := I) S K hst
      (hK.sliceSmooth_right x₁ t₀ ht₀ s hsc hst).continuous
      (fun y => (hpos x₁ t₀ ht₀ y s hsc hst).le) φ₁
  have hI₂_eq : ∫ y, φ₂ y ∂(ν₂ : Measure M) =
      ∫ y, φ₂ y * K x₂ t₀ y s
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) :=
    integral_conjHeatKernelMeasure_of_lt (I := I) S K hst
      (hK.sliceSmooth_right x₂ t₀ ht₀ s hsc hst).continuous
      (fun y => (hpos x₂ t₀ ht₀ y s hsc hst).le) φ₂
  have hφ₁_int : Integrable φ₁ (ν₁ : Measure M) :=
    hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ₂_int : Integrable φ₂ (ν₂ : Measure M) :=
    hφ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wassersteinOne]
  refine iSup_le fun f => ?_
  have hf₁_int : Integrable (fun y => f y - f x₁) (ν₁ : Measure M) :=
    (f.integrable (ν₁ : Measure M)).sub (integrable_const _)
  have hf₂_int : Integrable (fun y => f y - f x₂) (ν₂ : Measure M) :=
    (f.integrable (ν₂ : Measure M)).sub (integrable_const _)
  have hsub₁ : (∫ y, f y ∂(ν₁ : Measure M)) - f x₁ =
      ∫ y, (f y - f x₁) ∂(ν₁ : Measure M) := by
    rw [integral_sub (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real_def]
  have hsub₂ : (∫ y, f y ∂(ν₂ : Measure M)) - f x₂ =
      ∫ y, (f y - f x₂) ∂(ν₂ : Measure M) := by
    rw [integral_sub (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real_def]
  have hdiff_eq : lipschitzIntegralDiff ν₁ ν₂ f =
      (∫ y, (f y - f x₁) ∂(ν₁ : Measure M)) -
        (∫ y, (f y - f x₂) ∂(ν₂ : Measure M)) + (f x₁ - f x₂) := by
    unfold lipschitzIntegralDiff
    linarith [hsub₁, hsub₂]
  have hlip (a b : M) : |f a - f b| ≤
      Real.exp (δ / 2) * (riemannianEDistOf (I := I) (S.base.metric t₀) a b).toReal := by
    have hfl : |f a - f b| ≤ dist a b := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using f.lipschitz.dist_le_mul a b
    rw [inducedMetricSpace_dist] at hfl
    exact hfl.trans (hds_le a b)
  have hterm₁ : |∫ y, (f y - f x₁) ∂(ν₁ : Measure M)| ≤ Real.exp (δ / 2) * ((ε : Real) / 8) := by
    calc |∫ y, (f y - f x₁) ∂(ν₁ : Measure M)|
        ≤ ∫ y, |f y - f x₁| ∂(ν₁ : Measure M) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Real.exp (δ / 2) * φ₁ y) ∂(ν₁ : Measure M) := by
          refine integral_mono hf₁_int.abs (hφ₁_int.const_mul _) fun y => ?_
          simpa only [φ₁, riemannianEDistOf_comm (S.base.metric t₀) x₁ y] using hlip y x₁
      _ = Real.exp (δ / 2) * ∫ y, φ₁ y ∂(ν₁ : Measure M) := integral_const_mul _ _
      _ ≤ Real.exp (δ / 2) * ((ε : Real) / 8) := by
          rw [hI₁_eq]; exact mul_le_mul_of_nonneg_left hs₁ (Real.exp_pos _).le
  have hterm₂ : |∫ y, (f y - f x₂) ∂(ν₂ : Measure M)| ≤ Real.exp (δ / 2) * ((ε : Real) / 8) := by
    calc |∫ y, (f y - f x₂) ∂(ν₂ : Measure M)|
        ≤ ∫ y, |f y - f x₂| ∂(ν₂ : Measure M) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Real.exp (δ / 2) * φ₂ y) ∂(ν₂ : Measure M) := by
          refine integral_mono hf₂_int.abs (hφ₂_int.const_mul _) fun y => ?_
          simpa only [φ₂, riemannianEDistOf_comm (S.base.metric t₀) x₂ y] using hlip y x₂
      _ = Real.exp (δ / 2) * ∫ y, φ₂ y ∂(ν₂ : Measure M) := integral_const_mul _ _
      _ ≤ Real.exp (δ / 2) * ((ε : Real) / 8) := by
          rw [hI₂_eq]; exact mul_le_mul_of_nonneg_left hs₂ (Real.exp_pos _).le
  have hterm₃ : |f x₁ - f x₂| ≤ Real.exp (δ / 2) * d₀ := hlip x₁ x₂
  have hf_le : lipschitzIntegralDiff ν₁ ν₂ f ≤ Real.exp (δ / 2) * (d₀ + (ε : Real) / 4) := by
    calc lipschitzIntegralDiff ν₁ ν₂ f
        ≤ |∫ y, (f y - f x₁) ∂(ν₁ : Measure M)| +
            |∫ y, (f y - f x₂) ∂(ν₂ : Measure M)| + |f x₁ - f x₂| := by
          rw [hdiff_eq]
          linarith [le_abs_self (∫ y, (f y - f x₁) ∂(ν₁ : Measure M)),
            neg_le_abs (∫ y, (f y - f x₂) ∂(ν₂ : Measure M)),
            le_abs_self (f x₁ - f x₂)]
      _ ≤ Real.exp (δ / 2) * ((ε : Real) / 8) + Real.exp (δ / 2) * ((ε : Real) / 8) +
            Real.exp (δ / 2) * d₀ := by linarith
      _ = Real.exp (δ / 2) * (d₀ + (ε : Real) / 4) := by ring
  calc ENNReal.ofReal (lipschitzIntegralDiff ν₁ ν₂ f)
      ≤ ENNReal.ofReal (Real.exp (δ / 2) * (d₀ + (ε : Real) / 4)) := ENNReal.ofReal_le_ofReal hf_le
    _ ≤ ENNReal.ofReal (d₀ + (ε : Real) / 2) := ENNReal.ofReal_le_ofReal hδsmall
    _ = ENNReal.ofReal d₀ + ENNReal.ofReal ((ε : Real) / 2) :=
        ENNReal.ofReal_add hd₀_nonneg (by positivity)
    _ ≤ riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ + (ε : ℝ≥0∞) := by
        rw [hd₀def, ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ x₁ x₂)]
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

omit [BoundarylessManifold I M] in
/-- **Part 2 from Part 1 (unconditional, zero extra hypotheses)**:
Given monotonicity of `t ↦ W_1^{g_t}(v₁ dg_t, v₂ dg_t)` for smooth conjugate heat densities
`v₁, v₂` (Part 1 of `BamEntropyLem2_7Statement`), deduce
`W_1^{g_t}(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d_{t₀}(x₁, x₂)` for all `t ≤ t₀` in `D.carrier`. -/
theorem wassersteinOne_conjHeatKernel_le_of_monotone
    (hpart1 : ∀ (D : RealTimeInterval), D.IsGenuine →
      ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
      ∀ (J : Set ℝ), J ⊆ D.carrier →
      ∀ (v₁ v₂ : ℝ → M → ℝ),
        ∀ (h₁ : IsConjHeatDensityOn (I := I) S J v₁),
        ∀ (h₂ : IsConjHeatDensityOn (I := I) S J v₂),
        ∀ (t₁ : ℝ), ∀ (ht₁ : t₁ ∈ J), ∀ (t₂ : ℝ), ∀ (ht₂ : t₂ ∈ J), t₁ ≤ t₂ →
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₁)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S t₁ (v₁ t₁) (h₁.isProbability t₁ ht₁))
             (volumeDensityProbabilityMeasure (I := I) S t₁ (v₂ t₁) (h₂.isProbability t₁ ht₁))) ≤
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (h₁.isProbability t₂ ht₂))
             (volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (h₂.isProbability t₂ ht₂))))
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (K : M → Real → M → Real → Real) (hK : IsHeatKernel (I := I) S K)
    (hsm : IsHeatKernelSmooth (I := I) D K)
    (hpos : IsHeatKernelPositive D K) (hmass : IsHeatKernelUnitMass (I := I) S K)
    (x₁ x₂ : M) {t₀ t : Real} (ht₀ : t₀ ∈ D.carrier) (ht : t ∈ D.carrier) (hle : t ≤ t₀) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
    wassersteinOne
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hle)
        (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t ht₀ ht hle) ≤
      riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hsub : Set.Ioo t t₀ ⊆ D.carrier := fun s hs =>
      hD.ordConnected.out ht ht₀ ⟨hs.1.le, hs.2.le⟩
    have hd₁ := isConjHeatDensityOn_conjHeatKernel_Ioo (I := I) hD S K hK hsm hpos hmass x₁ ht₀
      ht hlt.le
    have hd₂ := isConjHeatDensityOn_conjHeatKernel_Ioo (I := I) hD S K hK hsm hpos hmass x₂ ht₀
      ht hlt.le
    -- Step A: For every interior time `s₁ ∈ (t, t₀)`, `W_1^{g_{s₁}} ≤ d_{t₀}(x₁, x₂)` by `s₂ ↗ t₀`.
    have hIoo_le : ∀ s₁ (hs₁ : s₁ ∈ Set.Ioo t t₀),
        (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
         wassersteinOne
           (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s₁ ht₀ (hsub hs₁) hs₁.2.le)
           (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s₁ ht₀ (hsub hs₁) hs₁.2.le)) ≤
          riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ := by
      intro s₁ hs₁
      refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε _
      have hev := eventually_wassersteinOne_conjHeatKernelProba_le (I := I) hD S hS K hK hpos
        hmass x₁ x₂ ht₀ hε
      have hsub_s₁ : Set.Ioo s₁ t₀ ⊆ D.carrier ∩ Set.Iio t₀ := fun s₂ hs₂ =>
        ⟨hsub ⟨hs₁.1.trans hs₂.1, hs₂.2⟩, hs₂.2⟩
      have hev' := hev.filter_mono (nhdsWithin_mono t₀ hsub_s₁)
      have hne : (𝓝[Set.Ioo s₁ t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs₁.2.ne]
        exact ⟨hs₁.2.le, le_rfl⟩
      obtain ⟨s₂, hs₂_ev, hs₂_mem⟩ := (hev'.and self_mem_nhdsWithin).exists
      have hs₂_Ioo : s₂ ∈ Set.Ioo t t₀ := ⟨hs₁.1.trans hs₂_mem.1, hs₂_mem.2⟩
      have hmono := hpart1 D hD S hS (Set.Ioo t t₀) hsub (fun s y => K x₁ t₀ y s)
        (fun s y => K x₂ t₀ y s) hd₁ hd₂ s₁ hs₁ s₂ hs₂_Ioo hs₂_mem.1.le
      rw [volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
          ht₀ (hsub hs₁) hs₁.2 (hd₁.isProbability s₁ hs₁),
        volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
          ht₀ (hsub hs₁) hs₁.2 (hd₂.isProbability s₁ hs₁),
        volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₁
          ht₀ (hsub hs₂_Ioo) hs₂_Ioo.2 (hd₁.isProbability s₂ hs₂_Ioo),
        volumeDensityProbabilityMeasure_eq_conjHeatKernelProba (I := I) S K hK hpos hmass x₂
          ht₀ (hsub hs₂_Ioo) hs₂_Ioo.2 (hd₂.isProbability s₂ hs₂_Ioo)] at hmono
      exact hmono.trans (hs₂_ev (hsub hs₂_Ioo) hs₂_mem.2)
    -- Step B: Pass `s ↓ t` using `eventually_inner_comparison_above` and
    -- `tendsto_integral_conjHeatKernelMeasure`.
    obtain ⟨t₁, ht₁, htt₁, ht₁t₀⟩ : ∃ t₁ : ℝ, t₁ ∈ D.carrier ∧ t < t₁ ∧ t₁ < t₀ :=
      ⟨(t + t₀) / 2, hsub ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    set l := 𝓝[D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁] t with hl
    have hlne : l.NeBot := by
      have h1 : (𝓝[Set.Ioo t t₁] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htt₁.ne]
        exact ⟨le_rfl, htt₁.le⟩
      exact h1.mono (nhdsWithin_mono t fun s hs => ⟨⟨hsub ⟨hs.1, lt_trans hs.2 ht₁t₀⟩, hs.1⟩, hs.2⟩)
    let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
    rw [wassersteinOne]
    refine iSup_le fun f => ?_
    let ν₁t := conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ t ht₀ ht hlt.le
    let ν₂t := conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ t ht₀ ht hlt.le
    set L : Real := lipschitzIntegralDiff ν₁t ν₂t f with hLdef
    have hδ_bound : ∀ δ : Real, 0 < δ →
        ENNReal.ofReal (Real.exp (-δ / 2) * L) ≤
          riemannianEDistOf (I := I) (S.base.metric t₀) x₁ x₂ := by
      intro δ hδ
      have hcmp := (eventually_inner_comparison_above (I := I) hD S hS ht ht₁ htt₁ hδ).filter_mono
        (nhdsWithin_mono t fun (s : Real) (hs : s ∈ D.carrier ∩ Set.Ioi t ∩ Set.Iio t₁) =>
          (⟨hs.1.2.le, hs.2.le⟩ : s ∈ Set.Icc t t₁))
      obtain ⟨C, hC0, hCb⟩ := f.bound
      let ψ : M → Real := fun y => f y + C
      have hψ_cont : Continuous ψ := f.lipschitz.continuous.add continuous_const
      have hψ_nonneg : ∀ y : M, 0 ≤ ψ y := fun y => by linarith [(abs_le.mp (hCb y)).1]
      have hlim₁ := tendsto_integral_conjHeatKernelMeasure (I := I) hD S hS K hK hsm hpos
        ht₀ ht hlt htt₁ ht₁ ht₁t₀ x₁ ψ hψ_cont hψ_nonneg
      have hlim₂ := tendsto_integral_conjHeatKernelMeasure (I := I) hD S hS K hK hsm hpos
        ht₀ ht hlt htt₁ ht₁ ht₁t₀ x₂ ψ hψ_cont hψ_nonneg
      have hsub_C (s : Real) (hs : s ∈ D.carrier) (hst : s < t₀) (x : M) :
          (∫ y, ψ y ∂conjHeatKernelMeasure (I := I) S K x t₀ s) - C =
            ∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x t₀ s := by
        have _ : IsProbabilityMeasure (conjHeatKernelMeasure (I := I) S K x t₀ s) :=
          isProbabilityMeasure_conjHeatKernelMeasure (I := I) S K hK
            (fun x' t' ht' y' s' hs' hlt' => (hpos x' t' ht' y' s' hs' hlt').le)
            hmass ht₀ hs hst.le
        have hint : Integrable f (conjHeatKernelMeasure (I := I) S K x t₀ s) :=
          f.lipschitz.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change (∫ y, (f y + C) ∂conjHeatKernelMeasure (I := I) S K x t₀ s) - C = _
        rw [integral_add hint (integrable_const C), integral_const]
        simp [Measure.real_def]
      have hlim₁' : Tendsto (fun s : Real =>
          ∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₁ t₀ s) l
          (𝓝 (∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₁ t₀ t)) := by
        rw [← hsub_C t ht hlt x₁]
        refine (hlim₁.sub_const C).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hsub_C s hs.1.1 (lt_trans hs.2 ht₁t₀) x₁
      have hlim₂' : Tendsto (fun s : Real =>
          ∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₂ t₀ s) l
          (𝓝 (∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₂ t₀ t)) := by
        rw [← hsub_C t ht hlt x₂]
        refine (hlim₂.sub_const C).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hsub_C s hs.1.1 (lt_trans hs.2 ht₁t₀) x₂
      have hlim_diff : Tendsto (fun s : Real => ENNReal.ofReal (Real.exp (-δ / 2) *
          ((∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₁ t₀ s) -
            ∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₂ t₀ s))) l
          (𝓝 (ENNReal.ofReal (Real.exp (-δ / 2) * L))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact tendsto_const_nhds.mul (hlim₁'.sub hlim₂')
      refine le_of_tendsto hlim_diff ?_
      filter_upwards [self_mem_nhdsWithin, hcmp] with s hs hscmp
      have hsIoo : s ∈ Set.Ioo t t₀ := ⟨hs.1.2, lt_trans hs.2 ht₁t₀⟩
      have hrev : ∀ (p : M) (v : TangentSpace I p),
          (S.base.metric t).inner p v v ≤ Real.exp δ * (S.base.metric s).inner p v v := by
        intro p v
        have h1 := (hscmp p v).1
        have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc (S.base.metric t).inner p v v
            = Real.exp δ * (Real.exp (-δ) * (S.base.metric t).inner p v v) := by
              rw [← mul_assoc, hexp, one_mul]
          _ ≤ Real.exp δ * (S.base.metric s).inner p v v :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
      have hsqrt : Real.sqrt (Real.exp δ) = Real.exp (δ / 2) := by
        have hsq : Real.exp δ = Real.exp (δ / 2) * Real.exp (δ / 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq, Real.sqrt_mul_self (Real.exp_pos (δ / 2)).le]
      have hfl_t (a b : M) :
          |f a - f b| ≤ (riemannianEDistOf (I := I) (S.base.metric t) a b).toReal := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul, inducedMetricSpace_dist] using
          f.lipschitz.dist_le_mul a b
      let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
      let f_δ : BoundedOneLipschitz M :=
        { toFun := fun y => Real.exp (-δ / 2) * f y
          lipschitz := by
            refine LipschitzWith.of_dist_le_mul fun a b => ?_
            change |Real.exp (-δ / 2) * f a - Real.exp (-δ / 2) * f b| ≤ 1 * dist a b
            rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le, one_mul]
            have hfl := hfl_t a b
            have hed := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
              (g := S.base.metric t) (h := S.base.metric s) (c := Real.exp δ)
              (Real.exp_pos δ) hrev a b
            have hfin : ENNReal.ofReal (Real.exp (δ / 2)) *
                riemannianEDistOf (I := I) (S.base.metric s) a b ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ a b)
            rw [hsqrt] at hed
            have hdt := ENNReal.toReal_mono hfin hed
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hdt
            have hexp2 : Real.exp (-δ / 2) * Real.exp (δ / 2) = 1 := by
              rw [← Real.exp_add, show -δ / 2 + δ / 2 = 0 by ring, Real.exp_zero]
            have hdt' : (riemannianEDistOf (I := I) (S.base.metric t) a b).toReal ≤
                Real.exp (δ / 2) * (riemannianEDistOf (I := I) (S.base.metric s) a b).toReal :=
              hdt
            calc Real.exp (-δ / 2) * |f a - f b|
                ≤ Real.exp (-δ / 2) *
                    (Real.exp (δ / 2) *
                      (riemannianEDistOf (I := I) (S.base.metric s) a b).toReal) :=
                  mul_le_mul_of_nonneg_left (hfl.trans hdt') (Real.exp_pos _).le
              _ = dist a b := by
                  rw [← mul_assoc, hexp2, one_mul, inducedMetricSpace_dist]
          bound := ⟨Real.exp (-δ / 2) * C, mul_nonneg (Real.exp_pos _).le hC0, fun y => by
            rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hCb y) (Real.exp_pos _).le⟩ }
      have hpair_eq : Real.exp (-δ / 2) *
          ((∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₁ t₀ s) -
            ∫ y, f y ∂conjHeatKernelMeasure (I := I) S K x₂ t₀ s) =
          lipschitzIntegralDiff
            (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ (hsub hsIoo) hsIoo.2.le)
            (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ (hsub hsIoo) hsIoo.2.le)
            f_δ := by
        simp only [lipschitzIntegralDiff, conjHeatKernelProba, ProbabilityMeasure.coe_mk, f_δ,
          integral_const_mul]
        ring
      rw [hpair_eq]
      exact (le_iSup (fun g : BoundedOneLipschitz M =>
        ENNReal.ofReal (lipschitzIntegralDiff
          (conjHeatKernelProba (I := I) S K hK hpos hmass x₁ t₀ s ht₀ (hsub hsIoo) hsIoo.2.le)
          (conjHeatKernelProba (I := I) S K hK hpos hmass x₂ t₀ s ht₀ (hsub hsIoo) hsIoo.2.le)
          g)) f_δ).trans (hIoo_le s hsIoo)
    have hlim0 : Tendsto (fun δ : Real => ENNReal.ofReal (Real.exp (-δ / 2) * L))
        (𝓝[>] (0 : Real)) (𝓝 (ENNReal.ofReal L)) := by
      have hc : Continuous (fun δ : Real => ENNReal.ofReal (Real.exp (-δ / 2) * L)) :=
        ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_neg.div_const 2)).mul
          continuous_const)
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h0
    exact le_of_tendsto hlim0 (eventually_nhdsWithin_of_forall fun δ hδ => hδ_bound δ hδ)
  · exact le_of_eq (wassersteinOne_conjHeatKernelProba_self S K hK hpos hmass x₁ x₂ ht₀)

end Part2FromPart1

/-! ## Section 2: Bochner Gradient-Norm Contraction along Ricci Flow -/

section BochnerBoundaryless

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [I.Boundaryless]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
lemma contMDiff_slice_of_open
    {U : Set Real} (hUo : IsOpen U) {u : Real → M → Real}
    (hu : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => u q.1 q.2) (U ×ˢ Set.univ))
    {t : Real} (ht : t ∈ U) : ContMDiff I 𝓘(Real, Real) ∞ (u t) := by
  intro x
  have hmem : U ×ˢ (Set.univ : Set M) ∈ 𝓝 (t, x) := (hUo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  exact (hu.contMDiffAt hmem).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

omit [SigmaCompactSpace M] in
/-- **Bochner parabolic inequality for `|∇ u|²_{g(t)}` along a Ricci flow**:
If `u` is jointly smooth on `U × M` (with `U ⊆ D.regular` open) and solves `∂_t u = Δ_{g(t)} u`,
then `(∂_t - Δ_{g(t)}) |∇ u|²_{g(t)} = -2 |∇² u|²_{g(t)} ≤ 0` pointwise on `U × M`. -/
theorem bochner_heat_normGradSq_eq_boundaryless
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {U : Set Real} (hUo : IsOpen U) (hU : U ⊆ D.regular)
    {u : Real → M → Real}
    (hu_sm : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => u q.1 q.2) (U ×ˢ Set.univ))
    (hu_eq : ∀ t ∈ U, ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    {t : Real} (ht : t ∈ U) (x : M) :
    HasDerivAt
        (fun s => normGradSqFun (I := I) (S.base.metric s) (u s) x)
        (laplacianAt (I := I) (flowG (I := I) S) t
            (normGradSqFun (I := I) (S.base.metric t) (u t)) x -
          2 * normSq0S (I := I) (S.base.metric t) x 2
            (hessianSec (I := I) (metricCov (S.base.metric t))
              (metricCov_smooth (S.base.metric t)) (u t)
              (contMDiff_slice_of_open hUo hu_sm ht) x))
        t := by
  classical
  have hut : ContMDiff I 𝓘(Real, Real) ∞ (u t) := contMDiff_slice_of_open hUo hu_sm ht
  let ut : M → Real := fun y => laplacianAt (I := I) (flowG (I := I) S) t (u t) y
  have hut_lap : ContMDiff I 𝓘(Real, Real) ∞ ut := by
    have hL : ut = laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (u t) := by
      funext y; rfl
    rw [hL]
    exact contMDiff_laplacian_leviCivita (S.base.metric t) hut
  let u' : Real → M → Real := fun s y => if s ∈ U then u s y else 0
  have hu'_sm : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
      (fun q : Real × M => u' q.1 q.2) (t, x) := by
    have hmem : U ×ˢ (Set.univ : Set M) ∈ 𝓝 (t, x) :=
      (hUo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
    have heq : (fun q : Real × M => u' q.1 q.2) =ᶠ[𝓝 (t, x)] fun q : Real × M => u q.1 q.2 := by
      filter_upwards [hmem] with q hq
      simp [u', hq.1]
    exact ((hu_sm.contMDiffAt hmem).of_le (by decide)).congr_of_eventuallyEq heq
  have hu'_diff (s : Real) : MDifferentiableAt I 𝓘(Real, Real) (u' s) x := by
    by_cases hs : s ∈ U
    · have heq : u' s = u s := funext fun y => by simp [u', hs]
      rw [heq]
      exact (contMDiff_slice_of_open hUo hu_sm hs).mdifferentiable (by simp) x
    · have heq : u' s = fun _ => 0 := funext fun y => by simp [u', hs]
      rw [heq]
      exact mdifferentiableAt_const
  have hu'_time (y : M) : HasDerivAt (fun s => u' s y) (ut y) t := by
    have heq : (fun s => u' s y) =ᶠ[𝓝 t] fun s => u s y := by
      filter_upwards [hUo.mem_nhds ht] with s hs
      simp [u', hs]
    exact (hu_eq t ht y).congr_of_eventuallyEq heq
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun s => mvfderiv (I := I) (u s) x v) (mvfderiv (I := I) ut x v) t := by
    have hd := hasDerivAt_mvfderiv_of_contMDiffAt (I := I)
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
      hu'_sm hu'_diff (hut_lap.mdifferentiable (by simp) x) hu'_time v
    have heq : (fun s => mvfderiv (I := I) (u' s) x v) =ᶠ[𝓝 t]
        fun s => mvfderiv (I := I) (u s) x v := by
      filter_upwards [hUo.mem_nhds ht] with s hs
      have hfun : u' s = u s := funext fun y => by simp [u', hs]
      rw [hfun]
    exact hd.congr_of_eventuallyEq heq.symm
  have hg (v w : TangentSpace I x) :
      HasDerivAt (fun r => (S.base.metric r).inner x v w)
        ((-2 : Real) * S.ricciAt t x (fun a : Fin 2 => if a = 0 then v else w)) t := by
    have heq := (hS.equation ⟨t, hU ht⟩ x v w).hasDerivAt (D.regular_mem_nhds (hU ht))
    have hslots_vw : (fun a : Fin 2 => if a = 0 then v else w) = vec2 v w := by
      funext i; fin_cases i <;> rfl
    rw [hslots_vw]
    simpa only [RicciAtFamily.toTensorField_apply, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      SolutionOn.family_metric] using heq
  have hnorm := Geometry.hasDerivAt_normGradSq (I := I) S.base.metric u ut (S.ricciAt t x) hg hdf
  have hbochner := laplacian_gradient_norm_sq_eq (I := I) (S.base.metric t) hut x
  have hcongr_norm : (fun r => (S.base.metric r).inner x
      (gradientFun (I := I) (S.base.metric r) (u r) x)
      (gradientFun (I := I) (S.base.metric r) (u r) x)) =
      fun r => normGradSqFun (I := I) (S.base.metric r) (u r) x := by
    funext r; rw [normGradSqFun_def, gradient_eq_gradFun]
  rw [hcongr_norm] at hnorm
  refine hnorm.congr_deriv ?_
  have hslots : (fun a : Fin 2 => if a = 0 then
      gradientFun (I := I) (S.base.metric t) (u t) x
    else gradientFun (I := I) (S.base.metric t) (u t) x) =
      vec2 (gradientFun (I := I) (S.base.metric t) (u t) x)
        (gradientFun (I := I) (S.base.metric t) (u t) x) := by
    funext i; fin_cases i <;> rfl
  rw [hslots]
  change 2 * metricRicciAt (I := I) (S.base.metric t) x
        (vec2 (gradientFun (I := I) (S.base.metric t) (u t) x)
          (gradientFun (I := I) (S.base.metric t) (u t) x)) +
      2 * (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) ut x)
        (gradientFun (I := I) (S.base.metric t) (u t) x) = _
  have hlap_eq : laplacianAt (I := I) (flowG (I := I) S) t
        (normGradSqFun (I := I) (S.base.metric t) (u t)) x =
      laplacian (metricCov (S.base.metric t)) (S.base.metric t)
        (fun y => (S.base.metric t).inner y
          (gradientFun (S.base.metric t) (u t) y)
          (gradientFun (S.base.metric t) (u t) y)) x := by
    have hfun : normGradSqFun (I := I) (S.base.metric t) (u t) =
        fun y => (S.base.metric t).inner y
          (gradientFun (S.base.metric t) (u t) y)
          (gradientFun (S.base.metric t) (u t) y) := by
      funext y; rw [normGradSqFun_def, gradient_eq_gradFun]
    rw [hfun]; rfl
  have hinner_comm : (S.base.metric t).inner x
      (gradientFun (I := I) (S.base.metric t) ut x)
      (gradientFun (I := I) (S.base.metric t) (u t) x) =
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (u t) x)
        (gradientFun (I := I) (S.base.metric t)
          (fun y => laplacian (metricCov (S.base.metric t)) (S.base.metric t) (u t) y) x) := by
    rw [(S.base.metric t).symm]
    rfl
  rw [hlap_eq, hbochner, hinner_comm]
  ring

omit [SigmaCompactSpace M] in
private lemma normGradSqFun_le_of_closed_boundaryless [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {U : Set Real} (hUo : IsOpen U) (hU : U ⊆ D.regular)
    {u : Real → M → Real}
    (hu_sm : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => u q.1 q.2) (U ×ˢ Set.univ))
    (hu_eq : ∀ t ∈ U, ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    {s₁ s₂ : Real} (hs₁₂ : s₁ ≤ s₂) (hIcc : Set.Icc s₁ s₂ ⊆ U)
    {C : Real} (hinit : ∀ y : M, normGradSqFun (I := I) (S.base.metric s₁) (u s₁) y ≤ C) :
    ∀ t ∈ Set.Icc s₁ s₂, ∀ x : M, normGradSqFun (I := I) (S.base.metric t) (u t) x ≤ C := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  have : T2Space M := inferInstance
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · intro t ht x
    have hteq : t = s₁ := le_antisymm ht.2 ht.1
    subst hteq
    exact hinit x
  let T : Real := s₂ - s₁
  have hT : 0 < T := sub_pos.mpr hlt
  let G_sh : MetricConnectionFamily (I := I) (M := M) Real :=
    { metric := fun r => (flowG (I := I) S).metric (r + s₁)
      connection := fun r => (flowG (I := I) S).connection (r + s₁)
      metricCompatible := fun r => (flowG (I := I) S).metricCompatible (r + s₁) }
  let N_sh : Real → M → Real := fun r x =>
    normGradSqFun (I := I) (S.base.metric (r + s₁)) (u (r + s₁)) x
  let X : Real → (x : M) -> TangentSpace I x := fun _ _ => 0
  have hN_joint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => normGradSqFun (I := I) (S.base.metric p.1) (u p.1) p.2)
      (U ×ˢ Set.univ) := by
    have hgram := fun x₀ i j => hS.smoothMetric.chartGramMatrix_contDiffOn hU x₀ i j
    have hg := gradSq_joint (I := I) S.base.metric hUo hgram u hu_sm
    refine hg.congr ?_
    intro p _
    rw [normGradSqFun_def, gradient_eq_gradFun]
  have hN_sh_cont : ContinuousOn (fun p : Real × M => N_sh p.1 p.2) (spacetimeSlab (M := M) T) := by
    have hmap : Continuous (fun p : Real × M => (p.1 + s₁, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hmaps : Set.MapsTo (fun p : Real × M => (p.1 + s₁, p.2))
        (spacetimeSlab (M := M) T) (U ×ˢ Set.univ) := by
      rintro ⟨r, x⟩ ⟨hr, _⟩
      exact ⟨hIcc ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩, mem_univ x⟩
    exact hN_joint.continuousOn.comp hmap.continuousOn hmaps
  have hN_deriv (r : Real) (hr : r ∈ Set.Icc 0 T) (x : M) :
      HasDerivAt (fun s => N_sh s x)
        (laplacianAt (I := I) G_sh r (N_sh r) x -
          2 * normSq0S (I := I) (G_sh.metric r) x 2
            (hessianSec (I := I) (metricCov (G_sh.metric r))
              (metricCov_smooth (G_sh.metric r)) (u (r + s₁))
              (contMDiff_slice_of_open hUo hu_sm
                (hIcc ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩)) x))
        r := by
    have hrs : r + s₁ ∈ U := hIcc ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
    have hb := bochner_heat_normGradSq_eq_boundaryless S hS hUo hU hu_sm hu_eq hrs x
    have hadd : HasDerivAt (fun s : Real => s + s₁) 1 r := (hasDerivAt_id r).add_const s₁
    have hcomp := hb.comp r hadd
    refine hcomp.congr_deriv ?_
    rw [mul_one]
    change laplacianAt (I := I) (flowG (I := I) S) (r + s₁)
          (normGradSqFun (I := I) (S.base.metric (r + s₁)) (u (r + s₁))) x - _ = _
    simp only [G_sh, N_sh, flowG, laplacianAt, SolutionFamily.connection]
  have hN_slice (r : Real) (hr : r ∈ Set.Icc 0 T) :
      ContMDiff I 𝓘(Real, Real) ∞ (N_sh r) :=
    normGradSqFun_contMDiff (S.base.metric (r + s₁))
      (contMDiff_slice_of_open hUo hu_sm
        (hIcc ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩))
  have hw_cont : ContinuousOn (fun p : Real × M => C - N_sh p.1 p.2)
      (spacetimeSlab (M := M) T) :=
    continuousOn_const.sub hN_sh_cont
  have hw_time (r : Real) (hr : r ∈ Set.Icc 0 T) (x : M) :
      DifferentiableWithinAt Real (fun s => C - N_sh s x) (Set.Icc 0 T) r :=
    ((hN_deriv r hr x).const_sub C).differentiableAt.differentiableWithinAt
  have hw_mdiff (r : Real) (hr : r ∈ Set.Icc 0 T) (x : M) :
      MDifferentiableAt I 𝓘(Real, Real) (fun y => C - N_sh r y) x :=
    mdifferentiableAt_const.sub ((hN_slice r hr).mdifferentiable (by simp) x)
  have hw_grad (r : Real) (hr : r ∈ Set.Icc 0 T) (x : M) :
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G_sh.metric r) (fun z => C - N_sh r z) y) x :=
    gradientFun_mdiffAt (I := I) (G_sh.metric r) (contMDiff_const.sub (hN_slice r hr)) x
  have hinit' (x : M) : N_sh 0 x ≤ C := by
    simpa only [N_sh, zero_add] using hinit x
  have hsub (r : Real) (hr : r ∈ Set.Icc 0 T) (_hrpos : 0 < r) (x : M) :
      parabolicOperatorWithDrift (I := I) G_sh T X N_sh r x ≤ 0 := by
    rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
      heatOperator_eq_laplacianAt,
      (hN_deriv r hr x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT r hr)]
    have hnn := normSq0S_nonneg (I := I) (G_sh.metric r) x 2
      (hessianSec (I := I) (metricCov (G_sh.metric r))
        (metricCov_smooth (G_sh.metric r)) (u (r + s₁))
        (contMDiff_slice_of_open hUo hu_sm
          (hIcc ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩)) x)
    linarith
  have hop_neg (r : Real) (hr : r ∈ Set.Icc 0 T) (x : M) :
      parabolicOperatorWithDrift (I := I) G_sh T X (fun s y => C - N_sh s y) r x =
        -parabolicOperatorWithDrift (I := I) G_sh T X N_sh r x :=
    parabolic_const_sub G_sh T X N_sh C r x (uniqueDiffOn_Icc hT r hr)
      ((hN_deriv r hr x).differentiableAt.differentiableWithinAt)
      (fun y => (hN_slice r hr).mdifferentiable (by simp) y)
      (gradientFun_mdiffAt (I := I) (G_sh.metric r) (hN_slice r hr) x)
  have hmax := scalar_weak_maximum_principle_sub_const_of_parabolic_nonpos
    (I := I) G_sh T X N_sh C hw_cont hw_time hw_mdiff hw_grad hinit' hsub hop_neg
  intro t ht x
  have hmem : t - s₁ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s₁⟩
  simpa only [N_sh, sub_add_cancel] using hmax (t - s₁) hmem x

end BochnerBoundaryless

section BochnerGeneral

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

omit [CompleteSpace E] in
/-- Pullback of `normGradSqFun` along a diffeomorphism equals `normGradSqFun` on the target. -/
theorem normGradSqFun_pullbackCross
    {J : ModelWithCorners Real E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [T2Space N]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(Real, E) ∞ L] [T2Space L]
    (g : SmoothRiemannianMetric J N) (Φ : L ≃ₘ⟮𝓘(Real, E), J⟯ N)
    (f : N → Real) (x : L) (hf : MDifferentiableAt J 𝓘(Real, Real) f (Φ x)) :
    normGradSqFun (I := 𝓘(Real, E))
        (Diffeomorph.pullbackMetricCross (I := 𝓘(Real, E)) (J := J) g Φ)
        (f ∘ (Φ : L → N)) x =
      normGradSqFun (I := J) g f (Φ x) := by
  rw [normGradSqFun_def, normGradSqFun_def, ← gradient_eq_gradFun, ← gradient_eq_gradFun,
    gradientFun_pullbackCross g Φ f x hf, Diffeomorph.pullbackMetricCross_inner]
  have he : mfderiv 𝓘(Real, E) J (Φ : L → N) x =
      (Φ.mfderivToContinuousLinearEquiv (by simp) x :
        TangentSpace 𝓘(Real, E) x →L[Real] TangentSpace J (Φ x)) :=
    (Φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)).symm
  rw [he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

omit [SigmaCompactSpace M] in
/-- **Bochner gradient-norm contraction on interior subintervals (unconditional)**:
If `u` is jointly smooth on an open `U × M` (`U ⊆ D.regular`) and solves `□ u = 0`, then
`sup_M |∇ u(s₂)|²_{g(s₂)} ≤ sup_M |∇ u(s₁)|²_{g(s₁)}` for all `s₁ ≤ s₂` in `U` with
`[s₁, s₂] ⊆ U`. -/
theorem normGradSqFun_le_of_isHeat_open
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {U : Set Real} (hUo : IsOpen U) (hU : U ⊆ D.regular)
    {u : Real → M → Real}
    (hu_sm : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => u q.1 q.2) (U ×ˢ Set.univ))
    (hu_eq : ∀ t ∈ U, ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    {s₁ s₂ : Real} (hs₁₂ : s₁ ≤ s₂) (hIcc : Set.Icc s₁ s₂ ⊆ U)
    {C : Real} (hinit : ∀ y : M, normGradSqFun (I := I) (S.base.metric s₁) (u s₁) y ≤ C) :
    ∀ t ∈ Set.Icc s₁ s₂, ∀ x : M, normGradSqFun (I := I) (S.base.metric t) (u t) x ≤ C := by
  let : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let L := BoundarylessLift I M
  let : IsManifold 𝓘(Real, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let Φ : L ≃ₘ^∞⟮𝓘(Real, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let SL : SolutionOn (I := 𝓘(Real, E)) (M := L) D := S.pullback Φ
  have hSL : IsSolutionOn (I := 𝓘(Real, E)) SL := hS.pullback S Φ
  let uL : Real → L → Real := fun s z => u s (Φ z)
  have huL_sm : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
      (fun q : Real × L => uL q.1 q.2) (U ×ˢ Set.univ) :=
    hu_sm.comp (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have huL_eq (t : Real) (ht : t ∈ U) (z : L) :
      HasDerivAt (fun s => uL s z) (laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t
        (uL t) z) t := by
    have hus := contMDiff_slice_of_open hUo hu_sm ht
    have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z =
        laplacianAt (I := I) (flowG (I := I) S) t (u t) (Φ z) := by
      unfold laplacianAt
      change laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
          (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (u t ∘ Φ) z =
        laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (u t) (Φ z)
      exact laplacian_pullbackCross (S.base.metric t) Φ (hus.contMDiffAt.of_le (by decide))
    rw [hlap]
    exact hu_eq t ht (Φ z)
  have hinitL (z : L) : normGradSqFun (I := 𝓘(Real, E)) (SL.base.metric s₁) (uL s₁) z ≤ C := by
    have hus₁ := contMDiff_slice_of_open hUo hu_sm (hIcc ⟨le_rfl, hs₁₂⟩)
    change normGradSqFun (I := 𝓘(Real, E)) (Diffeomorph.pullbackMetricCross (S.base.metric s₁) Φ)
        (u s₁ ∘ Φ) z ≤ C
    rw [normGradSqFun_pullbackCross (H := H) (S.base.metric s₁) Φ (u s₁) z
      (hus₁.mdifferentiable (by simp) (Φ z))]
    exact hinit (Φ z)
  have hres := normGradSqFun_le_of_closed_boundaryless SL hSL hUo hU huL_sm huL_eq hs₁₂ hIcc hinitL
  intro t ht x
  have hut := contMDiff_slice_of_open hUo hu_sm (hIcc ht)
  have hval := hres t ht (Φ.symm x)
  change normGradSqFun (I := 𝓘(Real, E)) (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ)
      (u t ∘ Φ) (Φ.symm x) ≤ C at hval
  rw [normGradSqFun_pullbackCross (H := H) (S.base.metric t) Φ (u t) (Φ.symm x)
      (hut.mdifferentiable (by simp) _), Φ.apply_symm_apply] at hval
  exact hval

omit [SigmaCompactSpace M] in
/-- **Bochner gradient-norm contraction up to endpoints**:
If `u` solves `IsHeatOn (RealTimeInterval.closed a b hab) (flowG S) u` with `(a, b) ⊆ D.regular`,
and `|∇ u(t, x)|²_{g(t)}` satisfies the endpoint `C¹` continuity premise `hN_cont` on
`[a, b] × M`, then `∀ y, |∇ u(a, y)|²_{g(a)} ≤ C` propagates to `[a, b] × M`. -/
theorem normGradSqFun_le_of_isHeatOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : a ≤ b) (hreg : Set.Ioo a b ⊆ D.regular)
    {u : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) (flowG (I := I) S) u)
    (hN_cont : ContinuousOn
      (fun p : Real × M => normGradSqFun (I := I) (S.base.metric p.1) (u p.1) p.2)
      (Set.Icc a b ×ˢ Set.univ))
    {C : Real} (hinit : ∀ y : M, normGradSqFun (I := I) (S.base.metric a) (u a) y ≤ C) :
    ∀ t ∈ Set.Icc a b, ∀ x : M, normGradSqFun (I := I) (S.base.metric t) (u t) x ≤ C := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht x
    have hteq : t = a := le_antisymm ht.2 ht.1
    subst hteq
    exact hinit x
  have hu_sm : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun q : Real × M => u q.1 q.2) (Set.Ioo a b ×ˢ Set.univ) := hu.jointSmooth
  have hu_eq : ∀ s ∈ Set.Ioo a b, ∀ y : M,
      HasDerivAt (fun r => u r y) (laplacianAt (I := I) (flowG (I := I) S) s (u s) y) s := by
    intro s hs y
    simpa only [zero_mul, add_zero] using hu.equation s hs y
  have hIoo_le : ∀ t ∈ Set.Ioo a b, ∀ x : M,
      normGradSqFun (I := I) (S.base.metric t) (u t) x ≤ C := by
    intro t ht x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let N : Real → M → Real := fun s y => normGradSqFun (I := I) (S.base.metric s) (u s) y
    have hcov : ∀ y : M, ∃ U : Set Real, ∃ V : Set M, IsOpen U ∧ IsOpen V ∧
        a ∈ U ∧ y ∈ V ∧ ∀ s ∈ U, ∀ z ∈ V, s ∈ Set.Icc a b → N s z < C + ε := by
      intro y
      have hcw := hN_cont (a, y) ⟨⟨le_rfl, hlt.le⟩, mem_univ y⟩
      have hNy : N a y < C + ε := lt_of_le_of_lt (hinit y) (lt_add_of_pos_right C hε)
      have hmem : (Set.Icc a b ×ˢ (Set.univ : Set M)) ∩ (fun p : Real × M => N p.1 p.2) ⁻¹'
          Set.Iio (C + ε) ∈ 𝓝[(Set.Icc a b ×ˢ (Set.univ : Set M))] (a, y) :=
        inter_mem self_mem_nhdsWithin (hcw (isOpen_Iio.mem_nhds hNy))
      rw [mem_nhdsWithin] at hmem
      obtain ⟨W, hWo, hayW, hWsub⟩ := hmem
      obtain ⟨U, V, hUo, hVo, haU, hyV, hUV⟩ := isOpen_prod_iff.mp hWo a y hayW
      refine ⟨U, V, hUo, hVo, haU, hyV, fun s hs z hz hsab => ?_⟩
      have hp : (s, z) ∈ W ∩ (Set.Icc a b ×ˢ (Set.univ : Set M)) :=
        ⟨hUV ⟨hs, hz⟩, ⟨hsab, mem_univ z⟩⟩
      exact (hWsub hp).2
    choose Uy Vy hUo hVo haU hyV hbound using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Vy hVo
      (fun y _ => mem_iUnion.mpr ⟨y, hyV y⟩)
    let U₀ : Set Real := ⋂ y ∈ F, Uy y
    have hU₀_open : IsOpen U₀ := isOpen_biInter_finset fun y _ => hUo y
    have haU₀ : a ∈ U₀ := mem_iInter₂.mpr fun y _ => haU y
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀_open a haU₀
    let s₁ : Real := a + min (δ / 2) ((t - a) / 2)
    have hs₁_a : a < s₁ := by
      dsimp [s₁]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht.1))]
    have hs₁_t : s₁ < t := by
      dsimp [s₁]; linarith [min_le_right (δ / 2) ((t - a) / 2), ht.1]
    have hs₁_U₀ : s₁ ∈ U₀ := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht.1))]
      · linarith [min_le_left (δ / 2) ((t - a) / 2), hδ]
    have hinit_s₁ : ∀ y : M, N s₁ y ≤ C + ε := by
      intro y
      obtain ⟨y₀, hy₀F, hy₀V⟩ := mem_iUnion₂.mp (hF (mem_univ y))
      exact (hbound y₀ s₁ (mem_iInter₂.mp hs₁_U₀ y₀ hy₀F) y hy₀V
        ⟨hs₁_a.le, hs₁_t.le.trans ht.2.le⟩).le
    have hIcc_sub : Set.Icc s₁ t ⊆ Set.Ioo a b := fun s hs =>
      ⟨lt_of_lt_of_le hs₁_a hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    exact normGradSqFun_le_of_isHeat_open S hS isOpen_Ioo hreg hu_sm hu_eq hs₁_t.le
      hIcc_sub hinit_s₁ t ⟨hs₁_t.le, le_rfl⟩ x
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · exact hinit x
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · have hcw := hN_cont (t, x) ⟨⟨hta.le, le_rfl⟩, mem_univ x⟩
      have hcurve : Tendsto (fun s : Real => (s, x)) (𝓝[Set.Ioo a t] t)
          (𝓝[(Set.Icc a t ×ˢ (Set.univ : Set M))] (t, x)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨((continuous_id.prodMk continuous_const).tendsto t).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ⟨⟨hs.1.le, hs.2.le⟩, mem_univ x⟩
      have hne : (𝓝[Set.Ioo a t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hta.ne]
        exact ⟨hta.le, le_rfl⟩
      refine le_of_tendsto (hcw.tendsto.comp hcurve) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hIoo_le s hs x
    · exact hIoo_le t ⟨hta, htb⟩ x

omit [CompleteSpace E] [IsManifold I 1 M] [SigmaCompactSpace M] in
/-- On a compact boundaryless connected manifold, a smooth function `u` with `|∇ u|²_g ≤ L²`
is `L`-Lipschitz with respect to `riemannianEDistOf g`. -/
theorem edist_le_mul_riemannianEDistOf_of_normGradSqFun_le [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) {u : M → Real}
    (hu : ContMDiff I 𝓘(Real, Real) ∞ u) {L : ℝ≥0}
    (hgrad : ∀ x : M, normGradSqFun (I := I) g u x ≤ (L : Real) ^ 2) :
    ∀ x y : M, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := by
  let : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let gL := Diffeomorph.pullbackMetricCross (I := 𝓘(Real, E)) (J := I) g Φ
  have hcomp : RiemannianMetricComplete (I := 𝓘(Real, E)) gL :=
    RiemannianMetricComplete.of_compact gL
  have hsqrt (z : BoundarylessLift I M) :
      Real.sqrt (gL.inner z (gradFun (I := 𝓘(Real, E)) gL (u ∘ Φ) z)
        (gradFun (I := 𝓘(Real, E)) gL (u ∘ Φ) z)) ≤ (L : Real) := by
    have h1 : gL.inner z (gradFun (I := 𝓘(Real, E)) gL (u ∘ Φ) z)
          (gradFun (I := 𝓘(Real, E)) gL (u ∘ Φ) z) =
        normGradSqFun (I := I) g u (Φ z) := by
      rw [← normGradSqFun_def]
      exact normGradSqFun_pullbackCross (H := H) g Φ u z (hu.mdifferentiable (by simp) (Φ z))
    rw [h1]
    exact Real.sqrt_le_iff.mpr ⟨L.coe_nonneg, hgrad (Φ z)⟩
  have hedL := DifferentialGeometry.Geometry.lipschitzWith_of_norm_grad_le
    (I := 𝓘(Real, E)) gL hcomp (hu.comp Φ.contMDiff) hsqrt
  have hdist_pull (x y : M) :
      riemannianEDistOf (I := 𝓘(Real, E)) gL (Φ.symm x) (Φ.symm y) ≤
        ENNReal.ofReal 1 * riemannianEDistOf (I := I) g x y := by
    refine edist_le_mul_edist_of_mfderiv_norm_le (I := I) (J := 𝓘(Real, E))
      (g := g) (h := gL) (f := (Φ.symm : M → BoundarylessLift I M))
      Φ.symm.contMDiff zero_le_one (fun z v => ?_) x y
    have hinner : gL.inner (Φ.symm z)
          (mfderiv I 𝓘(Real, E) (Φ.symm : M → BoundarylessLift I M) z v)
          (mfderiv I 𝓘(Real, E) (Φ.symm : M → BoundarylessLift I M) z v) =
        g.inner z v v := by
      have h_eq : ∀ (f : M → M), f = id → ∀ (z' : M) (v' : TangentSpace I z'),
          g.inner (f z') (mfderiv I I f z' v') (mfderiv I I f z' v') = g.inner z' v' v' := by
        rintro f rfl z' v'; simp
      have hcmp :
          mfderiv 𝓘(Real, E) I (Φ : BoundarylessLift I M → M) (Φ.symm z)
            (mfderiv I 𝓘(Real, E) (Φ.symm : M → BoundarylessLift I M) z v) =
          mfderiv I I
            ((Φ : BoundarylessLift I M → M) ∘ (Φ.symm : M → BoundarylessLift I M)) z v := by
        rw [mfderiv_comp z (Φ.contMDiff.mdifferentiableAt (by simp))
          (Φ.symm.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
      rw [Diffeomorph.pullbackMetricCross_inner, hcmp]
      exact h_eq ((Φ : BoundarylessLift I M → M) ∘ (Φ.symm : M → BoundarylessLift I M))
        (by ext q; simp) z v
    rw [hinner, one_mul]
  intro x y
  calc edist (u x) (u y)
      = edist ((u ∘ Φ) (Φ.symm x)) ((u ∘ Φ) (Φ.symm y)) := by
          simp only [Function.comp_apply, Φ.apply_symm_apply]
    _ ≤ (L : ℝ≥0∞) * riemannianEDistOf (I := 𝓘(Real, E)) gL (Φ.symm x) (Φ.symm y) :=
          hedL (Φ.symm x) (Φ.symm y)
    _ ≤ (L : ℝ≥0∞) * (ENNReal.ofReal 1 * riemannianEDistOf (I := I) g x y) :=
          mul_right_mono (hdist_pull x y)
    _ = (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := by
          simp only [ENNReal.ofReal_one, one_mul]

/-- **Preservation of `1`-Lipschitzness under forward heat flow (Bamler Lemma 2.6)**:
If `u` solves `IsHeatOn (RealTimeInterval.closed a b hab) (flowG S) u` with `(a, b) ⊆ D.regular`,
continuous `|∇ u|²_{g(t)}` on `[a, b] × M`, and `|∇ u(a)|²_{g(a)} ≤ 1`, then `u t` is
`1`-Lipschitz with respect to `g(t)` for every `t ∈ [a, b]`. -/
theorem lipschitzWith_of_isHeatOn [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : a ≤ b) (hreg : Set.Ioo a b ⊆ D.regular)
    {u : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) (flowG (I := I) S) u)
    (hN_cont : ContinuousOn
      (fun p : Real × M => normGradSqFun (I := I) (S.base.metric p.1) (u p.1) p.2)
      (Set.Icc a b ×ˢ Set.univ))
    (hinit : ∀ y : M, normGradSqFun (I := I) (S.base.metric a) (u a) y ≤ 1)
    {t : Real} (ht : t ∈ Set.Icc a b) :
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
    LipschitzWith 1 (u t) := by
  have hgrad := normGradSqFun_le_of_isHeatOn S hS hab hreg hu hN_cont hinit t ht
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  refine LipschitzWith.of_edist_le fun x y => ?_
  have hgrad' (z : M) :
      normGradSqFun (I := I) (S.base.metric t) (u t) z ≤ ((1 : ℝ≥0) : Real) ^ 2 := by
    simpa only [NNReal.coe_one, one_pow] using hgrad z
  have hed := edist_le_mul_riemannianEDistOf_of_normGradSqFun_le (S.base.metric t)
    (hu.sliceSmooth t ht) hgrad' x y
  simpa only [ENNReal.coe_one, one_mul, inducedMetricSpace_edist] using hed

end BochnerGeneral

/-! ## Section 3: Smooth `1`-Lipschitz Approximation, Pairing, and Part 1 -/

section SmoothApproxBoundaryless

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [I.Boundaryless]

private lemma exists_contMDiff_oneLipschitz_approx_boundaryless
    [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (f : @BoundedOneLipschitz M (inducedMetricSpace (I := I) g).toPseudoMetricSpace)
    {ε : Real} (hε : 0 < ε) :
    ∃ F : M → Real, ContMDiff I 𝓘(Real, Real) ∞ F ∧
      (∀ x : M, |F x - f x| ≤ ε) ∧
      (∀ x : M, normGradSqFun (I := I) g F x ≤ 1) := by
  let : T3Space M := inferInstance
  let : MetricSpace M := inducedMetricSpace (I := I) g
  obtain ⟨Cf, hCf0, hCf⟩ := f.bound
  let η : Real := min (1 / 2 : Real) ((ε / 2) / (Cf + ε / 2 + 1))
  have hηpos : 0 < η := lt_min (by norm_num) (div_pos (half_pos hε) (by linarith))
  have hη_bound : η / (1 + η) * (Cf + ε / 2) ≤ ε / 2 := by
    have h1 : η ≤ (ε / 2) / (Cf + ε / 2 + 1) := min_le_right _ _
    have hden : 0 < Cf + ε / 2 + 1 := by linarith
    have h2 : η * (Cf + ε / 2 + 1) ≤ ε / 2 := (le_div_iff₀ hden).mp h1
    have h3 : η * (Cf + ε / 2) ≤ (ε / 2) * (1 + η) := by
      have h4 : η * (Cf + ε / 2) ≤ η * (Cf + ε / 2 + 1) := by nlinarith
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact h3
  let K : ℝ≥0 := ⟨Real.sqrt (1 + η / 2), Real.sqrt_nonneg _⟩
  have hK_gt : (1 : Real) < (K : Real) := by
    change 1 < Real.sqrt (1 + η / 2)
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hK_sq : (K : Real) ^ 2 = 1 + η / 2 := Real.sq_sqrt (by linarith)
  let N : Real := 2 / η + 1
  have hN_pos : 0 < N := by positivity
  have hN_inv : 1 / N ≤ η / 2 := by
    rw [div_le_iff₀ hN_pos]
    have hne : η ≠ 0 := hηpos.ne'
    calc (1 : Real) = (2 / η) * (η / 2) := by field_simp
      _ ≤ (2 / η + 1) * (η / 2) := by nlinarith
      _ = η / 2 * N := by dsimp [N]; ring
  let Nnn : ℝ≥0 := ⟨N, hN_pos.le⟩
  let L : Real := N * (K : Real) ^ 2
  have hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ δ : Real, 0 < δ → ∃ u : M → Real,
        ContMDiffOn I 𝓘(Real, Real) ∞ u U ∧
        (∀ y ∈ U, |u y - N * f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (g.inner y v v) := by
    intro p
    obtain ⟨U₀, hp₀, hsrc, hdist⟩ := exists_open_riemannianEDistOf_comparison g p hK_gt
    have hforward := eventually_norm_mfderiv_metricChartEuclideanEquiv_extChartAt_le g p hK_gt
    obtain ⟨V, hV, hopenV, hpV⟩ := mem_nhds_iff.mp hforward
    let U : Set M := (U₀ : Set M) ∩ V
    have hUo : IsOpen U := U₀.isOpen.inter hopenV
    let A := metricChartEuclideanEquiv g p
    let φ := extChartAt I p
    let Φ : M → EuclideanSpace Real (Fin (Module.finrank Real E)) := fun x => A (φ x)
    let Ψ : EuclideanSpace Real (Fin (Module.finrank Real E)) → M := fun z => φ.symm (A.symm z)
    have hinv (x : M) (hx : x ∈ U) : Ψ (Φ x) = x := by
      dsimp only [Ψ, Φ]
      rw [A.symm_apply_apply]
      exact φ.left_inv (by simpa only [φ, extChartAt_source] using hsrc hx.1)
    have hΦsmooth : ContMDiffOn I 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))) ∞
        Φ U :=
      A.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.mono (fun _ hx => hsrc hx.1))
    have hlip : LipschitzOnWith (Nnn * K) ((fun x => N * f x) ∘ Ψ) (Φ '' U) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, hinv x hx, hinv y hy]
      have hflip : edist (f x) (f y) ≤ riemannianEDistOf (I := I) g x y := by
        let : MetricSpace M := inducedMetricSpace (I := I) g
        simpa only [ENNReal.coe_one, one_mul, inducedMetricSpace_edist] using
          f.lipschitz.edist_le_mul x y
      have hNf : edist (N * f x) (N * f y) ≤ (Nnn : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := by
        rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hN_pos.le,
          ENNReal.ofReal_mul hN_pos.le]
        have hcoe : ENNReal.ofReal N = (Nnn : ℝ≥0∞) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hN_pos.le]; rfl
        rw [hcoe]
        gcongr
        simpa only [edist_dist, Real.dist_eq] using hflip
      calc edist (N * f x) (N * f y)
          ≤ (Nnn : ℝ≥0∞) * riemannianEDistOf (I := I) g x y := hNf
        _ ≤ (Nnn : ℝ≥0∞) * ((K : ℝ≥0∞) * edist (Φ x) (Φ y)) := by
            gcongr
            rw [edist_metricChartEuclideanEquiv]
            simpa only [ENNReal.ofReal_coe_nnreal] using (hdist x hx.1 y hy.1).2
        _ = ((Nnn * K : ℝ≥0) : ℝ≥0∞) * edist (Φ x) (Φ y) := by
            simp only [ENNReal.coe_mul]; ring
    refine ⟨U, hUo, ⟨hp₀, hpV⟩, ?_⟩
    intro δ hδ
    obtain ⟨q, hq, hqLip, hqapprox⟩ := hlip.exists_contDiff_lipschitz_approx hδ
    refine ⟨q ∘ Φ, hq.contMDiff.comp_contMDiffOn hΦsmooth, ?_, ?_⟩
    · intro x hx
      have h := hqapprox (Φ x) ⟨x, hx, rfl⟩
      simpa only [Function.comp_apply, hinv x hx, Real.dist_eq] using h.le
    · intro x hx v
      have hPhiDiff := (hΦsmooth x hx).contMDiffAt (hUo.mem_nhds hx)
      rw [mvfderiv_comp_apply x
        (hq.contMDiff.mdifferentiableAt (by simp)) (hPhiDiff.mdifferentiableAt (by simp))]
      have hbound : |mvfderiv (I := 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))))
          q (Φ x) (mfderiv I 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))) Φ x v)| ≤
          ((Nnn * K : ℝ≥0) : Real) *
            ‖mfderiv I 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))) Φ x v‖ := by
        unfold mvfderiv
        rw [mfderiv_eq_fderiv]
        change |fderiv Real q (Φ x) _| ≤ _
        calc |fderiv Real q (Φ x) _|
            ≤ ‖fderiv Real q (Φ x)‖ *
                ‖mfderiv I 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))) Φ x v‖ :=
              (fderiv Real q (Φ x)).le_opNorm _
          _ ≤ ((Nnn * K : ℝ≥0) : Real) * _ :=
              mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz Real hqLip) (norm_nonneg _)
      have hfwd := (hV hx.2).2 v
      change ‖mfderiv I 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))) Φ x v‖ ≤
        (K : Real) * Real.sqrt (g.inner x v v) at hfwd
      have hL_eq : ((Nnn * K : ℝ≥0) : Real) * (K : Real) = L := by
        change (N * (K : Real)) * (K : Real) = N * (K : Real) ^ 2
        ring
      calc |mvfderiv (I := 𝓘(Real, EuclideanSpace Real (Fin (Module.finrank Real E))))
            q (Φ x) _|
          ≤ ((Nnn * K : ℝ≥0) : Real) * ((K : Real) * Real.sqrt (g.inner x v v)) :=
            hbound.trans (mul_le_mul_of_nonneg_left hfwd (Nnn * K).coe_nonneg)
        _ = L * Real.sqrt (g.inner x v v) := by rw [← mul_assoc, hL_eq]
  obtain ⟨F_N, hF_N, hF_N_approx, hF_N_deriv⟩ :=
    exists_contMDiff_approx_with_mvfderiv_bound_of_local g (fun x => N * f x) L hlocal
      (mul_pos hN_pos (half_pos hε))
  let F : M → Real := fun x => (N * (1 + η))⁻¹ * F_N x
  refine ⟨F, contMDiff_const.mul hF_N, ?_, ?_⟩
  · intro x
    let F₁ : M → Real := fun y => N⁻¹ * F_N y
    have h1 : |F₁ x - f x| ≤ ε / 2 := by
      have heq : F₁ x - f x = N⁻¹ * (F_N x - N * f x) := by
        dsimp [F₁]
        have hN0 : N ≠ 0 := hN_pos.ne'
        field_simp
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      calc N⁻¹ * |F_N x - N * f x|
          ≤ N⁻¹ * (N * (ε / 2)) :=
            mul_le_mul_of_nonneg_left (hF_N_approx x) (inv_nonneg.mpr hN_pos.le)
        _ = ε / 2 := by field_simp [hN_pos.ne']
    have hF₁_bound : |F₁ x| ≤ Cf + ε / 2 := by
      calc |F₁ x| = |(F₁ x - f x) + f x| := by ring_nf
        _ ≤ |F₁ x - f x| + |f x| := abs_add_le _ _
        _ ≤ ε / 2 + Cf := add_le_add h1 (hCf x)
        _ = Cf + ε / 2 := by ring
    have h2 : |F x - F₁ x| ≤ ε / 2 := by
      have hden0 : 1 + η ≠ 0 := by linarith
      have heq : F x - F₁ x = -(η / (1 + η)) * F₁ x := by
        dsimp [F, F₁]
        have hN0 : N ≠ 0 := hN_pos.ne'
        field_simp
        ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hηpos.le (by linarith))]
      exact (mul_le_mul_of_nonneg_left hF₁_bound (div_nonneg hηpos.le (by linarith))).trans hη_bound
    calc |F x - f x| = |(F x - F₁ x) + (F₁ x - f x)| := by ring_nf
      _ ≤ |F x - F₁ x| + |F₁ x - f x| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
      _ = ε := add_halves ε
  · intro x
    have hL1 : L + 1 ≤ N * (1 + η) := by
      have h1 : 1 ≤ (η / 2) * N := (div_le_iff₀ hN_pos).mp hN_inv
      dsimp [L]
      rw [hK_sq]
      linarith
    have hderiv_le : ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ Real.sqrt (g.inner x v v) := by
      intro v
      have hsmul : mvfderiv I F x v = (N * (1 + η))⁻¹ * mvfderiv I F_N x v := by
        have hF_eq : F = (N * (1 + η))⁻¹ • F_N := rfl
        rw [hF_eq, mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv]
        have hmf := ((hF_N x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul
          (N * (1 + η))⁻¹
        rw [hmf.mfderiv]
        change NormedSpace.fromTangentSpace _
            ((N * (1 + η))⁻¹ • mfderiv I 𝓘(Real, Real) F_N x v) =
          (N * (1 + η))⁻¹ * NormedSpace.fromTangentSpace (F_N x)
            (mfderiv I 𝓘(Real, Real) F_N x v)
        rw [map_smul, smul_eq_mul]
      rw [hsmul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ N * (1 + η)))]
      calc (N * (1 + η))⁻¹ * |mvfderiv I F_N x v|
          ≤ (N * (1 + η))⁻¹ * ((L + 1) * Real.sqrt (g.inner x v v)) :=
            mul_le_mul_of_nonneg_left (hF_N_deriv x v) (by positivity)
        _ ≤ (N * (1 + η))⁻¹ * ((N * (1 + η)) * Real.sqrt (g.inner x v v)) := by
            gcongr
        _ = Real.sqrt (g.inner x v v) := by
            have hpos : N * (1 + η) ≠ 0 := by positivity
            field_simp
    let v := gradientFun (I := I) g F x
    have hv := hderiv_le v
    have hval : mvfderiv I F x v = normGradSqFun (I := I) g F x := by
      rw [mvfderiv_real_eq_mfderiv]
      have hinner : g.inner x (gradFun (I := I) g F x) v = mfderiv I 𝓘(Real, Real) F x v :=
        inner_gradFun (I := I) g F x v
      change (mfderiv I 𝓘(Real, Real) F x v : Real) = _
      rw [← hinner]
      rfl
    rw [hval, abs_of_nonneg (normGradSqFun_nonneg (I := I) g F x)] at hv
    have hsqrt : Real.sqrt (g.inner x v v) = Real.sqrt (normGradSqFun (I := I) g F x) := rfl
    rw [hsqrt] at hv
    by_cases h0 : normGradSqFun (I := I) g F x = 0
    · linarith
    · have hpos : 0 < Real.sqrt (normGradSqFun (I := I) g F x) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (normGradSqFun_nonneg g F x) (Ne.symm h0))
      have hsq : normGradSqFun (I := I) g F x =
          Real.sqrt (normGradSqFun (I := I) g F x) *
            Real.sqrt (normGradSqFun (I := I) g F x) :=
        (Real.mul_self_sqrt (normGradSqFun_nonneg g F x)).symm
      nlinarith

end SmoothApproxBoundaryless

section Part1Reductions

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M]

local instance instMeasurableSpaceBamLem27Part1 : MeasurableSpace M := borel M
local instance instBorelSpaceBamLem27Part1 : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- **Smooth `1`-Lipschitz approximation on a closed connected Riemannian manifold**:
Any bounded `1`-Lipschitz function `f` for `inducedMetricSpace g` can be uniformly approximated
within `ε > 0` by a smooth function `F ∈ C^∞(M)` with `|∇ F|²_g ≤ 1` everywhere. -/
theorem exists_contMDiff_oneLipschitz_approx [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (f : @BoundedOneLipschitz M (inducedMetricSpace (I := I) g).toPseudoMetricSpace)
    {ε : Real} (hε : 0 < ε) :
    ∃ F : M → Real, ContMDiff I 𝓘(Real, Real) ∞ F ∧
      (∀ x : M, |F x - f x| ≤ ε) ∧
      (∀ x : M, normGradSqFun (I := I) g F x ≤ 1) := by
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let gL := Diffeomorph.pullbackMetricCross (I := 𝓘(Real, E)) (J := I) g Φ
  let : MetricSpace (BoundarylessLift I M) := inducedMetricSpace (I := 𝓘(Real, E)) gL
  have hlipL : LipschitzWith 1 (f ∘ Φ) := by
    refine LipschitzWith.of_edist_le fun x y => ?_
    have hfl : edist (f (Φ x)) (f (Φ y)) ≤ riemannianEDistOf (I := I) g (Φ x) (Φ y) := by
      let : MetricSpace M := inducedMetricSpace (I := I) g
      simpa only [ENNReal.coe_one, one_mul, inducedMetricSpace_edist] using
        f.lipschitz.edist_le_mul (Φ x) (Φ y)
    have hdist : riemannianEDistOf (I := I) g (Φ x) (Φ y) ≤
        ENNReal.ofReal 1 * riemannianEDistOf (I := 𝓘(Real, E)) gL x y := by
      refine edist_le_mul_edist_of_mfderiv_norm_le (I := 𝓘(Real, E)) (J := I)
        (g := gL) (h := g) (f := (Φ : BoundarylessLift I M → M))
        Φ.contMDiff zero_le_one (fun z v => ?_) x y
      rw [Diffeomorph.pullbackMetricCross_inner, one_mul]
    have h_calc : edist ((f ∘ Φ) x) ((f ∘ Φ) y) ≤ edist x y :=
      calc edist ((f ∘ Φ) x) ((f ∘ Φ) y)
          ≤ riemannianEDistOf (I := I) g (Φ x) (Φ y) := hfl
        _ ≤ ENNReal.ofReal 1 * riemannianEDistOf (I := 𝓘(Real, E)) gL x y := hdist
        _ = edist x y := by
            simp only [ENNReal.ofReal_one, one_mul, inducedMetricSpace_edist]
    simpa only [ENNReal.coe_one, one_mul] using h_calc
  let fL : BoundedOneLipschitz (BoundarylessLift I M) :=
    { toFun := f ∘ Φ
      lipschitz := hlipL
      bound := by
        let : MetricSpace M := inducedMetricSpace (I := I) g
        obtain ⟨C, hC0, hC⟩ := f.bound
        exact ⟨C, hC0, fun x => hC (Φ x)⟩ }
  obtain ⟨FL, hFL, hFL_approx, hFL_grad⟩ :=
    exists_contMDiff_oneLipschitz_approx_boundaryless gL fL hε
  refine ⟨FL ∘ Φ.symm, hFL.comp Φ.symm.contMDiff, ?_, ?_⟩
  · intro x
    have h1 := hFL_approx (Φ.symm x)
    change |FL (Φ.symm x) - f (Φ (Φ.symm x))| ≤ ε at h1
    rwa [Φ.apply_symm_apply] at h1
  · intro x
    have hF_md : ContMDiff I 𝓘(Real, Real) ∞ (FL ∘ Φ.symm) := hFL.comp Φ.symm.contMDiff
    have h1 := normGradSqFun_pullbackCross (H := H) g Φ (FL ∘ Φ.symm) (Φ.symm x)
      (hF_md.mdifferentiable (by simp) _)
    have hcomp_eq : (FL ∘ Φ.symm) ∘ (Φ : BoundarylessLift I M → M) = FL := by
      ext z; simp
    rw [hcomp_eq, Φ.apply_symm_apply] at h1
    rw [← h1]
    exact hFL_grad (Φ.symm x)

/-- **Forward-heat / conjugate-heat pairing identity (`d/dt ∫ u(t) v(t) dg_t = 0`)**:
If `u` solves `IsHeatOn (RealTimeInterval.closed a b hab) (flowG S) u` and `v` satisfies
`IsConjHeatDensityOn S J v` with `[a, b] ⊆ J` and `(a, b) ⊆ D.regular`, then
`∫ x, u b x * v b x ∂dg_b = ∫ x, u a x * v a x ∂dg_a`. -/
theorem integral_mul_eq_of_heat_conjHeat
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : a ≤ b) (hcar : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular)
    {u : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) (flowG (I := I) S) u)
    {J : Set ℝ} {v : ℝ → M → ℝ} (hv : IsConjHeatDensityOn (I := I) S J v)
    (hJ : Set.Icc a b ⊆ J) :
    ∫ x, u b x * v b x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b) =
      ∫ x, u a x * v a x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  let Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(Real, E), I⟯ M :=
    BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : MeasurableSpace (BoundarylessLift I M) := borel (BoundarylessLift I M)
  let : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩
  let SL := S.pullback Φ
  have hSL : IsSolutionOn (I := 𝓘(Real, E)) SL := hS.pullback S Φ
  let uL : Real → BoundarylessLift I M → Real := fun t z => u t (Φ z)
  let vL : Real → BoundarylessLift I M → Real := fun t z => v t (Φ z)
  let F : Real → Real := fun t =>
    ∫ z, uL t z * vL t z
      ∂riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M) (SL.base.metric t)
  have hF_eq (t : Real) (ht : t ∈ Set.Icc a b) :
      F t = ∫ x, u t x * v t x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by
    have hmeas : riemannianVolumeMeasure (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
          (SL.base.metric t) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
      riemannianVolumeMeasure_pullback_cross (S.base.metric t) Φ
    have hcont : Continuous (fun z : BoundarylessLift I M => uL t z * vL t z) :=
      (((hu.sliceSmooth t ht).continuous).comp Φ.continuous).mul
        (((hv.contMDiff t (hJ ht)).continuous).comp Φ.continuous)
    dsimp only [F]
    rw [hmeas, integral_map Φ.symm.continuous.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [uL, vL, Φ.apply_symm_apply]
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hg : ∀ (x₀ : BoundarylessLift I M) (i j : Fin (Module.finrank Real E)),
        ContinuousOn
          (fun p : Real × BoundarylessLift I M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(Real, E))
              (SL.family.metric p.1) x₀ p.2 i j)
          (Set.Icc a b ×ˢ (trivializationAt E (TangentSpace 𝓘(Real, E)) x₀).baseSet) :=
      fun x₀ i j => (hSL.smoothMetric.metricTensor_cont.mono hcar).continuousOn_chartGram x₀ i j
    have huL_cont : ContinuousOn (fun p : Real × BoundarylessLift I M => uL p.1 p.2)
        (Set.Icc a b ×ˢ Set.univ) :=
      hu.jointCont.comp (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvL_cont : ContinuousOn (fun p : Real × BoundarylessLift I M => vL p.1 p.2)
        (Set.Icc a b ×ˢ Set.univ) :=
      (hv.jointSmooth.continuousOn.mono (Set.prod_mono hJ Set.Subset.rfl)).comp
        (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hc := integral_family_cont (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
      (g := SL.family.metric) (f := fun t z => uL t z * vL t z) isCompact_Icc hg
      (huL_cont.mul hvL_cont)
    refine hc.congr fun t _ => ?_
    simp [F, riemannianMeasureFamily_def, SolutionOn.family_metric]
  have hF_deriv (t : Real) (ht : t ∈ Set.Ioo a b) : HasDerivAt F 0 t := by
    have hIoo_J : Set.Ioo a b ⊆ J := fun s hs => hJ ⟨hs.1.le, hs.2.le⟩
    have hgram : ∀ (x₀ : BoundarylessLift I M) (i j : Fin (Module.finrank Real E)),
        ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
          (fun p : Real × BoundarylessLift I M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := 𝓘(Real, E))
              (SL.family.metric p.1) x₀ p.2 i j)
          (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace 𝓘(Real, E)) x₀).baseSet) :=
      fun x₀ i j => hSL.smoothMetric.chartGramMatrix_contDiffOn hreg x₀ i j
    have huL_sm : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
        (fun p : Real × BoundarylessLift I M => uL p.1 p.2) (Set.Ioo a b ×ˢ Set.univ) :=
      hu.jointSmooth.comp
        (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvL_sm : ContMDiffOn (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, Real) ∞
        (fun p : Real × BoundarylessLift I M => vL p.1 p.2) (Set.Ioo a b ×ˢ Set.univ) :=
      (hv.jointSmooth.mono (Set.prod_mono hIoo_J Set.Subset.rfl)).comp
        (contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)).contMDiffOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hvar := first_var_joint (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
      (g_fam := SL.family.metric) (f := fun s z => uL s z * vL s z)
      (U := Set.Ioo a b) (t := t) isOpen_Ioo ht hgram (huL_sm.mul hvL_sm)
    have huL_slice : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ (uL t) :=
      (hu.sliceSmooth t ⟨ht.1.le, ht.2.le⟩).comp Φ.contMDiff
    have hvL_slice : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞ (vL t) :=
      (hv.contMDiff t (hIoo_J ht)).comp Φ.contMDiff
    have hgreen := integral_smul_laplacian_sub_eq_zero_family
      (I := 𝓘(Real, E)) (M := BoundarylessLift I M) SL.family.metric hvL_slice huL_slice t
    let uM : C^∞⟮𝓘(Real, E), BoundarylessLift I M; 𝓘(Real, Real), Real⟯ := ⟨uL t, huL_slice⟩
    let vM : C^∞⟮𝓘(Real, E), BoundarylessLift I M; 𝓘(Real, Real), Real⟯ := ⟨vL t, hvL_slice⟩
    have hlap_u (z : BoundarylessLift I M) :
        laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z =
          ΔG (I := 𝓘(Real, E)) (SL.family.metric t) uM z :=
      laplacianAt_eq_delta (flowG (I := 𝓘(Real, E)) SL) t huL_slice rfl z
    have hlap_v (z : BoundarylessLift I M) :
        laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z =
          ΔG (I := 𝓘(Real, E)) (SL.family.metric t) vM z :=
      laplacianAt_eq_delta (flowG (I := 𝓘(Real, E)) SL) t hvL_slice rfl z
    have htrace (z : BoundarylessLift I M) :
        traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z = -2 * SL.scalar t z := by
      have hpde (y : BoundarylessLift I M) (w₁ w₂ : TangentSpace 𝓘(Real, E) y) :
          HasDerivAt (fun s => (SL.family.metric s).inner y w₁ w₂)
            (-2 * ricciTensor (I := 𝓘(Real, E)) (SL.family.metric t) y w₁ w₂) t := by
        have heq := (hSL.equation ⟨t, hreg ht⟩ y w₁ w₂).hasDerivAt
          (D.regular_mem_nhds (hreg ht))
        refine heq.congr_deriv ?_
        simp only [RicciAtFamily.toTensorField_apply, SolutionOn.ricciAt, SolutionFamily.ricciAt,
          SolutionOn.family_metric]
        rw [metricRicciAt_apply_eq_ricciTensor]
      have htr := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow SL.family.metric hpde z
      simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family_metric] using htr
    have huL_eq (z : BoundarylessLift I M) :
        HasDerivAt (fun s => uL s z)
          (laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z) t := by
      have heq := hu.equation t ht (Φ z)
      simp only [zero_mul, add_zero] at heq
      have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (uL t) z =
          laplacianAt (I := I) (flowG (I := I) S) t (u t) (Φ z) := by
        unfold laplacianAt
        change
          laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
            (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (u t ∘ Φ) z =
          laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (u t) (Φ z)
        exact laplacian_pullbackCross (S.base.metric t) Φ
          ((hu.sliceSmooth t ⟨ht.1.le, ht.2.le⟩).contMDiffAt.of_le (by decide))
      rw [hlap]
      exact heq
    have hvL_eq (z : BoundarylessLift I M) :
        HasDerivAt (fun s => vL s z)
          (-laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z +
            SL.scalar t z * vL t z) t := by
      have heq := (hv.equation t (hIoo_J ht) (Φ z)).hasDerivAt
        (mem_nhds_iff.mpr ⟨Set.Ioo a b, hIoo_J, isOpen_Ioo, ht⟩)
      have hlap : laplacianAt (I := 𝓘(Real, E)) (flowG (I := 𝓘(Real, E)) SL) t (vL t) z =
          laplacianAt (I := I) (flowG (I := I) S) t (v t) (Φ z) := by
        unfold laplacianAt
        change
          laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
            (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (v t ∘ Φ) z =
          laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (v t) (Φ z)
        exact laplacian_pullbackCross (S.base.metric t) Φ
          ((hv.contMDiff t (hIoo_J ht)).contMDiffAt.of_le (by decide))
      have hsc : SL.scalar t z = S.scalar t (Φ z) := SolutionOn.pullback_scalar S Φ t z
      rw [hlap, hsc]
      exact heq
    have hzero :
        (∫ z, (deriv (fun s : Real => uL s z * vL s z) t +
            (1 / 2 : Real) * traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z *
              (uL t z * vL t z))
          ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
            SL.family.metric t) = 0 := by
      calc (∫ z, (deriv (fun s : Real => uL s z * vL s z) t +
              (1 / 2 : Real) * traceTimeDerivMetric (I := 𝓘(Real, E)) SL.family.metric t z *
                (uL t z * vL t z))
            ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
              SL.family.metric t)
          = ∫ z, (vL t z * ΔG (I := 𝓘(Real, E)) (SL.family.metric t) uM z -
              uL t z * ΔG (I := 𝓘(Real, E)) (SL.family.metric t) vM z)
            ∂riemannianMeasureFamily (I := 𝓘(Real, E)) (M := BoundarylessLift I M)
              SL.family.metric t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            have hmul := ((huL_eq z).mul (hvL_eq z)).deriv
            change deriv (fun s : Real => uL s z * vL s z) t = _ at hmul
            rw [hmul, htrace z, hlap_u z, hlap_v z]
            ring
        _ = 0 := hgreen
    have hres := hvar.congr_deriv hzero
    simpa only [F, riemannianMeasureFamily_def, SolutionOn.family_metric] using hres
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst (t : Real) (ht : t ∈ Set.Ioo a b) : F t = F m :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hF_deriv s hs).deriv) ht hm
  have hlim_a : Tendsto F (𝓝[Set.Ioo a b] a) (𝓝 (F a)) :=
    (hF_cont a ⟨le_rfl, hlt.le⟩).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  have hlim_b : Tendsto F (𝓝[Set.Ioo a b] b) (𝓝 (F b)) :=
    (hF_cont b ⟨hlt.le, le_rfl⟩).mono_left (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
  have hne_a : (𝓝[Set.Ioo a b] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
  have hne_b : (𝓝[Set.Ioo a b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  have hFa : F a = F m := tendsto_nhds_unique hlim_a
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hconst t ht).symm))
  have hFb : F b = F m := tendsto_nhds_unique hlim_b
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hconst t ht).symm))
  rw [← hF_eq a ⟨le_rfl, hlt.le⟩, ← hF_eq b ⟨hlt.le, le_rfl⟩, hFb, hFa]

/-- Smooth forward-heat existence together with endpoint `C¹` gradient regularity on compact
regular subintervals `[a, b] ⊆ D.regular`: for any smooth initial data `u₀ ∈ C^∞(M)`, there
exists a solution `u` of `IsHeatOn` on `[a, b]` with `u(a) = u₀` AND jointly continuous
`|∇ u|²_{g(t)}` on `[a, b] × M`. -/
def ForwardHeatSmoothExistsStatement : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (a b : ℝ) (hab : a ≤ b), Set.Icc a b ⊆ D.regular →
  ∀ (u₀ : M → ℝ), ContMDiff I 𝓘(Real, Real) ∞ u₀ →
    ∃ u : ℝ → M → ℝ,
      IsHeatOn (RealTimeInterval.closed a b hab) (flowG (I := I) S) u ∧
      u a = u₀ ∧
      ContinuousOn
        (fun p : ℝ × M => normGradSqFun (I := I) (S.base.metric p.1) (u p.1) p.2)
        (Set.Icc a b ×ˢ Set.univ)

omit [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M] in
/-- Uniform convergence at a time `s₀ ∈ [a, b]` of a continuous function on `[a, b] × M` over
a compact space `M`. -/
private lemma eventually_abs_sub_lt_of_continuousOn_Icc_mem
    {a b s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc a b) {f : ℝ → M → ℝ}
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[Set.Icc a b] s₀, ∀ y : M, |f s y - f s₀ y| < η := by
  have hcov : ∀ y : M, ∃ r > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      ∀ s ∈ Set.Icc a b, |s - s₀| < r → ∀ z ∈ U, |f s z - f s₀ z| < η := by
    intro y
    have hcont :
        ContinuousWithinAt (fun p : ℝ × M => f p.1 p.2) (Set.Icc a b ×ˢ Set.univ) (s₀, y) :=
      hf (s₀, y) ⟨hs₀, Set.mem_univ y⟩
    have hnhds : ∀ᶠ p in 𝓝[Set.Icc a b ×ˢ Set.univ] (s₀, y), |f p.1 p.2 - f s₀ y| < η / 2 :=
      hcont.tendsto (Metric.ball_mem_nhds _ (half_pos hη))
    rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr (Eventually.of_forall fun _ => rfl)] at hnhds
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds with ⟨W, hW_nhds, hW_sub⟩
    rcases mem_nhds_prod_iff.mp hW_nhds with ⟨T, hT, U, hU, hTU⟩
    rcases Metric.mem_nhds_iff.mp hT with ⟨r, hr, hrT⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hyV⟩
    refine ⟨r, hr, V, hV_open, hyV, fun s hs hsr z hz => ?_⟩
    have hm1 : (s, z) ∈ W ∩ (Set.Icc a b ×ˢ Set.univ) :=
      ⟨hTU (Set.mk_mem_prod (hrT (by simpa [Real.dist_eq] using hsr)) (hVU hz)),
        ⟨hs, Set.mem_univ z⟩⟩
    have hm2 : (s₀, z) ∈ W ∩ (Set.Icc a b ×ˢ Set.univ) :=
      ⟨hTU (Set.mk_mem_prod (hrT (by simp [hr])) (hVU hz)), ⟨hs₀, Set.mem_univ z⟩⟩
    have h1 : |f s z - f s₀ y| < η / 2 := hW_sub hm1
    have h2 : |f s₀ z - f s₀ y| < η / 2 := hW_sub hm2
    calc |f s z - f s₀ z| ≤ |f s z - f s₀ y| + |f s₀ z - f s₀ y| := by
          rw [abs_sub_comm (f s₀ z) (f s₀ y)]; exact abs_sub_le (f s z) (f s₀ y) (f s₀ z)
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  choose r hr U hU_open hyU hU_bd using hcov
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hU_open (fun y _ => Set.mem_iUnion.mpr ⟨y, hyU y⟩)
  by_cases hne : t.Nonempty
  · let r₀ : ℝ := t.inf' hne r
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hne).mpr fun y _ => hr y
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hr₀)] with s hs hsb y
    have hy_mem : y ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hy_mem
    rcases hy_mem with ⟨i, hi, hyi⟩
    have hsr : |s - s₀| < r i :=
      lt_of_lt_of_le (by simpa [Real.dist_eq] using hsb) (Finset.inf'_le r hi)
    exact hU_bd i s hs hsr y hyi
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards with s y
    exfalso
    have hy_mem : y ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ y)
    simp [hne] at hy_mem

omit [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- Signed volume-comparison bound for `|∫ g * v dg - ∫ g * v dh|` when `|g| ≤ B`, `0 ≤ v`,
`∫ v dh = 1`, and `g, h` are `Q`-bi-Lipschitz in inner product. -/
private lemma abs_integral_mul_sub_le_of_inner_le
    (g h : SmoothRiemannianMetric I M) {Q : ℝ} (hQ : 1 ≤ Q)
    (hgh : ∀ (x : M) (w : TangentSpace I x), g.inner x w w ≤ Q * h.inner x w w)
    (hhg : ∀ (x : M) (w : TangentSpace I x), h.inner x w w ≤ Q * g.inner x w w)
    {gfun v : M → ℝ} (hgfun : Continuous gfun) (hv : Continuous v)
    {B : ℝ} (hB0 : 0 ≤ B) (hgbd : ∀ y : M, |gfun y| ≤ B) (hvnn : ∀ y : M, 0 ≤ v y)
    (hv1 : ∫ y, v y ∂riemannianVolumeMeasure (I := I) (M := M) h = 1) :
    |∫ y, gfun y * v y ∂riemannianVolumeMeasure (I := I) (M := M) g -
      ∫ y, gfun y * v y ∂riemannianVolumeMeasure (I := I) (M := M) h| ≤
      3 * B * (Real.sqrt (Q ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Q ^ Module.finrank ℝ E) := by
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) h
  let μg := riemannianVolumeMeasure (I := I) (M := M) g
  let μh := riemannianVolumeMeasure (I := I) (M := M) h
  let φ₁ : M → ℝ := fun y => (gfun y + B) * v y
  let φ₂ : M → ℝ := fun y => B * v y
  have hφ₁_cont : Continuous φ₁ := (hgfun.add continuous_const).mul hv
  have hφ₂_cont : Continuous φ₂ := continuous_const.mul hv
  have hφ₁_nn : ∀ y, 0 ≤ φ₁ y := fun y =>
    mul_nonneg (by linarith [(abs_le.mp (hgbd y)).1]) (hvnn y)
  have hφ₂_nn : ∀ y, 0 ≤ φ₂ y := fun y => mul_nonneg hB0 (hvnn y)
  have hφ₁_int_g : Integrable φ₁ μg :=
    hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ₂_int_g : Integrable φ₂ μg :=
    hφ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ₁_int_h : Integrable φ₁ μh :=
    hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ₂_int_h : Integrable φ₂ μh :=
    hφ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdecomp (μ : Measure M) (h1 : Integrable φ₁ μ) (h2 : Integrable φ₂ μ) :
      ∫ y, gfun y * v y ∂μ = (∫ y, φ₁ y ∂μ) - ∫ y, φ₂ y ∂μ := by
    rw [← integral_sub h1 h2]
    congr 1; ext y; simp only [φ₁, φ₂]; ring
  rw [hdecomp μg hφ₁_int_g hφ₂_int_g, hdecomp μh hφ₁_int_h hφ₂_int_h]
  have hsub1 := abs_integral_sub_le_of_inner_le (I := I) g h hQ hgh hhg φ₁ hφ₁_cont hφ₁_nn
  have hsub2 := abs_integral_sub_le_of_inner_le (I := I) g h hQ hgh hhg φ₂ hφ₂_cont hφ₂_nn
  have hI₁ : ∫ y, φ₁ y ∂μh ≤ 2 * B := by
    calc ∫ y, φ₁ y ∂μh ≤ ∫ y, (2 * B * v y) ∂μh := by
          refine integral_mono hφ₁_int_h ((hv.const_mul (2 * B)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun y => ?_
          exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hgbd y)).2]) (hvnn y)
      _ = 2 * B * ∫ y, v y ∂μh := integral_const_mul _ _
      _ = 2 * B := by rw [hv1, mul_one]
  have hI₂ : ∫ y, φ₂ y ∂μh = B := by
    calc ∫ y, B * v y ∂μh = B * ∫ y, v y ∂μh := integral_const_mul _ _
      _ = B := by rw [hv1, mul_one]
  have hc_nn : 0 ≤ (Real.sqrt (Q ^ Module.finrank ℝ E) - 1) *
      Real.sqrt (Q ^ Module.finrank ℝ E) := by
    have hpow : 1 ≤ Q ^ Module.finrank ℝ E := one_le_pow₀ hQ
    have hsq : 1 ≤ Real.sqrt (Q ^ Module.finrank ℝ E) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpow
    exact mul_nonneg (sub_nonneg.mpr hsq) (Real.sqrt_nonneg _)
  have h1 : |∫ y, φ₁ y ∂μg - ∫ y, φ₁ y ∂μh| ≤
      2 * B * ((Real.sqrt (Q ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Q ^ Module.finrank ℝ E)) := by
    calc |∫ y, φ₁ y ∂μg - ∫ y, φ₁ y ∂μh|
        ≤ (Real.sqrt (Q ^ Module.finrank ℝ E) - 1) * Real.sqrt (Q ^ Module.finrank ℝ E) *
            ∫ y, φ₁ y ∂μh := hsub1
      _ ≤ (Real.sqrt (Q ^ Module.finrank ℝ E) - 1) * Real.sqrt (Q ^ Module.finrank ℝ E) *
            (2 * B) := mul_le_mul_of_nonneg_left hI₁ hc_nn
      _ = 2 * B * ((Real.sqrt (Q ^ Module.finrank ℝ E) - 1) *
            Real.sqrt (Q ^ Module.finrank ℝ E)) := by ring
  have h2 : |∫ y, φ₂ y ∂μg - ∫ y, φ₂ y ∂μh| ≤
      B * ((Real.sqrt (Q ^ Module.finrank ℝ E) - 1) *
        Real.sqrt (Q ^ Module.finrank ℝ E)) := by
    rw [hI₂] at hsub2 ⊢
    linarith [hsub2]
  have htri : |((∫ y, φ₁ y ∂μg) - ∫ y, φ₂ y ∂μg) -
      ((∫ y, φ₁ y ∂μh) - ∫ y, φ₂ y ∂μh)| ≤
      |∫ y, φ₁ y ∂μg - ∫ y, φ₁ y ∂μh| + |∫ y, φ₂ y ∂μg - ∫ y, φ₂ y ∂μh| := by
    have heq : ((∫ y, φ₁ y ∂μg) - ∫ y, φ₂ y ∂μg) - ((∫ y, φ₁ y ∂μh) - ∫ y, φ₂ y ∂μh) =
        (∫ y, φ₁ y ∂μg - ∫ y, φ₁ y ∂μh) - (∫ y, φ₂ y ∂μg - ∫ y, φ₂ y ∂μh) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

omit [CompleteSpace E] [IsManifold I 1 M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma integral_volumeDensityProbabilityMeasure
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : ℝ} {v : M → ℝ} (hv_cont : Continuous v) (hv_nn : ∀ y, 0 ≤ v y)
    (hprob : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t v)) (g : M → ℝ) :
    (∫ y, g y ∂(volumeDensityProbabilityMeasure (I := I) S t v hprob : Measure M)) =
      ∫ y, g y * v y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) := by
  change ∫ y, g y ∂((riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)).withDensity
      (ENNReal.ofReal ∘ v)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp hv_cont.measurable).aemeasurable
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  congr 1; ext y
  rw [Function.comp_apply, ENNReal.toReal_ofReal (hv_nn y), smul_eq_mul, mul_comm]

omit [CompleteSpace E] [IsManifold I 1 M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma integral_volumeDensity_eq_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : ℝ} {v : M → ℝ} (hv_cont : Continuous v) (hv_nn : ∀ y, 0 ≤ v y)
    (hprob : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t v)) :
    ∫ y, v y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t) = 1 := by
  have h1 := integral_volumeDensityProbabilityMeasure S hv_cont hv_nn hprob (fun _ => (1 : ℝ))
  have huniv : ((volumeDensityProbabilityMeasure (I := I) S t v hprob : ProbabilityMeasure M) :
      Measure M) Set.univ = 1 := measure_univ
  simp only [one_mul] at h1
  rw [integral_const, Measure.real_def, huniv, ENNReal.toReal_one, smul_eq_mul, mul_one] at h1
  exact h1.symm

omit [BoundarylessManifold I M] in
/-- **Uniform `W_1` continuity along a smooth conjugate heat density** (upper bound at `t₂` from
below): for `t₁ < t₂` in `J`, as `s ↑ t₂` within `Set.Ioo t₁ t₂`,
`W_1^{g_s}(v₁(s) dg_s, v₂(s) dg_s)` is eventually bounded by
`W_1^{g_{t₂}}(v₁(t₂) dg_{t₂}, v₂(t₂) dg_{t₂}) + ε`. -/
private lemma eventually_wassersteinOne_conjHeatDensity_le_above [ConnectedSpace M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {J : Set ℝ} (hJ : J ⊆ D.carrier)
    {v₁ v₂ : ℝ → M → ℝ}
    (hv₁ : IsConjHeatDensityOn (I := I) S J v₁) (hv₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (hlt : t₁ < t₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Set.Ioo t₁ t₂] t₂, ∀ (hs : s ∈ J),
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
       wassersteinOne
         (volumeDensityProbabilityMeasure (I := I) S s (v₁ s) (hv₁.isProbability s hs))
         (volumeDensityProbabilityMeasure (I := I) S s (v₂ s) (hv₂.isProbability s hs))) ≤
      (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
       wassersteinOne
         (volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (hv₁.isProbability t₂ ht₂))
         (volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (hv₂.isProbability t₂ ht₂))) +
        (ε : ℝ≥0∞) := by
  have hIcc_J : Set.Icc t₁ t₂ ⊆ J := hv₁.ordConnected.out ht₁ ht₂
  have hIoo_sub : Set.Ioo t₁ t₂ ⊆ D.carrier ∩ Set.Iio t₂ := fun s hs =>
    ⟨hJ (hIcc_J ⟨hs.1.le, hs.2.le⟩), hs.2⟩
  obtain ⟨Diam, hDiam⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t₂)).continuousOn
  have hDiam' (y z : M) : (riemannianEDistOf (I := I) (S.base.metric t₂) y z).toReal ≤ Diam := by
    have h := hDiam (y, z) (by simp)
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h
  have hDiam0 : 0 ≤ Diam :=
    le_trans ENNReal.toReal_nonneg (hDiam' (Classical.arbitrary M) (Classical.arbitrary M))
  let W₂ : ℝ≥0∞ :=
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
    wassersteinOne
      (volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (hv₁.isProbability t₂ ht₂))
      (volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (hv₂.isProbability t₂ ht₂))
  have hW₂_fin : W₂ < ⊤ := by
    let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
    refine wassersteinOne_lt_top_of_finiteDiameter ⟨Diam, hDiam0, fun x y => ?_⟩ _ _
    rw [inducedMetricSpace_dist]
    exact hDiam' x y
  have hεpos : (0 : Real) < (ε : Real) := by exact_mod_cast hε
  let B : Real := Real.exp (1 / 2) * Diam + 1
  have hB0 : 0 < B := by positivity
  let n : ℕ := Module.finrank Real E
  have hcont_err : Continuous (fun δ : Real =>
      (Real.exp (δ / 2) - 1) * W₂.toReal +
        6 * B * (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n)) := by
    fun_prop
  have hδ_ev : ∀ᶠ δ : Real in 𝓝 (0 : Real),
      (Real.exp (δ / 2) - 1) * W₂.toReal +
        6 * B * (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) ≤
          (ε : Real) / 2 := by
    refine hcont_err.continuousAt.eventually (eventually_le_nhds ?_)
    simp [(by positivity : (0 : Real) < (ε : Real) / 2)]
  obtain ⟨δ, ⟨hδ_small, hδ_le1⟩, hδ_pos⟩ :=
    ((hδ_ev.and (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ δ : Real in 𝓝[>] (0 : Real), 0 < δ) |>.exists
  have hinner := (eventually_inner_comparison (I := I) hD S hS (hJ ht₂) hδ_pos).filter_mono
    (nhdsWithin_mono t₂ hIoo_sub)
  have hedist := (eventually_edist_comparison (I := I) hD S hS (hJ ht₂) hδ_pos).filter_mono
    (nhdsWithin_mono t₂ hIoo_sub)
  have hv₁_cont : ContinuousOn (fun p : Real × M => v₁ p.1 p.2) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
    hv₁.jointSmooth.continuousOn.mono (Set.prod_mono hIcc_J Set.Subset.rfl)
  have hv₂_cont : ContinuousOn (fun p : Real × M => v₂ p.1 p.2) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
    hv₂.jointSmooth.continuousOn.mono (Set.prod_mono hIcc_J Set.Subset.rfl)
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t₂)
  let vol₂ : Real := (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)).real Set.univ
  have hvol₂_nn : 0 ≤ vol₂ := ENNReal.toReal_nonneg
  let Cvol : Real := Real.sqrt (Real.exp δ ^ n)
  have hCvol0 : 0 < Cvol := Real.sqrt_pos.mpr (pow_pos (Real.exp_pos _) _)
  let η : Real := (ε : Real) / (8 * (B * Cvol * (vol₂ + 1)))
  have hη : 0 < η := by positivity
  have hv₁_unif : ∀ᶠ s in 𝓝[Set.Ioo t₁ t₂] t₂, ∀ y : M, |v₁ s y - v₁ t₂ y| < η :=
    (eventually_abs_sub_lt_of_continuousOn_Icc_mem ⟨hlt.le, le_rfl⟩ hv₁_cont hη).filter_mono
      (nhdsWithin_mono t₂ Set.Ioo_subset_Icc_self)
  have hv₂_unif : ∀ᶠ s in 𝓝[Set.Ioo t₁ t₂] t₂, ∀ y : M, |v₂ s y - v₂ t₂ y| < η :=
    (eventually_abs_sub_lt_of_continuousOn_Icc_mem ⟨hlt.le, le_rfl⟩ hv₂_cont hη).filter_mono
      (nhdsWithin_mono t₂ Set.Ioo_subset_Icc_self)
  have hv₁₂_cont : Continuous (v₁ t₂) := (hv₁.contMDiff t₂ ht₂).continuous
  have hv₂₂_cont : Continuous (v₂ t₂) := (hv₂.contMDiff t₂ ht₂).continuous
  have hv₁₂_int_eq : ∫ y, v₁ t₂ y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂) =
      1 :=
    integral_volumeDensity_eq_one S hv₁₂_cont (hv₁.nonneg t₂ ht₂) (hv₁.isProbability t₂ ht₂)
  have hv₂₂_int_eq : ∫ y, v₂ t₂ y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂) =
      1 :=
    integral_volumeDensity_eq_one S hv₂₂_cont (hv₂.nonneg t₂ ht₂) (hv₂.isProbability t₂ ht₂)
  filter_upwards [hinner, hedist, hv₁_unif, hv₂_unif] with s hinner_s hedist_s hv₁_s hv₂_s hs
  let x₀ : M := Classical.arbitrary M
  have hgs_le (p : M) (w : TangentSpace I p) :
      (S.base.metric s).inner p w w ≤ Real.exp δ * (S.base.metric t₂).inner p w w :=
    (hinner_s p w).2
  have hgt_le (p : M) (w : TangentSpace I p) :
      (S.base.metric t₂).inner p w w ≤ Real.exp δ * (S.base.metric s).inner p w w := by
    have h1 := (hinner_s p w).1
    have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (S.base.metric t₂).inner p w w
        = Real.exp δ * (Real.exp (-δ) * (S.base.metric t₂).inner p w w) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp δ * (S.base.metric s).inner p w w :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hds_le (a b : M) :
      (riemannianEDistOf (I := I) (S.base.metric s) a b).toReal ≤
        Real.exp (δ / 2) * (riemannianEDistOf (I := I) (S.base.metric t₂) a b).toReal := by
    have h1 := (hedist_s a b).1
    have hfin : ENNReal.ofReal (Real.exp (δ / 2)) *
        riemannianEDistOf (I := I) (S.base.metric t₂) a b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ a b)
    have h2 := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  have hvol_s : (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)).real Set.univ ≤
      Cvol * vol₂ := by
    let μs := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
    let μ₂ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)
    have hle := integral_le_mul_integral_of_inner_le (I := I) (S.base.metric s)
      (S.base.metric t₂) (Real.exp_pos δ) hgs_le (fun _ => (1 : ℝ)) continuous_const
      (fun _ => zero_le_one)
    simpa only [μs, μ₂, integral_const, smul_eq_mul, mul_one, Cvol, n] using hle
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric s)
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s)
  let ν₁s := volumeDensityProbabilityMeasure (I := I) S s (v₁ s) (hv₁.isProbability s hs)
  let ν₂s := volumeDensityProbabilityMeasure (I := I) S s (v₂ s) (hv₂.isProbability s hs)
  let ν₁₂ := volumeDensityProbabilityMeasure (I := I) S t₂ (v₁ t₂) (hv₁.isProbability t₂ ht₂)
  let ν₂₂ := volumeDensityProbabilityMeasure (I := I) S t₂ (v₂ t₂) (hv₂.isProbability t₂ ht₂)
  rw [wassersteinOne]
  refine iSup_le fun f => ?_
  let gfun : M → ℝ := fun y => f y - f x₀
  have hgfun_cont : Continuous gfun := f.lipschitz.continuous.sub continuous_const
  have hgbd (y : M) : |gfun y| ≤ B := by
    have hfl : |f y - f x₀| ≤ (riemannianEDistOf (I := I) (S.base.metric s) y x₀).toReal := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, inducedMetricSpace_dist] using
        f.lipschitz.dist_le_mul y x₀
    have hexp_le : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    calc |gfun y|
        ≤ Real.exp (δ / 2) * (riemannianEDistOf (I := I) (S.base.metric t₂) y x₀).toReal :=
          hfl.trans (hds_le y x₀)
      _ ≤ Real.exp (1 / 2) * Diam :=
          mul_le_mul hexp_le (hDiam' y x₀) ENNReal.toReal_nonneg (Real.exp_pos _).le
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  have hf_W2 :
      (∫ y, gfun y * v₁ t₂ y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)) -
        ∫ y, gfun y * v₂ t₂ y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂) ≤
      Real.exp (δ / 2) * W₂.toReal := by
    have hI₁ := integral_volumeDensityProbabilityMeasure S hv₁₂_cont (hv₁.nonneg t₂ ht₂)
      (hv₁.isProbability t₂ ht₂) gfun
    have hI₂ := integral_volumeDensityProbabilityMeasure S hv₂₂_cont (hv₂.nonneg t₂ ht₂)
      (hv₂.isProbability t₂ ht₂) gfun
    have hdiff_ν : (∫ y, gfun y ∂(ν₁₂ : Measure M)) - ∫ y, gfun y ∂(ν₂₂ : Measure M) =
        (∫ y, f y ∂(ν₁₂ : Measure M)) - ∫ y, f y ∂(ν₂₂ : Measure M) := by
      have hint1 : Integrable f (ν₁₂ : Measure M) :=
        f.lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable f (ν₂₂ : Measure M) :=
        f.lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change (∫ y, (f y - f x₀) ∂(ν₁₂ : Measure M)) - ∫ y, (f y - f x₀) ∂(ν₂₂ : Measure M) = _
      rw [integral_sub hint1 (integrable_const _), integral_sub hint2 (integrable_const _),
        integral_const, integral_const]
      simp [Measure.real_def]
    obtain ⟨C, hC0, hCb⟩ := f.bound
    have hfl_s (a b : M) :
        |f a - f b| ≤ (riemannianEDistOf (I := I) (S.base.metric s) a b).toReal := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, inducedMetricSpace_dist] using
        f.lipschitz.dist_le_mul a b
    let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t₂)
    let f₂ : BoundedOneLipschitz M :=
      { toFun := fun y => Real.exp (-δ / 2) * f y
        lipschitz := by
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          change |Real.exp (-δ / 2) * f a - Real.exp (-δ / 2) * f b| ≤ 1 * dist a b
          rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le, one_mul,
            inducedMetricSpace_dist]
          have hle := (hfl_s a b).trans (hds_le a b)
          have hexp : Real.exp (-δ / 2) * Real.exp (δ / 2) = 1 := by
            rw [← Real.exp_add, show -δ / 2 + δ / 2 = 0 by ring, Real.exp_zero]
          calc Real.exp (-δ / 2) * |f a - f b|
              ≤ Real.exp (-δ / 2) * (Real.exp (δ / 2) *
                  (riemannianEDistOf (I := I) (S.base.metric t₂) a b).toReal) :=
                mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
            _ = (riemannianEDistOf (I := I) (S.base.metric t₂) a b).toReal := by
                rw [← mul_assoc, hexp, one_mul]
        bound := ⟨Real.exp (-δ / 2) * C, mul_nonneg (Real.exp_pos _).le hC0, fun y => by
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hCb y) (Real.exp_pos _).le⟩ }
    have hf₂_le : ENNReal.ofReal (lipschitzIntegralDiff ν₁₂ ν₂₂ f₂) ≤ W₂ := by
      dsimp only [W₂]; rw [wassersteinOne]
      exact le_iSup (fun g => ENNReal.ofReal (lipschitzIntegralDiff ν₁₂ ν₂₂ g)) f₂
    have hf₂_real : lipschitzIntegralDiff ν₁₂ ν₂₂ f₂ ≤ W₂.toReal := by
      have h := ENNReal.toReal_mono hW₂_fin.ne hf₂_le
      exact le_trans (by
        by_cases h0 : 0 ≤ lipschitzIntegralDiff ν₁₂ ν₂₂ f₂
        · rw [ENNReal.toReal_ofReal h0]
        · rw [ENNReal.ofReal_of_nonpos (not_le.mp h0).le, ENNReal.toReal_zero]
          exact (not_le.mp h0).le) h
    have hdiff_f₂ : lipschitzIntegralDiff ν₁₂ ν₂₂ f₂ =
        Real.exp (-δ / 2) * ((∫ y, f y ∂(ν₁₂ : Measure M)) - ∫ y, f y ∂(ν₂₂ : Measure M)) := by
      unfold lipschitzIntegralDiff
      change (∫ y, Real.exp (-δ / 2) * f y ∂(ν₁₂ : Measure M)) -
          ∫ y, Real.exp (-δ / 2) * f y ∂(ν₂₂ : Measure M) = _
      rw [integral_const_mul, integral_const_mul, mul_sub]
    rw [← hI₁, ← hI₂, hdiff_ν]
    have hexp : Real.exp (δ / 2) * Real.exp (-δ / 2) = 1 := by
      rw [← Real.exp_add, show δ / 2 + -δ / 2 = 0 by ring, Real.exp_zero]
    rw [hdiff_f₂] at hf₂_real
    calc (∫ y, f y ∂(ν₁₂ : Measure M)) - ∫ y, f y ∂(ν₂₂ : Measure M)
        = Real.exp (δ / 2) * (Real.exp (-δ / 2) *
            ((∫ y, f y ∂(ν₁₂ : Measure M)) - ∫ y, f y ∂(ν₂₂ : Measure M))) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (δ / 2) * W₂.toReal := mul_le_mul_of_nonneg_left hf₂_real (Real.exp_pos _).le
  have hshift_s : lipschitzIntegralDiff ν₁s ν₂s f =
      (∫ y, gfun y * v₁ s y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) -
        ∫ y, gfun y * v₂ s y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s) := by
    have hint1 : Integrable f (ν₁s : Measure M) :=
      f.lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable f (ν₂s : Measure M) :=
      f.lipschitz.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI₁ := integral_volumeDensityProbabilityMeasure S (hv₁.contMDiff s hs).continuous
      (hv₁.nonneg s hs) (hv₁.isProbability s hs) gfun
    have hI₂ := integral_volumeDensityProbabilityMeasure S (hv₂.contMDiff s hs).continuous
      (hv₂.nonneg s hs) (hv₂.isProbability s hs) gfun
    unfold lipschitzIntegralDiff
    rw [← hI₁, ← hI₂]
    change _ = (∫ y, (f y - f x₀) ∂(ν₁s : Measure M)) - ∫ y, (f y - f x₀) ∂(ν₂s : Measure M)
    rw [integral_sub hint1 (integrable_const _), integral_sub hint2 (integrable_const _),
      integral_const, integral_const]
    simp [Measure.real_def]
  have hv₁_diff : |∫ y, gfun y * (v₁ s y - v₁ t₂ y)
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)| ≤ (ε : Real) / 8 := by
    let μs := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
    have hcont_d : Continuous (fun y => gfun y * (v₁ s y - v₁ t₂ y)) :=
      hgfun_cont.mul ((hv₁.contMDiff s hs).continuous.sub hv₁₂_cont)
    have hint_d : Integrable (fun y => gfun y * (v₁ s y - v₁ t₂ y)) μs :=
      hcont_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ y, gfun y * (v₁ s y - v₁ t₂ y) ∂μs|
        ≤ ∫ y, |gfun y * (v₁ s y - v₁ t₂ y)| ∂μs := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (B * η) ∂μs := by
          refine integral_mono hint_d.abs (integrable_const _) fun y => ?_
          rw [abs_mul]
          exact mul_le_mul (hgbd y) (hv₁_s y).le (abs_nonneg _) hB0.le
      _ = B * η * μs.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ B * η * (Cvol * vol₂) := mul_le_mul_of_nonneg_left hvol_s (mul_nonneg hB0.le hη.le)
      _ ≤ B * η * (Cvol * (vol₂ + 1)) := by
          gcongr; linarith
      _ = (ε : Real) / 8 := by simp only [η]; field_simp [hCvol0.ne']
  have hv₂_diff : |∫ y, gfun y * (v₂ s y - v₂ t₂ y)
      ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)| ≤ (ε : Real) / 8 := by
    let μs := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
    have hcont_d : Continuous (fun y => gfun y * (v₂ s y - v₂ t₂ y)) :=
      hgfun_cont.mul ((hv₂.contMDiff s hs).continuous.sub hv₂₂_cont)
    have hint_d : Integrable (fun y => gfun y * (v₂ s y - v₂ t₂ y)) μs :=
      hcont_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ y, gfun y * (v₂ s y - v₂ t₂ y) ∂μs|
        ≤ ∫ y, |gfun y * (v₂ s y - v₂ t₂ y)| ∂μs := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (B * η) ∂μs := by
          refine integral_mono hint_d.abs (integrable_const _) fun y => ?_
          rw [abs_mul]
          exact mul_le_mul (hgbd y) (hv₂_s y).le (abs_nonneg _) hB0.le
      _ = B * η * μs.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ B * η * (Cvol * vol₂) := mul_le_mul_of_nonneg_left hvol_s (mul_nonneg hB0.le hη.le)
      _ ≤ B * η * (Cvol * (vol₂ + 1)) := by
          gcongr; linarith
      _ = (ε : Real) / 8 := by simp only [η]; field_simp [hCvol0.ne']
  have hm₁ := abs_integral_mul_sub_le_of_inner_le (I := I) (S.base.metric s) (S.base.metric t₂)
    (Real.one_le_exp hδ_pos.le) hgs_le hgt_le hgfun_cont hv₁₂_cont hB0.le hgbd
    (hv₁.nonneg t₂ ht₂) hv₁₂_int_eq
  have hm₂ := abs_integral_mul_sub_le_of_inner_le (I := I) (S.base.metric s) (S.base.metric t₂)
    (Real.one_le_exp hδ_pos.le) hgs_le hgt_le hgfun_cont hv₂₂_cont hB0.le hgbd
    (hv₂.nonneg t₂ ht₂) hv₂₂_int_eq
  let μs := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
  let μ₂ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t₂)
  have hint1s : Integrable (fun y => gfun y * v₁ s y) μs :=
    (hgfun_cont.mul (hv₁.contMDiff s hs).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1t : Integrable (fun y => gfun y * v₁ t₂ y) μs :=
    (hgfun_cont.mul hv₁₂_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2s : Integrable (fun y => gfun y * v₂ s y) μs :=
    (hgfun_cont.mul (hv₂.contMDiff s hs).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2t : Integrable (fun y => gfun y * v₂ t₂ y) μs :=
    (hgfun_cont.mul hv₂₂_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq₁ : (∫ y, gfun y * v₁ s y ∂μs) - ∫ y, gfun y * v₁ t₂ y ∂μs =
      ∫ y, gfun y * (v₁ s y - v₁ t₂ y) ∂μs := by
    rw [← integral_sub hint1s hint1t]
    congr 1; ext y; ring
  have heq₂ : (∫ y, gfun y * v₂ s y ∂μs) - ∫ y, gfun y * v₂ t₂ y ∂μs =
      ∫ y, gfun y * (v₂ s y - v₂ t₂ y) ∂μs := by
    rw [← integral_sub hint2s hint2t]
    congr 1; ext y; ring
  have hreal_bd : lipschitzIntegralDiff ν₁s ν₂s f ≤ W₂.toReal + (ε : Real) := by
    rw [hshift_s]
    have hsplit : (∫ y, gfun y * v₁ s y ∂μs) - ∫ y, gfun y * v₂ s y ∂μs =
        ((∫ y, gfun y * v₁ t₂ y ∂μ₂) - ∫ y, gfun y * v₂ t₂ y ∂μ₂) +
          ((∫ y, gfun y * v₁ s y ∂μs) - ∫ y, gfun y * v₁ t₂ y ∂μs) -
          ((∫ y, gfun y * v₂ s y ∂μs) - ∫ y, gfun y * v₂ t₂ y ∂μs) +
          ((∫ y, gfun y * v₁ t₂ y ∂μs) - ∫ y, gfun y * v₁ t₂ y ∂μ₂) -
          ((∫ y, gfun y * v₂ t₂ y ∂μs) - ∫ y, gfun y * v₂ t₂ y ∂μ₂) := by ring
    have he₁ : (∫ y, gfun y * v₁ s y ∂μs) - ∫ y, gfun y * v₁ t₂ y ∂μs ≤ (ε : ℝ) / 8 := by
      rw [heq₁]; exact (le_abs_self _).trans hv₁_diff
    have he₂ : -((∫ y, gfun y * v₂ s y ∂μs) - ∫ y, gfun y * v₂ t₂ y ∂μs) ≤ (ε : ℝ) / 8 := by
      rw [heq₂]; exact (neg_le_abs _).trans hv₂_diff
    have he₃ : (∫ y, gfun y * v₁ t₂ y ∂μs) - ∫ y, gfun y * v₁ t₂ y ∂μ₂ ≤
        3 * B * (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) :=
      (le_abs_self _).trans hm₁
    have he₄ : -((∫ y, gfun y * v₂ t₂ y ∂μs) - ∫ y, gfun y * v₂ t₂ y ∂μ₂) ≤
        3 * B * (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) :=
      (neg_le_abs _).trans hm₂
    have hexp_eq :
        Real.exp (δ / 2) * W₂.toReal = W₂.toReal + (Real.exp (δ / 2) - 1) * W₂.toReal := by
      ring
    linarith [hsplit, hf_W2, he₁, he₂, he₃, he₄, hδ_small, hexp_eq]
  calc ENNReal.ofReal (lipschitzIntegralDiff ν₁s ν₂s f)
      ≤ ENNReal.ofReal (W₂.toReal + (ε : Real)) := ENNReal.ofReal_le_ofReal hreal_bd
    _ = ENNReal.ofReal W₂.toReal + ENNReal.ofReal (ε : Real) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg hεpos.le
    _ = W₂ + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_toReal hW₂_fin.ne, ENNReal.ofReal_coe_nnreal]

omit [BoundarylessManifold I M] in
/-- Convergence `∫ gfun y * v s y dg_s → ∫ gfun y * v a y dg_a` as `s ↓ a` in `[a, b]` along a
continuous family `v` on `[a, b] × M`. -/
private lemma tendsto_integral_mul_density_right [ConnectedSpace M]
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hlt : a < b)
    {v : ℝ → M → ℝ}
    (hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    (hv_a : Continuous (v a)) (hv_nn : ∀ y : M, 0 ≤ v a y)
    {gfun : M → ℝ} (hgfun : Continuous gfun) :
    Tendsto (fun s : ℝ =>
        ∫ y, gfun y * v s y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s))
      (𝓝[Set.Ioo a b] a)
      (𝓝 (∫ y, gfun y * v a y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hgfun.continuousOn
  have hBg (y : M) : |gfun y| ≤ max B 1 := by
    have := hB y (Set.mem_univ y)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  let B' : ℝ := max B 1
  have hB'0 : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric a)
  let vola : ℝ := (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)).real Set.univ
  have hvola_nn : 0 ≤ vola := ENNReal.toReal_nonneg
  let IntV : ℝ := ∫ y, v a y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)
  let n : ℕ := Module.finrank ℝ E
  have hcont_err : Continuous (fun δ : ℝ =>
      3 * B' * (IntV + 1) * (Real.sqrt (Real.exp δ ^ n) - 1) *
        Real.sqrt (Real.exp δ ^ n)) := by fun_prop
  have hδ_ev : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
      3 * B' * (IntV + 1) * (Real.sqrt (Real.exp δ ^ n) - 1) *
        Real.sqrt (Real.exp δ ^ n) < ε / 2 := by
    refine hcont_err.continuousAt.eventually (eventually_lt_nhds ?_)
    simp [half_pos hε]
  obtain ⟨δ, hδ_small, hδ_pos⟩ :=
    (hδ_ev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ) |>.exists
  have hcmp := (eventually_inner_comparison_above (I := I) hD S hS ha hb hlt hδ_pos).filter_mono
    (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  let Cvol : ℝ := Real.sqrt (Real.exp δ ^ n)
  let η : ℝ := ε / (2 * (B' * Cvol * (vola + 1)))
  have hη : 0 < η := by positivity
  have hv_unif : ∀ᶠ s in 𝓝[Set.Ioo a b] a, ∀ y : M, |v s y - v a y| < η :=
    (eventually_abs_sub_lt_of_continuousOn_Icc_mem ⟨le_rfl, hlt.le⟩ hv_cont hη).filter_mono
      (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  filter_upwards [self_mem_nhdsWithin, hcmp, hv_unif] with s hs_Ioo hinner_s hv_s
  rw [Real.dist_eq]
  have hgs_le (p : M) (w : TangentSpace I p) :
      (S.base.metric s).inner p w w ≤ Real.exp δ * (S.base.metric a).inner p w w :=
    (hinner_s p w).2
  have hga_le (p : M) (w : TangentSpace I p) :
      (S.base.metric a).inner p w w ≤ Real.exp δ * (S.base.metric s).inner p w w := by
    have h1 := (hinner_s p w).1
    have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (S.base.metric a).inner p w w
        = Real.exp δ * (Real.exp (-δ) * (S.base.metric a).inner p w w) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp δ * (S.base.metric s).inner p w w :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric s)
  let μs := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s)
  let μa := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)
  have hCvol0 : 0 < Cvol := Real.sqrt_pos.mpr (pow_pos (Real.exp_pos _) _)
  have hvol_s : μs.real Set.univ ≤ Cvol * vola := by
    have hle := integral_le_mul_integral_of_inner_le (I := I) (S.base.metric s)
      (S.base.metric a) (Real.exp_pos δ) hgs_le (fun _ => (1 : ℝ)) continuous_const
      (fun _ => zero_le_one)
    simpa only [μs, μa, integral_const, smul_eq_mul, mul_one, Cvol, n] using hle
  have hv_s_cont : Continuous (v s) :=
    hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hs_Ioo.1.le, hs_Ioo.2.le⟩, Set.mem_univ y⟩)
  have h1 : |∫ y, gfun y * (v s y - v a y) ∂μs| ≤ ε / 2 := by
    have hint_d : Integrable (fun y => gfun y * (v s y - v a y)) μs :=
      (hgfun.mul (hv_s_cont.sub hv_a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ y, gfun y * (v s y - v a y) ∂μs|
        ≤ ∫ y, |gfun y * (v s y - v a y)| ∂μs := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y, (B' * η) ∂μs := by
          refine integral_mono hint_d.abs (integrable_const _) fun y => ?_
          rw [abs_mul]; exact mul_le_mul (hBg y) (hv_s y).le (abs_nonneg _) hB'0.le
      _ = B' * η * μs.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ B' * η * (Cvol * vola) := mul_le_mul_of_nonneg_left hvol_s (mul_nonneg hB'0.le hη.le)
      _ ≤ B' * η * (Cvol * (vola + 1)) := by
          gcongr; linarith
      _ = ε / 2 := by simp only [η]; field_simp [hCvol0.ne']
  let φ₁ : M → ℝ := fun y => (gfun y + B') * v a y
  let φ₂ : M → ℝ := fun y => B' * v a y
  have hφ₁_cont : Continuous φ₁ := (hgfun.add continuous_const).mul hv_a
  have hφ₂_cont : Continuous φ₂ := continuous_const.mul hv_a
  have hφ₁_nn : ∀ y, 0 ≤ φ₁ y := fun y =>
    mul_nonneg (by linarith [(abs_le.mp (hBg y)).1]) (hv_nn y)
  have hφ₂_nn : ∀ y, 0 ≤ φ₂ y := fun y => mul_nonneg hB'0.le (hv_nn y)
  have hsub1 := abs_integral_sub_le_of_inner_le (I := I) (S.base.metric s) (S.base.metric a)
    (Real.one_le_exp hδ_pos.le) hgs_le hga_le φ₁ hφ₁_cont hφ₁_nn
  have hsub2 := abs_integral_sub_le_of_inner_le (I := I) (S.base.metric s) (S.base.metric a)
    (Real.one_le_exp hδ_pos.le) hgs_le hga_le φ₂ hφ₂_cont hφ₂_nn
  have hc_nn : 0 ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) := by
    have hpow : 1 ≤ Real.exp δ ^ n := one_le_pow₀ (Real.one_le_exp hδ_pos.le)
    have hsq : 1 ≤ Real.sqrt (Real.exp δ ^ n) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpow
    exact mul_nonneg (sub_nonneg.mpr hsq) (Real.sqrt_nonneg _)
  have hI₁ : ∫ y, φ₁ y ∂μa ≤ 2 * B' * IntV := by
    calc ∫ y, φ₁ y ∂μa ≤ ∫ y, (2 * B' * v a y) ∂μa := by
          refine integral_mono
            (hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hv_a.const_mul (2 * B')).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun y => ?_
          exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hBg y)).2]) (hv_nn y)
      _ = 2 * B' * IntV := integral_const_mul _ _
  have hI₂ : ∫ y, φ₂ y ∂μa = B' * IntV := integral_const_mul _ _
  have hIntV_nn : 0 ≤ IntV := integral_nonneg hv_nn
  have h2 : |∫ y, gfun y * v a y ∂μs - ∫ y, gfun y * v a y ∂μa| < ε / 2 := by
    have hdec (μ : Measure M)
        (h1 : Integrable φ₁ μ) (h2' : Integrable φ₂ μ) :
        ∫ y, gfun y * v a y ∂μ = (∫ y, φ₁ y ∂μ) - ∫ y, φ₂ y ∂μ := by
      rw [← integral_sub h1 h2']; congr 1; ext y; simp only [φ₁, φ₂]; ring
    rw [hdec μs (hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hφ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hdec μa (hφ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hφ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have htri : |((∫ y, φ₁ y ∂μs) - ∫ y, φ₂ y ∂μs) - ((∫ y, φ₁ y ∂μa) - ∫ y, φ₂ y ∂μa)| ≤
        |∫ y, φ₁ y ∂μs - ∫ y, φ₁ y ∂μa| + |∫ y, φ₂ y ∂μs - ∫ y, φ₂ y ∂μa| := by
      have heq : ((∫ y, φ₁ y ∂μs) - ∫ y, φ₂ y ∂μs) - ((∫ y, φ₁ y ∂μa) - ∫ y, φ₂ y ∂μa) =
          (∫ y, φ₁ y ∂μs - ∫ y, φ₁ y ∂μa) - (∫ y, φ₂ y ∂μs - ∫ y, φ₂ y ∂μa) := by ring
      rw [heq]; exact abs_sub _ _
    have hs1 : |∫ y, φ₁ y ∂μs - ∫ y, φ₁ y ∂μa| ≤
        2 * B' * (IntV + 1) * ((Real.sqrt (Real.exp δ ^ n) - 1) *
          Real.sqrt (Real.exp δ ^ n)) := by
      calc _ ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) * ∫ y, φ₁ y ∂μa :=
            hsub1
        _ ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) * (2 * B' * IntV) :=
            mul_le_mul_of_nonneg_left hI₁ hc_nn
        _ ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) *
              (2 * B' * (IntV + 1)) := by gcongr; linarith
        _ = _ := by ring
    have hs2 : |∫ y, φ₂ y ∂μs - ∫ y, φ₂ y ∂μa| ≤
        B' * (IntV + 1) * ((Real.sqrt (Real.exp δ ^ n) - 1) *
          Real.sqrt (Real.exp δ ^ n)) := by
      calc |∫ y, φ₂ y ∂μs - ∫ y, φ₂ y ∂μa|
          ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) *
              ∫ y, φ₂ y ∂μa := hsub2
        _ = (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) * (B' * IntV) := by
            rw [hI₂]
        _ ≤ (Real.sqrt (Real.exp δ ^ n) - 1) * Real.sqrt (Real.exp δ ^ n) *
              (B' * (IntV + 1)) := by gcongr; linarith
        _ = _ := by ring
    linarith [htri, hs1, hs2, hδ_small]
  have hint_s : Integrable (fun y => gfun y * v s y) μs :=
    (hgfun.mul hv_s_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_a : Integrable (fun y => gfun y * v a y) μs :=
    (hgfun.mul hv_a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq_diff : (∫ y, gfun y * v s y ∂μs) - ∫ y, gfun y * v a y ∂μa =
      (∫ y, gfun y * (v s y - v a y) ∂μs) +
        ((∫ y, gfun y * v a y ∂μs) - ∫ y, gfun y * v a y ∂μa) := by
    have heq_s : (∫ y, gfun y * v s y ∂μs) - ∫ y, gfun y * v a y ∂μs =
        ∫ y, gfun y * (v s y - v a y) ∂μs := by
      rw [← integral_sub hint_s hint_a]; congr 1; ext y; ring
    linarith [heq_s]
  rw [heq_diff]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

omit [BoundarylessManifold I M] in
/-- Shared `BoundedOneLipschitz` comparison for `wassersteinOne_le_of_forwardHeatExists_regular`
and `wassersteinOne_le_of_heatKernel_regular`: given `fε ∈ C^∞(M)` uniformly within `ε / 2` of
`f` and a `1`-Lipschitz function `u₂` at `s₂` with `∫ fε vᵢ(s₁) = ∫ u₂ vᵢ(s₂)`, bound
`ENNReal.ofReal (lipschitzIntegralDiff ν₁₁ ν₂₁ f) ≤ W₂ + ε`. -/
private lemma wassersteinOne_le_of_smooth_pairing [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (hv₁ : IsConjHeatDensityOn (I := I) S J v₁) (hv₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J)
    (f :
      letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
      BoundedOneLipschitz M)
    {ε : ℝ≥0}
    {fε u₂ : M → ℝ} (hfε_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fε)
    (hfε_unif : ∀ x : M, |fε x - f x| ≤ (ε : ℝ) / 2)
    (hu₂_lip :
      letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
      LipschitzWith 1 u₂)
    (hpair₁ : ∫ x, u₂ x * v₁ s₂ x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₂) =
      ∫ x, fε x * v₁ s₁ x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁))
    (hpair₂ : ∫ x, u₂ x * v₂ s₂ x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₂) =
      ∫ x, fε x * v₂ s₁ x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric s₁)) :
    let ν₁₁ := volumeDensityProbabilityMeasure (I := I) S s₁ (v₁ s₁) (hv₁.isProbability s₁ hs₁)
    let ν₂₁ := volumeDensityProbabilityMeasure (I := I) S s₁ (v₂ s₁) (hv₂.isProbability s₁ hs₁)
    let ν₁₂ := volumeDensityProbabilityMeasure (I := I) S s₂ (v₁ s₂) (hv₁.isProbability s₂ hs₂)
    let ν₂₂ := volumeDensityProbabilityMeasure (I := I) S s₂ (v₂ s₂) (hv₂.isProbability s₂ hs₂)
    let W₂ : ℝ≥0∞ :=
      letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
      wassersteinOne ν₁₂ ν₂₂
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
     ENNReal.ofReal (lipschitzIntegralDiff ν₁₁ ν₂₁ f)) ≤ W₂ + (ε : ℝ≥0∞) := by
  intro ν₁₁ ν₂₁ ν₁₂ ν₂₂ W₂
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
  have hfε_diff : |((∫ x, f x ∂(ν₁₁ : Measure M)) - ∫ x, f x ∂(ν₂₁ : Measure M)) -
      ((∫ x, fε x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M))| ≤ (ε : ℝ) := by
    have hfε_cont : Continuous fε := hfε_sm.continuous
    have h1 : |∫ x, (f x - fε x) ∂(ν₁₁ : Measure M)| ≤ (ε : ℝ) / 2 := by
      calc |∫ x, (f x - fε x) ∂(ν₁₁ : Measure M)|
          ≤ ∫ x, |f x - fε x| ∂(ν₁₁ : Measure M) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ((ε : ℝ) / 2) ∂(ν₁₁ : Measure M) := by
            refine integral_mono
              ((f.lipschitz.continuous.sub hfε_cont).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun x => by rw [abs_sub_comm]; exact hfε_unif x
        _ = (ε : ℝ) / 2 := by simp [Measure.real_def]
    have h2 : |∫ x, (f x - fε x) ∂(ν₂₁ : Measure M)| ≤ (ε : ℝ) / 2 := by
      calc |∫ x, (f x - fε x) ∂(ν₂₁ : Measure M)|
          ≤ ∫ x, |f x - fε x| ∂(ν₂₁ : Measure M) := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ((ε : ℝ) / 2) ∂(ν₂₁ : Measure M) := by
            refine integral_mono
              ((f.lipschitz.continuous.sub hfε_cont).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun x => by rw [abs_sub_comm]; exact hfε_unif x
        _ = (ε : ℝ) / 2 := by simp [Measure.real_def]
    have hint1f := f.lipschitz.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := (ν₁₁ : Measure M))
    have hint1e := hfε_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := (ν₁₁ : Measure M))
    have hint2f := f.lipschitz.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := (ν₂₁ : Measure M))
    have hint2e := hfε_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := (ν₂₁ : Measure M))
    have hsub1 : (∫ x, f x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₁₁ : Measure M) =
        ∫ x, (f x - fε x) ∂(ν₁₁ : Measure M) := (integral_sub hint1f hint1e).symm
    have hsub2 : (∫ x, f x ∂(ν₂₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M) =
        ∫ x, (f x - fε x) ∂(ν₂₁ : Measure M) := (integral_sub hint2f hint2e).symm
    have hring : ((∫ x, f x ∂(ν₁₁ : Measure M)) - ∫ x, f x ∂(ν₂₁ : Measure M)) -
        ((∫ x, fε x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M)) =
        ((∫ x, f x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₁₁ : Measure M)) -
        ((∫ x, f x ∂(ν₂₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M)) := by ring
    rw [hring, hsub1, hsub2]
    linarith [abs_sub (∫ x, (f x - fε x) ∂(ν₁₁ : Measure M))
      (∫ x, (f x - fε x) ∂(ν₂₁ : Measure M))]
  by_cases hW₂_top : W₂ = ⊤
  · simp [hW₂_top]
  · have hfε_W2 :
        (∫ x, fε x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M) ≤ W₂.toReal := by
      have hI₁ := integral_volumeDensityProbabilityMeasure S (hv₁.contMDiff s₁ hs₁).continuous
        (hv₁.nonneg s₁ hs₁) (hv₁.isProbability s₁ hs₁) fε
      have hI₂ := integral_volumeDensityProbabilityMeasure S (hv₂.contMDiff s₁ hs₁).continuous
        (hv₂.nonneg s₁ hs₁) (hv₂.isProbability s₁ hs₁) fε
      have hJ₁ := integral_volumeDensityProbabilityMeasure S (hv₁.contMDiff s₂ hs₂).continuous
        (hv₁.nonneg s₂ hs₂) (hv₁.isProbability s₂ hs₂) u₂
      have hJ₂ := integral_volumeDensityProbabilityMeasure S (hv₂.contMDiff s₂ hs₂).continuous
        (hv₂.nonneg s₂ hs₂) (hv₂.isProbability s₂ hs₂) u₂
      rw [hI₁, hI₂, ← hpair₁, ← hpair₂, ← hJ₁, ← hJ₂]
      let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
      obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn
        hu₂_lip.continuous.continuousOn
      let u_bol : BoundedOneLipschitz M :=
        { toFun := u₂
          lipschitz := hu₂_lip
          bound := ⟨max C₂ 1, (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le, fun y => by
            have hC2y := hC₂ y (Set.mem_univ y)
            rw [Real.norm_eq_abs] at hC2y
            exact hC2y.trans (le_max_left _ _)⟩ }
      refine (ENNReal.ofReal_le_iff_le_toReal hW₂_top).mp ?_
      have heq : lipschitzIntegralDiff ν₁₂ ν₂₂ u_bol =
          (∫ x, u₂ x ∂(ν₁₂ : Measure M)) - ∫ x, u₂ x ∂(ν₂₂ : Measure M) := rfl
      rw [← heq]
      dsimp only [W₂]; rw [wassersteinOne]
      exact le_iSup (fun g => ENNReal.ofReal (lipschitzIntegralDiff ν₁₂ ν₂₂ g)) u_bol
    have hbd_f : lipschitzIntegralDiff ν₁₁ ν₂₁ f ≤ W₂.toReal + (ε : ℝ) := by
      unfold lipschitzIntegralDiff
      have _ := le_abs_self (((∫ x, f x ∂(ν₁₁ : Measure M)) - ∫ x, f x ∂(ν₂₁ : Measure M)) -
        ((∫ x, fε x ∂(ν₁₁ : Measure M)) - ∫ x, fε x ∂(ν₂₁ : Measure M)))
      linarith [hfε_diff, hfε_W2]
    calc ENNReal.ofReal (lipschitzIntegralDiff ν₁₁ ν₂₁ f)
        ≤ ENNReal.ofReal (W₂.toReal + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hbd_f
      _ = ENNReal.ofReal W₂.toReal + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)
      _ = W₂ + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_toReal hW₂_top, ENNReal.ofReal_coe_nnreal]

/-- **Interior `W_1` monotonicity on `[s₁, s₂] ⊆ D.regular`** from smooth forward-heat
existence (`ForwardHeatSmoothExistsStatement`). -/
private lemma wassersteinOne_le_of_forwardHeatExists_regular [ConnectedSpace M]
    (hfwd : ForwardHeatSmoothExistsStatement (E := E) (H := H) (I := I) (M := M))
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {J : Set ℝ} (_hJ : J ⊆ D.carrier)
    {v₁ v₂ : ℝ → M → ℝ}
    (hv₁ : IsConjHeatDensityOn (I := I) S J v₁) (hv₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) (hle : s₁ ≤ s₂)
    (hIcc_reg : Set.Icc s₁ s₂ ⊆ D.regular) :
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
     wassersteinOne
       (volumeDensityProbabilityMeasure (I := I) S s₁ (v₁ s₁) (hv₁.isProbability s₁ hs₁))
       (volumeDensityProbabilityMeasure (I := I) S s₁ (v₂ s₁) (hv₂.isProbability s₁ hs₁))) ≤
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
     wassersteinOne
       (volumeDensityProbabilityMeasure (I := I) S s₂ (v₁ s₂) (hv₁.isProbability s₂ hs₂))
       (volumeDensityProbabilityMeasure (I := I) S s₂ (v₂ s₂) (hv₂.isProbability s₂ hs₂))) := by
  have hIcc_J : Set.Icc s₁ s₂ ⊆ J := hv₁.ordConnected.out hs₁ hs₂
  let W₂ : ℝ≥0∞ :=
    letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
    wassersteinOne
      (volumeDensityProbabilityMeasure (I := I) S s₂ (v₁ s₂) (hv₁.isProbability s₂ hs₂))
      (volumeDensityProbabilityMeasure (I := I) S s₂ (v₂ s₂) (hv₂.isProbability s₂ hs₂))
  change (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁); _) ≤ W₂
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₁)
  rw [wassersteinOne]
  refine iSup_le fun f => ?_
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_trans (le_iSup (fun g =>
      ENNReal.ofReal (lipschitzIntegralDiff
        (volumeDensityProbabilityMeasure (I := I) S s₁ (v₁ s₁) (hv₁.isProbability s₁ hs₁))
        (volumeDensityProbabilityMeasure (I := I) S s₁ (v₂ s₁) (hv₂.isProbability s₁ hs₁)) g)) f)
      le_self_add
  · have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (by exact_mod_cast hε)
    obtain ⟨fε, hfε_sm, hfε_unif, hfε_lip⟩ := exists_contMDiff_oneLipschitz_approx (I := I)
      (S.base.metric s₁) f hε2
    obtain ⟨u, hu_heat, hu_init, hu_grad⟩ := hfwd D hD S hS s₁ s₂ hlt.le hIcc_reg fε hfε_sm
    have hu₂_lip :
        letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric s₂)
        LipschitzWith 1 (u s₂) :=
      lipschitzWith_of_isHeatOn S hS hlt.le (fun x hx => hIcc_reg ⟨hx.1.le, hx.2.le⟩)
        hu_heat hu_grad (by rw [hu_init]; exact hfε_lip) ⟨hlt.le, le_rfl⟩
    have hcar : Set.Icc s₁ s₂ ⊆ D.carrier := fun x hx => D.regular_subset (hIcc_reg hx)
    have hreg_oo : Set.Ioo s₁ s₂ ⊆ D.regular := fun x hx => hIcc_reg ⟨hx.1.le, hx.2.le⟩
    have hpair₁ := integral_mul_eq_of_heat_conjHeat S hS hlt.le hcar hreg_oo hu_heat hv₁ hIcc_J
    have hpair₂ := integral_mul_eq_of_heat_conjHeat S hS hlt.le hcar hreg_oo hu_heat hv₂ hIcc_J
    rw [hu_init] at hpair₁ hpair₂
    exact wassersteinOne_le_of_smooth_pairing S hv₁ hv₂ hs₁ hs₂ f hfε_sm hfε_unif hu₂_lip
      hpair₁ hpair₂

/-- Shared interior-regularity-to-full-statement reduction: any monotonicity on compact regular
subintervals `[s₁, s₂] ⊆ D'.regular` extends to `[t₁, t₂] ⊆ J'` by endpoint continuity and
hence yields `BamEntropyLem2_7RicciStatement` via `wassersteinOne_conjHeatKernel_le_of_monotone`. -/
private lemma bamEntropy_lem2_7_ricci_of_regular_monotone [ConnectedSpace M]
    (hreg_mono :
      ∀ (D' : RealTimeInterval), D'.IsGenuine →
      ∀ (S' : SolutionOn (I := I) (M := M) D'), IsSolutionOn (I := I) S' →
      ∀ (J' : Set ℝ), J' ⊆ D'.carrier →
      ∀ (w₁ w₂ : ℝ → M → ℝ),
        ∀ (hw₁ : IsConjHeatDensityOn (I := I) S' J' w₁),
        ∀ (hw₂ : IsConjHeatDensityOn (I := I) S' J' w₂),
        ∀ (s₁ : ℝ), ∀ (hs₁ : s₁ ∈ J'), ∀ (s₂ : ℝ), ∀ (hs₂ : s₂ ∈ J'),
        s₁ ≤ s₂ → Set.Icc s₁ s₂ ⊆ D'.regular →
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₁)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₁ s₁) (hw₁.isProbability s₁ hs₁))
             (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₂ s₁)
               (hw₂.isProbability s₁ hs₁))) ≤
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₂)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' s₂ (w₁ s₂) (hw₁.isProbability s₂ hs₂))
             (volumeDensityProbabilityMeasure (I := I) S' s₂ (w₂ s₂)
               (hw₂.isProbability s₂ hs₂)))) :
    BamEntropyLem2_7RicciStatement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ hv₁ hv₂
  have hpart1 :
      ∀ (D' : RealTimeInterval), D'.IsGenuine →
      ∀ (S' : SolutionOn (I := I) (M := M) D'), IsSolutionOn (I := I) S' →
      ∀ (J' : Set ℝ), J' ⊆ D'.carrier →
      ∀ (w₁ w₂ : ℝ → M → ℝ),
        ∀ (hw₁ : IsConjHeatDensityOn (I := I) S' J' w₁),
        ∀ (hw₂ : IsConjHeatDensityOn (I := I) S' J' w₂),
        ∀ (t₁ : ℝ), ∀ (ht₁ : t₁ ∈ J'), ∀ (t₂ : ℝ), ∀ (ht₂ : t₂ ∈ J'), t₁ ≤ t₂ →
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric t₁)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' t₁ (w₁ t₁) (hw₁.isProbability t₁ ht₁))
             (volumeDensityProbabilityMeasure (I := I) S' t₁ (w₂ t₁) (hw₂.isProbability t₁ ht₁))) ≤
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric t₂)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₁ t₂) (hw₁.isProbability t₂ ht₂))
             (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₂ t₂)
               (hw₂.isProbability t₂ ht₂))) := by
    intro D' hD' S' hS' J' hJ' w₁ w₂ hw₁ hw₂ t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hIcc_J : Set.Icc t₁ t₂ ⊆ J' := hw₁.ordConnected.out ht₁ ht₂
      have hIoo_sub_reg : Set.Ioo t₁ t₂ ⊆ D'.regular := by
        intro s hs
        rw [hD'.regular_eq]
        exact mem_interior.mpr ⟨Set.Ioo t₁ t₂, fun x hx => hJ' (hIcc_J ⟨hx.1.le, hx.2.le⟩),
          isOpen_Ioo, hs⟩
      -- Step 1: For every interior point `s₁ ∈ (t₁, t₂)`, `W_1(s₁) ≤ W_1(t₂)` via `s₂ ↗ t₂`.
      have hIoo_le : ∀ s₁, ∀ hs₁ : s₁ ∈ Set.Ioo t₁ t₂,
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₁)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₁ s₁)
               (hw₁.isProbability s₁ (hIcc_J ⟨hs₁.1.le, hs₁.2.le⟩)))
             (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₂ s₁)
               (hw₂.isProbability s₁ (hIcc_J ⟨hs₁.1.le, hs₁.2.le⟩)))) ≤
          (letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric t₂)
           wassersteinOne
             (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₁ t₂) (hw₁.isProbability t₂ ht₂))
             (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₂ t₂)
               (hw₂.isProbability t₂ ht₂))) := by
        intro s₁ hs₁
        refine ENNReal.le_of_forall_pos_le_add ?_
        intro ε hε _
        have hev := eventually_wassersteinOne_conjHeatDensity_le_above (I := I) hD' S' hS' hJ'
          hw₁ hw₂ ht₁ ht₂ hlt hε
        have hev' := hev.filter_mono (nhdsWithin_mono t₂ (Set.Ioo_subset_Ioo_left hs₁.1.le))
        have hne : (𝓝[Set.Ioo s₁ t₂] t₂).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs₁.2.ne]
          exact ⟨hs₁.2.le, le_rfl⟩
        obtain ⟨s₂, hs₂_ev, hs₂_mem⟩ := (hev'.and self_mem_nhdsWithin).exists
        have hs₂_Ioo : s₂ ∈ Set.Ioo t₁ t₂ := ⟨hs₁.1.trans hs₂_mem.1, hs₂_mem.2⟩
        have hs₁_J : s₁ ∈ J' := hIcc_J ⟨hs₁.1.le, hs₁.2.le⟩
        have hs₂_J : s₂ ∈ J' := hIcc_J ⟨hs₂_Ioo.1.le, hs₂_Ioo.2.le⟩
        have hs₁s₂_reg : Set.Icc s₁ s₂ ⊆ D'.regular := fun x hx =>
          hIoo_sub_reg ⟨hs₁.1.trans_le hx.1, hx.2.trans_lt hs₂_mem.2⟩
        have hreg := hreg_mono D' hD' S' hS' J' hJ' w₁ w₂ hw₁ hw₂ s₁ hs₁_J s₂ hs₂_J
          hs₂_mem.1.le hs₁s₂_reg
        exact hreg.trans (hs₂_ev hs₂_J)
      -- Step 2: Pass `s ↓ t₁` along `𝓝[Set.Ioo t₁ t₂] t₁`.
      let W₂ : ℝ≥0∞ :=
        letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric t₂)
        wassersteinOne
          (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₁ t₂) (hw₁.isProbability t₂ ht₂))
          (volumeDensityProbabilityMeasure (I := I) S' t₂ (w₂ t₂) (hw₂.isProbability t₂ ht₂))
      have hlne : (𝓝[Set.Ioo t₁ t₂] t₁).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
        exact ⟨le_rfl, hlt.le⟩
      let : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric t₁)
      rw [wassersteinOne]
      refine iSup_le fun f => ?_
      let ν₁₁ := volumeDensityProbabilityMeasure (I := I) S' t₁ (w₁ t₁) (hw₁.isProbability t₁ ht₁)
      let ν₂₁ := volumeDensityProbabilityMeasure (I := I) S' t₁ (w₂ t₁) (hw₂.isProbability t₁ ht₁)
      set L : ℝ := lipschitzIntegralDiff ν₁₁ ν₂₁ f with hLdef
      have hw₁_cont : ContinuousOn (fun p : ℝ × M => w₁ p.1 p.2) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
        hw₁.jointSmooth.continuousOn.mono (Set.prod_mono hIcc_J Set.Subset.rfl)
      have hw₂_cont : ContinuousOn (fun p : ℝ × M => w₂ p.1 p.2) (Set.Icc t₁ t₂ ×ˢ Set.univ) :=
        hw₂.jointSmooth.continuousOn.mono (Set.prod_mono hIcc_J Set.Subset.rfl)
      have hδ_bound : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (Real.exp (-δ / 2) * L) ≤ W₂ := by
        intro δ hδ
        have hcmp := (eventually_inner_comparison_above (I := I) hD' S' hS' (hJ' ht₁) (hJ' ht₂)
          hlt hδ).filter_mono (nhdsWithin_mono t₁ Set.Ioo_subset_Icc_self)
        have hlim₁ := tendsto_integral_mul_density_right (I := I) hD' S' hS' (hJ' ht₁) (hJ' ht₂)
          hlt hw₁_cont (hw₁.contMDiff t₁ ht₁).continuous (hw₁.nonneg t₁ ht₁)
          f.lipschitz.continuous
        have hlim₂ := tendsto_integral_mul_density_right (I := I) hD' S' hS' (hJ' ht₁) (hJ' ht₂)
          hlt hw₂_cont (hw₂.contMDiff t₁ ht₁).continuous (hw₂.nonneg t₁ ht₁)
          f.lipschitz.continuous
        have hI₁ := integral_volumeDensityProbabilityMeasure S' (hw₁.contMDiff t₁ ht₁).continuous
          (hw₁.nonneg t₁ ht₁) (hw₁.isProbability t₁ ht₁) f
        have hI₂ := integral_volumeDensityProbabilityMeasure S' (hw₂.contMDiff t₁ ht₁).continuous
          (hw₂.nonneg t₁ ht₁) (hw₂.isProbability t₁ ht₁) f
        have hL_eq : L =
            (∫ y, f y * w₁ t₁ y
              ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric t₁)) -
            ∫ y, f y * w₂ t₁ y
              ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric t₁) := by
          rw [hLdef]; unfold lipschitzIntegralDiff; rw [hI₁, hI₂]
        have hlim_diff : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-δ / 2) *
            ((∫ y, f y * w₁ s y
                ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric s)) -
              ∫ y, f y * w₂ s y
                ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric s))))
            (𝓝[Set.Ioo t₁ t₂] t₁)
            (𝓝 (ENNReal.ofReal (Real.exp (-δ / 2) * L))) := by
          rw [hL_eq]
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          exact tendsto_const_nhds.mul (hlim₁.sub hlim₂)
        refine le_of_tendsto hlim_diff ?_
        filter_upwards [self_mem_nhdsWithin, hcmp] with s hs_Ioo hscmp
        have hs_J : s ∈ J' := hIcc_J ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
        have hrev (p : M) (v : TangentSpace I p) :
            (S'.base.metric t₁).inner p v v ≤ Real.exp δ * (S'.base.metric s).inner p v v := by
          have h1 := (hscmp p v).1
          have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc (S'.base.metric t₁).inner p v v
              = Real.exp δ * (Real.exp (-δ) * (S'.base.metric t₁).inner p v v) := by
                rw [← mul_assoc, hexp, one_mul]
            _ ≤ Real.exp δ * (S'.base.metric s).inner p v v :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
        have hsqrt : Real.sqrt (Real.exp δ) = Real.exp (δ / 2) := by
          have hsq : Real.exp δ = Real.exp (δ / 2) * Real.exp (δ / 2) := by
            rw [← Real.exp_add]; ring_nf
          rw [hsq, Real.sqrt_mul_self (Real.exp_pos (δ / 2)).le]
        have hfl_t (a b : M) :
            |f a - f b| ≤ (riemannianEDistOf (I := I) (S'.base.metric t₁) a b).toReal := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul, inducedMetricSpace_dist] using
            f.lipschitz.dist_le_mul a b
        obtain ⟨C, hC0, hCb⟩ := f.bound
        let : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s)
        let f_δ : BoundedOneLipschitz M :=
          { toFun := fun y => Real.exp (-δ / 2) * f y
            lipschitz := by
              refine LipschitzWith.of_dist_le_mul fun a b => ?_
              change |Real.exp (-δ / 2) * f a - Real.exp (-δ / 2) * f b| ≤ 1 * dist a b
              rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le, one_mul]
              have hfl := hfl_t a b
              have hed := DifferentialGeometry.Geometry.riemannianEDistOf_le_sqrt_mul_of_inner_le
                (g := S'.base.metric t₁) (h := S'.base.metric s) (c := Real.exp δ)
                (Real.exp_pos δ) hrev a b
              rw [hsqrt] at hed
              have hfin : ENNReal.ofReal (Real.exp (δ / 2)) *
                  riemannianEDistOf (I := I) (S'.base.metric s) a b ≠ ⊤ :=
                ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ a b)
              have hed_real := ENNReal.toReal_mono hfin hed
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hed_real
              rw [inducedMetricSpace_dist]
              have hexp : Real.exp (-δ / 2) * Real.exp (δ / 2) = 1 := by
                rw [← Real.exp_add, show -δ / 2 + δ / 2 = 0 by ring, Real.exp_zero]
              calc Real.exp (-δ / 2) * |f a - f b|
                  ≤ Real.exp (-δ / 2) * (Real.exp (δ / 2) *
                      (riemannianEDistOf (I := I) (S'.base.metric s) a b).toReal) :=
                    mul_le_mul_of_nonneg_left (hfl.trans hed_real) (Real.exp_pos _).le
                _ = (riemannianEDistOf (I := I) (S'.base.metric s) a b).toReal := by
                    rw [← mul_assoc, hexp, one_mul]
            bound := ⟨Real.exp (-δ / 2) * C, mul_nonneg (Real.exp_pos _).le hC0, fun y => by
              rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_left (hCb y) (Real.exp_pos _).le⟩ }
        let ν₁s := volumeDensityProbabilityMeasure (I := I) S' s (w₁ s) (hw₁.isProbability s hs_J)
        let ν₂s := volumeDensityProbabilityMeasure (I := I) S' s (w₂ s) (hw₂.isProbability s hs_J)
        have hIs₁ := integral_volumeDensityProbabilityMeasure S' (hw₁.contMDiff s hs_J).continuous
          (hw₁.nonneg s hs_J) (hw₁.isProbability s hs_J) f
        have hIs₂ := integral_volumeDensityProbabilityMeasure S' (hw₂.contMDiff s hs_J).continuous
          (hw₂.nonneg s hs_J) (hw₂.isProbability s hs_J) f
        have hdiff_s : lipschitzIntegralDiff ν₁s ν₂s f_δ =
            Real.exp (-δ / 2) *
              ((∫ y, f y * w₁ s y
                  ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric s)) -
                ∫ y, f y * w₂ s y
                  ∂riemannianVolumeMeasure (I := I) (M := M) (S'.base.metric s)) := by
          unfold lipschitzIntegralDiff
          rw [← hIs₁, ← hIs₂]
          change (∫ y, Real.exp (-δ / 2) * f y ∂(ν₁s : Measure M)) -
              ∫ y, Real.exp (-δ / 2) * f y ∂(ν₂s : Measure M) = _
          rw [integral_const_mul, integral_const_mul, mul_sub]
        rw [← hdiff_s]
        have hsup : ENNReal.ofReal (lipschitzIntegralDiff ν₁s ν₂s f_δ) ≤
            wassersteinOne ν₁s ν₂s := by
          rw [wassersteinOne]
          exact le_iSup (fun g => ENNReal.ofReal (lipschitzIntegralDiff ν₁s ν₂s g)) f_δ
        exact hsup.trans (hIoo_le s hs_Ioo)
      have hlim0 : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (-δ / 2) * L)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal L)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have hcont : Continuous (fun δ : ℝ => Real.exp (-δ / 2) * L) := by fun_prop
        simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      exact le_of_tendsto hlim0 (eventually_nhdsWithin_of_forall fun δ hδ => hδ_bound δ hδ)
  refine ⟨hpart1 D hD S hS J hJ v₁ v₂ hv₁ hv₂, fun K hK hsm hpos hmass x₁ x₂ t₀ ht₀ t ht hle => ?_⟩
  exact wassersteinOne_conjHeatKernel_le_of_monotone (I := I) hpart1 hD S hS K hK hsm hpos hmass
    x₁ x₂ ht₀ ht hle

/-- **Conditional Part 1 + Part 2 reduction (`bamEntropy_lem2_7_of_forwardHeatExists`)**:
given smooth forward-heat existence together with endpoint `C¹` gradient regularity on compact
regular subintervals (`ForwardHeatSmoothExistsStatement`), both Part 1 (`W_1` monotonicity along
smooth conjugate heat densities) and Part 2 (`W_1^{g_t}(ν_{x₁,t₀;t}, ν_{x₂,t₀;t}) ≤ d_{t₀}(x₁, x₂)`)
of `BamEntropyLem2_7RicciStatement` hold. -/
theorem bamEntropy_lem2_7_ricci_of_forwardHeatExists [ConnectedSpace M]
    (hfwd : ForwardHeatSmoothExistsStatement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyLem2_7RicciStatement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_lem2_7_ricci_of_regular_monotone (I := I) fun _ hD' S' hS' _J' hJ' _w₁ _w₂ hw₁ hw₂
    _s₁ hs₁ _s₂ hs₂ hle hreg =>
    wassersteinOne_le_of_forwardHeatExists_regular (I := I) hfwd hD' S' hS' hJ' hw₁ hw₂
      hs₁ hs₂ hle hreg

/-- Alias for `bamEntropy_lem2_7_ricci_of_forwardHeatExists` matching
`BamEntropyLem2_7Statement`. -/
theorem bamEntropy_lem2_7_of_forwardHeatExists [ConnectedSpace M]
    (hfwd : ForwardHeatSmoothExistsStatement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyLem2_7Statement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_lem2_7_ricci_of_forwardHeatExists (I := I) hfwd

end Part1Reductions

/-! ## Section 4: Heat-Kernel Forward Flow and Reduction from Heat Kernel Existence -/

section HeatKernelInstantiation

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

local instance instMeasurableSpaceBamLem27_hk : MeasurableSpace M := borel M
local instance instBorelSpaceBamLem27_hk : BorelSpace M := ⟨rfl⟩

/-- Forward heat evolution `u(t, x) := ∫_M K(x, t; y, a) u₀(y) dg_a(y)` of an initial function
`u₀ : M → ℝ` from base time `a`, using the heat kernel `K`. -/
noncomputable def heatKernelFwd
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (K : M → ℝ → M → ℝ → ℝ)
    (a : ℝ) (u₀ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, K x t y a * u₀ y ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)

omit [CompleteSpace E] [IsManifold I 1 M] in
private lemma integral_riemannianVolumeMeasure_lift
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f) :
    ∫ y : M, f y ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ w : BoundarylessLift I M, f (BoundarylessLift.interiorDiffeomorph (I := I) (M := M) w)
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
          (Diffeomorph.pullbackMetricCross g
            (BoundarylessLift.interiorDiffeomorph (I := I) (M := M))) := by
  let L := BoundarylessLift I M
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology E := (𝓘(ℝ, E)).secondCountableTopology
  have hmeas :
      riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L) (Diffeomorph.pullbackMetricCross g Φ) =
        Measure.map (Φ.symm : M → L) (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_pullback_cross g Φ
  rw [hmeas]
  calc ∫ y : M, f y ∂riemannianVolumeMeasure (I := I) (M := M) g
      = ∫ x : M, (f ∘ Φ) (Φ.symm x) ∂riemannianVolumeMeasure (I := I) (M := M) g := by
          simp only [Function.comp_apply, Φ.apply_symm_apply]
    _ = ∫ w : L, (f ∘ Φ) w ∂Measure.map (Φ.symm : M → L)
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
          (integral_map Φ.symm.continuous.aemeasurable
            (hf.comp Φ.continuous).aestronglyMeasurable).symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma contMDiffOn_fderiv_param [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hUo : IsOpen U) {Hfun : V → M → W}
    (hH : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
      (fun q : V × M => Hfun q.1 q.2) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
      (fun q : V × M => fderiv ℝ (fun w : V => Hfun w q.2) q.1) (U ×ˢ Set.univ) := by
  intro ⟨v₀, y₀⟩ ⟨hv₀, _⟩
  let φ := extChartAt I y₀
  let G : V × E → W := fun p => Hfun p.1 (φ.symm p.2)
  have hG_at : ContDiffAt ℝ ∞ G (v₀, φ y₀) := by
    have hsym : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ y₀) :=
      (contMDiffOn_extChartAt_symm (I := I) (x := y₀) _ (mem_extChartAt_target y₀)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) y₀).mem_nhds (mem_extChartAt_target y₀))
    have hcomp : ContMDiffAt 𝓘(ℝ, V × E) (𝓘(ℝ, V).prod I) ∞
        (fun p : V × E => (p.1, φ.symm p.2)) (v₀, φ y₀) :=
      (contDiff_fst.contMDiff.contMDiffAt).prodMk
        (hsym.comp (v₀, φ y₀) contDiff_snd.contMDiff.contMDiffAt)
    have hH_at : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
        (fun q : V × M => Hfun q.1 q.2) (v₀, y₀) :=
      hH.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hv₀, Set.mem_univ _⟩)
    have hleft : φ.symm (φ y₀) = y₀ := φ.left_inv (mem_extChartAt_source y₀)
    have hH_at' : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
        (fun q : V × M => Hfun q.1 q.2) ((v₀, φ y₀).1, φ.symm (φ y₀)) := by
      simpa only [hleft] using hH_at
    exact (hH_at'.comp (v₀, φ y₀) hcomp).contDiffAt
  have hG_diff : ∀ᶠ p : V × E in 𝓝 (v₀, φ y₀), DifferentiableAt ℝ G p := by
    have hG_at1 : ContDiffAt ℝ 1 G (v₀, φ y₀) := hG_at.of_le (by norm_num)
    exact (hG_at1.eventually (by norm_num)).mono fun p hp => hp.differentiableAt one_ne_zero
  have hfG_at : ContDiffAt ℝ ∞
      (fun p : V × E => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ V E)) (v₀, φ y₀) := by
    have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ G) (v₀, φ y₀) := hG_at.fderiv_right (by simp)
    exact (ContinuousLinearMap.compL ℝ V (V × E) W).flip (ContinuousLinearMap.inl ℝ V E)
      |>.contDiff.contDiffAt.comp (v₀, φ y₀) hf1
  have hmap_at : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V × E) ∞
      (fun q : V × M => (q.1, φ q.2)) (v₀, y₀) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := I) (x := y₀)).comp (v₀, y₀) contMDiffAt_snd)
  have htarget_at : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
      (fun q : V × M => (fderiv ℝ G (q.1, φ q.2)).comp (ContinuousLinearMap.inl ℝ V E))
      (v₀, y₀) :=
    hfG_at.contMDiffAt.comp (v₀, y₀) hmap_at
  have hev_src : ∀ᶠ q : V × M in 𝓝 (v₀, y₀), q.2 ∈ φ.source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) y₀)
  have hev_diff : ∀ᶠ q : V × M in 𝓝 (v₀, y₀), DifferentiableAt ℝ G (q.1, φ q.2) :=
    hmap_at.continuousAt.preimage_mem_nhds hG_diff
  refine (htarget_at.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hev_src, hev_diff] with q hq_src hq_diff
  have hG_eq : (fun w : V => Hfun w q.2) = (fun w : V => G (w, φ q.2)) := by
    ext w; dsimp only [G]; rw [φ.left_inv hq_src]
  rw [hG_eq]
  have hclm : (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] E) =
      ContinuousLinearMap.inl ℝ V E :=
    ContinuousLinearMap.ext fun v => by simp
  have hinl : HasFDerivAt (fun w : V => (w, φ q.2)) (ContinuousLinearMap.inl ℝ V E) q.1 :=
    hclm ▸ (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (φ q.2) q.1)
  exact (hq_diff.hasFDerivAt.comp q.1 hinl).fderiv

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma continuousOn_integral_of_contMDiffOn [I.Boundaryless]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [SecondCountableTopology M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {U : Set V} (hUo : IsOpen U) (Hfun : V → M → W)
    (hH : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
      (fun q : V × M => Hfun q.1 q.2) (U ×ˢ Set.univ))
    (u₀ : M → ℝ) (hu₀ : Continuous u₀) :
    ContinuousOn (fun v : V => ∫ y : M, u₀ y • Hfun v y ∂μ) U := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_continuousAt]
  rintro ⟨v₀, hv₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo v₀ hv₀
  have hK_cpct : IsCompact (Metric.closedBall v₀ (r / 2)) :=
    isCompact_closedBall v₀ (r / 2)
  have hK_sub : Metric.closedBall v₀ (r / 2) ⊆ U := fun v hv =>
    hr_sub (lt_of_le_of_lt hv (half_lt_self hr_pos))
  have hcont_prod : ContinuousOn (fun q : V × M => u₀ q.2 • Hfun q.1 q.2) (U ×ˢ Set.univ) :=
    (hu₀.comp continuous_snd).continuousOn.smul hH.continuousOn
  obtain ⟨C, hC⟩ := (hK_cpct.prod isCompact_univ).exists_bound_of_continuousOn
    (hcont_prod.mono (Set.prod_mono hK_sub Set.Subset.rfl))
  have hlim : Tendsto (fun v : V => ∫ y : M, (if v ∈ U then u₀ y • Hfun v y else 0) ∂μ) (𝓝 v₀)
      (𝓝 (∫ y : M, (if v₀ ∈ U then u₀ y • Hfun v₀ y else 0) ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => max C 0)
      ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ U
      · simp only [hv, ↓reduceIte]
        exact ((hcont_prod.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨hv, Set.mem_univ y⟩)).aestronglyMeasurable)
      · simp only [hv, ↓reduceIte]
        exact aestronglyMeasurable_zero
    · exact Filter.eventually_of_mem (Metric.closedBall_mem_nhds v₀ (half_pos hr_pos))
        fun v hv => Filter.Eventually.of_forall fun y => by
          have hvU : v ∈ U := hK_sub hv
          simp only [hvU, ↓reduceIte]
          exact (hC (v, y) ⟨hv, Set.mem_univ y⟩).trans (le_max_left C 0)
    · refine Filter.Eventually.of_forall fun y => ?_
      have hcat := hcont_prod.continuousAt
        ((hUo.prod isOpen_univ).mem_nhds (⟨hv₀, Set.mem_univ y⟩ : (v₀, y) ∈ U ×ˢ Set.univ))
      have h_lim_eq : Tendsto (fun v : V => u₀ y • Hfun v y) (𝓝 v₀)
          (𝓝 (if v₀ ∈ U then u₀ y • Hfun v₀ y else 0)) := by
        simp only [hv₀, ↓reduceIte]
        exact hcat.tendsto.comp (continuousAt_id.prodMk continuousAt_const)
      refine h_lim_eq.congr' ?_
      filter_upwards [hUo.mem_nhds hv₀] with v hv
      simp only [hv, ↓reduceIte]
  have hlim_eq : Tendsto (fun v : V => ∫ y : M, u₀ y • Hfun v y ∂μ) (𝓝 v₀)
      (𝓝 (∫ y : M, u₀ y • Hfun v₀ y ∂μ)) := by
    have hG0 : (∫ y : M, (if v₀ ∈ U then u₀ y • Hfun v₀ y else 0) ∂μ) =
        ∫ y : M, u₀ y • Hfun v₀ y ∂μ := by
      congr 1; ext y; simp [hv₀]
    rw [← hG0]
    refine hlim.congr' ?_
    filter_upwards [hUo.mem_nhds hv₀] with v hv
    congr 1; ext y; simp [hv]
  exact hlim_eq.comp continuousAt_subtype_val

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma contDiffOn_integral_of_contMDiffOn_sameUniv [I.Boundaryless]
    {V : Type uE} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [SecondCountableTopology M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {U : Set V} (hUo : IsOpen U) :
    ∀ (m : ℕ) {W : Type uE} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (Hfun : V → M → W),
      ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
        (fun q : V × M => Hfun q.1 q.2) (U ×ˢ Set.univ) →
      ∀ (u₀ : M → ℝ), Continuous u₀ →
        ContDiffOn ℝ m (fun v : V => ∫ y : M, u₀ y • Hfun v y ∂μ) U
  | 0, W, _, _, Hfun, hH, u₀, hu₀ => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_integral_of_contMDiffOn μ hUo Hfun hH u₀ hu₀
  | m + 1, W, _, _, Hfun, hH, u₀, hu₀ => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hUo.uniqueDiffOn]
    let H' : V → M → (V →L[ℝ] W) := fun v y => fderiv ℝ (fun w : V => Hfun w y) v
    have hH' : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
        (fun q : V × M => H' q.1 q.2) (U ×ˢ Set.univ) :=
      contMDiffOn_fderiv_param hUo hH
    have hF_cont : ContinuousOn (fun q : V × M => u₀ q.2 • Hfun q.1 q.2) (U ×ˢ Set.univ) :=
      (hu₀.comp continuous_snd).continuousOn.smul hH.continuousOn
    have hF'_cont : ContinuousOn (fun q : V × M => u₀ q.2 • H' q.1 q.2) (U ×ˢ Set.univ) :=
      (hu₀.comp continuous_snd).continuousOn.smul hH'.continuousOn
    have hderiv_pt (v : V) (hv : v ∈ U) :
        HasFDerivAt (fun w : V => ∫ y : M, u₀ y • Hfun w y ∂μ)
          (∫ y : M, u₀ y • H' v y ∂μ) v := by
      refine hasFDerivAt_integral_compactOn μ hUo (fun w y => u₀ y • Hfun w y)
        (fun w y => u₀ y • H' w y) hF_cont hF'_cont (fun w hw y => ?_) v hv
      have hmd : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) ∞
          (fun q : V × M => Hfun q.1 q.2) (w, y) :=
        hH.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hw, Set.mem_univ y⟩)
      have hdiff_w : DifferentiableAt ℝ (fun w' : V => Hfun w' y) w :=
        (ContMDiffAt.comp w hmd (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
          |>.differentiableAt (by simp)
      exact hdiff_w.hasFDerivAt.const_smul (u₀ y)
    refine ⟨fun v hv => (hderiv_pt v hv).differentiableAt.differentiableWithinAt,
      fun hω => by simp at hω, ?_⟩
    have hih := contDiffOn_integral_of_contMDiffOn_sameUniv μ hUo m H' hH' u₀ hu₀
    refine hih.congr fun v hv => ?_
    rw [fderivWithin_of_isOpen hUo hv, (hderiv_pt v hv).fderiv]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 1 M] [SigmaCompactSpace M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
private lemma contDiffOn_integral_of_contMDiffOn_real [I.Boundaryless]
    {V : Type uE} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [SecondCountableTopology M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {U : Set V} (hUo : IsOpen U) (m : ℕ) (Hfun : V → M → ℝ)
    (hH : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : V × M => Hfun q.1 q.2) (U ×ˢ Set.univ))
    (u₀ : M → ℝ) (hu₀ : Continuous u₀) :
    ContDiffOn ℝ m (fun v : V => ∫ y : M, u₀ y • Hfun v y ∂μ) U := by
  cases m with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_integral_of_contMDiffOn μ hUo Hfun hH u₀ hu₀
  | succ m =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hUo.uniqueDiffOn]
    let H' : V → M → (V →L[ℝ] ℝ) := fun v y => fderiv ℝ (fun w : V => Hfun w y) v
    have hH' : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V →L[ℝ] ℝ) ∞
        (fun q : V × M => H' q.1 q.2) (U ×ˢ Set.univ) :=
      contMDiffOn_fderiv_param hUo hH
    have hF_cont : ContinuousOn (fun q : V × M => u₀ q.2 • Hfun q.1 q.2) (U ×ˢ Set.univ) :=
      (hu₀.comp continuous_snd).continuousOn.smul hH.continuousOn
    have hF'_cont : ContinuousOn (fun q : V × M => u₀ q.2 • H' q.1 q.2) (U ×ˢ Set.univ) :=
      (hu₀.comp continuous_snd).continuousOn.smul hH'.continuousOn
    have hderiv_pt (v : V) (hv : v ∈ U) :
        HasFDerivAt (fun w : V => ∫ y : M, u₀ y • Hfun w y ∂μ)
          (∫ y : M, u₀ y • H' v y ∂μ) v := by
      refine hasFDerivAt_integral_compactOn μ hUo (fun w y => u₀ y • Hfun w y)
        (fun w y => u₀ y • H' w y) hF_cont hF'_cont (fun w hw y => ?_) v hv
      have hmd : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : V × M => Hfun q.1 q.2) (w, y) :=
        hH.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hw, Set.mem_univ y⟩)
      have hdiff_w : DifferentiableAt ℝ (fun w' : V => Hfun w' y) w :=
        (ContMDiffAt.comp w hmd (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
          |>.differentiableAt (by simp)
      exact hdiff_w.hasFDerivAt.const_smul (u₀ y)
    refine ⟨fun v hv => (hderiv_pt v hv).differentiableAt.differentiableWithinAt,
      fun hω => by simp at hω, ?_⟩
    have hih := contDiffOn_integral_of_contMDiffOn_sameUniv μ hUo m H' hH' u₀ hu₀
    refine hih.congr fun v hv => ?_
    rw [fderivWithin_of_isOpen hUo hv, (hderiv_pt v hv).fderiv]

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- **Unconditional smoothness of the forward heat kernel flow**:
for `a ∈ D.regular`, `u₀ : M → ℝ` continuous, and open `U ⊆ D.regular ∩ Set.Ioi a`,
`(t, x) ↦ heatKernelFwd S K a u₀ t x` is `C^∞` on `U ×ˢ Set.univ`. -/
theorem heatKernelFwd_contMDiffOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {K : M → ℝ → M → ℝ → ℝ} (hsm : IsHeatKernelSmooth (I := I) D K)
    {a : ℝ} (ha : a ∈ D.regular) {u₀ : M → ℝ} (hu₀ : Continuous u₀)
    {U : Set ℝ} (hUo : IsOpen U) (hU_reg : U ⊆ D.regular) (hU_gt : ∀ t ∈ U, a < t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => heatKernelFwd (I := I) S K a u₀ q.1 q.2) (U ×ˢ Set.univ) := by
  let L := BoundarylessLift I M
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : SecondCountableTopology E := (𝓘(ℝ, E)).secondCountableTopology
  let : SecondCountableTopology L := ChartedSpace.secondCountable_of_sigmaCompact E L
  let gLa := Diffeomorph.pullbackMetricCross (S.base.metric a) Φ
  let μLa := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L) gLa
  let : IsFiniteMeasure μLa :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓘(ℝ, E)) gLa
  have heq_fwd (t : ℝ) (x : M) (ht : t ∈ U) :
      heatKernelFwd (I := I) S K a u₀ t x =
        ∫ w : L, (u₀ (Φ w)) * K x t (Φ w) a ∂μLa := by
    have hK_cont : Continuous fun y : M => K x t y a * u₀ y := by
      have hmap : ContMDiff I ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
          (fun y : M => ((t, x), (a, y))) :=
        (contMDiff_const.prodMk contMDiff_const).prodMk (contMDiff_const.prodMk contMDiff_id)
      exact ((hsm.jointSmooth_all.comp_contMDiff hmap
        fun _ => ⟨ha, hU_reg ht, hU_gt t ht⟩).continuous).mul hu₀
    unfold heatKernelFwd
    rw [integral_riemannianVolumeMeasure_lift (S.base.metric a) _ hK_cont]
    congr 1; ext w; ring
  suffices hL : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × L => ∫ w : L, (u₀ (Φ w)) * K (Φ q.2) q.1 (Φ w) a ∂μLa)
      (U ×ˢ Set.univ) by
    intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    have hL_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × L => ∫ w : L, (u₀ (Φ w)) * K (Φ q.2) q.1 (Φ w) a ∂μLa)
        (t₀, Φ.symm x₀) :=
      hL.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨ht₀, Set.mem_univ (Φ.symm x₀)⟩)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (q.1, Φ.symm q.2)) (t₀, x₀) :=
      contMDiffAt_fst.prodMk (Φ.symm.contMDiff.contMDiffAt.comp (t₀, x₀) contMDiffAt_snd)
    have htarget := hL_at.comp (t₀, x₀) hcomp
    refine (htarget.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have hevU : ∀ᶠ q : ℝ × M in 𝓝 (t₀, x₀), q.1 ∈ U :=
      continuousAt_fst.preimage_mem_nhds (hUo.mem_nhds ht₀)
    filter_upwards [hevU] with q hq
    simp only [Function.comp_apply, Φ.apply_symm_apply, heq_fwd q.1 q.2 hq]
  intro ⟨t₀, z₀⟩ ⟨ht₀, _⟩
  let φ := extChartAt 𝓘(ℝ, E) z₀
  let Vdom : Set (ℝ × E) := U ×ˢ φ.target
  have hVdom_open : IsOpen Vdom := hUo.prod (isOpen_extChartAt_target z₀)
  let Hfun : (ℝ × E) → L → ℝ := fun p w => K (Φ (φ.symm p.2)) p.1 (Φ w) a
  have hH_sm : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × E) × L => Hfun q.1 q.2) (Vdom ×ˢ Set.univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, E))
        ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (fun q : (ℝ × E) × L => ((q.1.1, Φ (φ.symm q.1.2)), (a, Φ q.2)))
        (Vdom ×ˢ Set.univ) := by
      have hfst1 : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun q : (ℝ × E) × L => q.1.1) (Vdom ×ˢ Set.univ) :=
        contDiff_fst.contMDiff.comp_contMDiffOn contMDiffOn_fst
      have hsnd1 : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun q : (ℝ × E) × L => q.1.2) (Vdom ×ˢ Set.univ) :=
        contDiff_snd.contMDiff.comp_contMDiffOn contMDiffOn_fst
      have hsymm : ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, E)) I ∞
          (fun q : (ℝ × E) × L => Φ (φ.symm q.1.2)) (Vdom ×ˢ Set.univ) :=
        Φ.contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := z₀)).comp hsnd1
            fun q hq => hq.1.2)
      exact (hfst1.prodMk hsymm).prodMk
        (contMDiffOn_const.prodMk (Φ.contMDiff.comp contMDiff_snd).contMDiffOn)
    refine hsm.jointSmooth_all.comp hmap fun q hq => ?_
    exact ⟨ha, hU_reg hq.1.1, hU_gt q.1.1 hq.1.1⟩
  have hCD : ContDiffOn ℝ ∞ (fun p : ℝ × E => ∫ w : L, (u₀ (Φ w)) • Hfun p w ∂μLa) Vdom := by
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_integral_of_contMDiffOn_real (I := 𝓘(ℝ, E)) μLa hVdom_open m Hfun hH_sm
      (fun w => u₀ (Φ w)) (hu₀.comp Φ.continuous)
  have hCD_at : ContDiffAt ℝ ∞
      (fun p : ℝ × E => ∫ w : L, (u₀ (Φ w)) * Hfun p w ∂μLa) (t₀, φ z₀) := by
    simpa only [smul_eq_mul] using
      hCD.contDiffAt (hVdom_open.mem_nhds ⟨ht₀, mem_extChartAt_target z₀⟩)
  have hchart_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × L => (q.1, φ q.2)) (t₀, z₀) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := z₀)).comp (t₀, z₀) contMDiffAt_snd)
  have htarget := hCD_at.contMDiffAt.comp (t₀, z₀) hchart_at
  refine (htarget.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hev : ∀ᶠ q : ℝ × L in 𝓝 (t₀, z₀), q.2 ∈ φ.source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) z₀)
  filter_upwards [hev] with q hq
  congr 1; ext w
  dsimp only [Hfun]
  rw [φ.left_inv hq]

/-- **Unconditional heat equation for `heatKernelFwd`**:
for `a ∈ D.regular`, `u₀ : M → ℝ` continuous, and `t ∈ D.regular` with `a < t`,
`∂_t (heatKernelFwd S K a u₀) = Δ_{g(t)} (heatKernelFwd S K a u₀)`. -/
theorem heatKernelFwd_isHeat
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    {a : ℝ} (ha : a ∈ D.regular) {u₀ : M → ℝ} (hu₀ : Continuous u₀)
    {t : ℝ} (ht : t ∈ D.regular) (hat : a < t) (x : M) :
    HasDerivAt (fun s => heatKernelFwd (I := I) S K a u₀ s x)
      (laplacianAt (I := I) (flowG (I := I) S) t
        (heatKernelFwd (I := I) S K a u₀ t) x) t := by
  let L := BoundarylessLift I M
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : SecondCountableTopology E := (𝓘(ℝ, E)).secondCountableTopology
  let : SecondCountableTopology L := ChartedSpace.secondCountable_of_sigmaCompact E L
  let gLa := Diffeomorph.pullbackMetricCross (S.base.metric a) Φ
  let μLa := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := L) gLa
  let : IsFiniteMeasure μLa :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := 𝓘(ℝ, E)) gLa
  let U : Set ℝ := D.regular ∩ Set.Ioi a
  have hUo : IsOpen U := D.regular_isOpen.inter isOpen_Ioi
  have htU : t ∈ U := ⟨ht, hat⟩
  have hu_sm := heatKernelFwd_contMDiffOn S hsm ha hu₀ hUo (fun _ h => h.1) (fun _ h => h.2)
  have hu_slice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (heatKernelFwd (I := I) S K a u₀ t) :=
    contMDiff_slice_of_open hUo hu_sm htU
  have heq_fwd (s : ℝ) (hs : s ∈ U) (x' : M) :
      heatKernelFwd (I := I) S K a u₀ s x' =
        ∫ w : L, u₀ (Φ w) * K x' s (Φ w) a ∂μLa := by
    have hK_cont : Continuous fun y : M => K x' s y a * u₀ y :=
      ((hK.sliceSmooth_right x' s (D.regular_subset hs.1) a (D.regular_subset ha)
        hs.2).continuous).mul hu₀
    unfold heatKernelFwd
    rw [integral_riemannianVolumeMeasure_lift (S.base.metric a) _ hK_cont]
    congr 1; ext w; ring
  -- Part 1: Differentiate in `t` under the integral on `μLa`.
  have hdt : HasDerivAt (fun s => heatKernelFwd (I := I) S K a u₀ s x)
      (∫ w : L, u₀ (Φ w) * deriv (fun s => K x s (Φ w) a) t ∂μLa) t := by
    let Htime : ℝ → L → ℝ := fun s w => K x s (Φ w) a
    have hHtime_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × L => Htime q.1 q.2) (U ×ˢ Set.univ) := by
      have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
          (fun q : ℝ × L => ((q.1, x), (a, Φ q.2))) (U ×ˢ Set.univ) :=
        (contMDiffOn_fst.prodMk contMDiffOn_const).prodMk
          (contMDiffOn_const.prodMk (Φ.contMDiff.comp contMDiff_snd).contMDiffOn)
      refine hsm.jointSmooth_all.comp hmap fun q hq => ?_
      exact ⟨ha, hq.1.1, hq.1.2⟩
    let Htime' := fun s w => fderiv ℝ (fun r => Htime r w) s
    have hHtime'_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
        (fun q : ℝ × L => Htime' q.1 q.2) (U ×ˢ Set.univ) :=
      contMDiffOn_fderiv_param (I := 𝓘(ℝ, E)) (M := L) hUo hHtime_sm
    have hF_cont : ContinuousOn (fun q : ℝ × L => (u₀ (Φ q.2)) • Htime q.1 q.2)
        (U ×ˢ Set.univ) :=
      ((hu₀.comp Φ.continuous).comp continuous_snd).continuousOn.smul hHtime_sm.continuousOn
    have hF'_cont : ContinuousOn
        (fun q : ℝ × L => (u₀ (Φ q.2)) • Htime' q.1 q.2) (U ×ˢ Set.univ) :=
      ((hu₀.comp Φ.continuous).comp continuous_snd).continuousOn.smul hHtime'_sm.continuousOn
    have hfderiv := hasFDerivAt_integral_compactOn μLa hUo (fun s w => u₀ (Φ w) • Htime s w)
      (fun s w => u₀ (Φ w) • Htime' s w) hF_cont hF'_cont (fun s hs w => by
        have hmd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × L => Htime q.1 q.2) (s, w) :=
          hHtime_sm.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ w⟩)
        have hdiff : DifferentiableAt ℝ (fun r => Htime r w) s :=
          (ContMDiffAt.comp s hmd
            (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
        exact hdiff.hasFDerivAt.const_smul (u₀ (Φ w))) t htU
    have h1 := hfderiv.hasDerivAt
    have hev_eq : (fun s => heatKernelFwd (I := I) S K a u₀ s x) =ᶠ[𝓝 t]
        fun s => ∫ w : L, u₀ (Φ w) • Htime s w ∂μLa := by
      filter_upwards [hUo.mem_nhds htU] with s hs
      simpa only [Htime, smul_eq_mul] using heq_fwd s hs x
    refine (h1.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    have hIntT : Integrable (fun w : L => u₀ (Φ w) • Htime' t w) μLa :=
      (hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun w => ⟨htU, Set.mem_univ w⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hIntT]
    rfl
  -- Part 2: Compute `laplacianAt` via `BoundarylessLift` + `laplacian_comp_extChartAt`.
  let z := Φ.symm x
  have hΦz : Φ z = x := Φ.apply_symm_apply x
  let gLt := Diffeomorph.pullbackMetricCross (S.base.metric t) Φ
  have hlap_pull :
      laplacianAt (I := I) (flowG (I := I) S) t (heatKernelFwd (I := I) S K a u₀ t) x =
        laplacian (leviCivitaConnection gLt) gLt
          (fun z' => heatKernelFwd (I := I) S K a u₀ t (Φ z')) z := by
    rw [← hΦz]; unfold laplacianAt
    exact (laplacian_pullbackCross (S.base.metric t) Φ
      (hu_slice.contMDiffAt.of_le (by decide))).symm
  let φ := extChartAt 𝓘(ℝ, E) z
  let V : Set E := φ.target
  have hVo : IsOpen V := isOpen_extChartAt_target z
  let uE : E → ℝ := fun e => heatKernelFwd (I := I) S K a u₀ t (Φ (φ.symm e))
  let Hx : E → L → ℝ := fun e w => K (Φ (φ.symm e)) t (Φ w) a
  have hHx_sm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : E × L => Hx q.1 q.2) (V ×ˢ Set.univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (fun q : E × L => ((t, Φ (φ.symm q.1)), (a, Φ q.2))) (V ×ˢ Set.univ) := by
      refine (contMDiffOn_const.prodMk ?_).prodMk
          (contMDiffOn_const.prodMk (Φ.contMDiff.comp contMDiff_snd).contMDiffOn)
      refine Φ.contMDiff.comp_contMDiffOn ?_
      exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := z)).comp
        contMDiffOn_fst (fun q hq => hq.1)
    exact hsm.jointSmooth_all.comp hmap fun _ _ => ⟨ha, ht, hat⟩
  let Hx' : E → L → (E →L[ℝ] ℝ) := fun e w => fderiv ℝ (fun e' => Hx e' w) e
  let Hx'' : E → L → (E →L[ℝ] (E →L[ℝ] ℝ)) := fun e w => fderiv ℝ (fun e' => Hx' e' w) e
  have hHx'_sm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun q : E × L => Hx' q.1 q.2) (V ×ˢ Set.univ) :=
    contMDiffOn_fderiv_param (I := 𝓘(ℝ, E)) (M := L) hVo hHx_sm
  have hHx''_sm : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ)) ∞
      (fun q : E × L => Hx'' q.1 q.2) (V ×ˢ Set.univ) :=
    contMDiffOn_fderiv_param (I := 𝓘(ℝ, E)) (M := L) hVo hHx'_sm
  have hFx_cont : ContinuousOn (fun q : E × L => u₀ (Φ q.2) • Hx q.1 q.2) (V ×ˢ Set.univ) :=
    ((hu₀.comp Φ.continuous).comp continuous_snd).continuousOn.smul hHx_sm.continuousOn
  have hFx'_cont : ContinuousOn (fun q : E × L => u₀ (Φ q.2) • Hx' q.1 q.2) (V ×ˢ Set.univ) :=
    ((hu₀.comp Φ.continuous).comp continuous_snd).continuousOn.smul hHx'_sm.continuousOn
  have hFx''_cont : ContinuousOn (fun q : E × L => u₀ (Φ q.2) • Hx'' q.1 q.2) (V ×ˢ Set.univ) :=
    ((hu₀.comp Φ.continuous).comp continuous_snd).continuousOn.smul hHx''_sm.continuousOn
  have huE_eq (e : E) : uE e = ∫ w : L, u₀ (Φ w) • Hx e w ∂μLa := by
    simpa only [Hx, smul_eq_mul] using heq_fwd t htU (Φ (φ.symm e))
  have hF1 (e : E) (he : e ∈ V) :
      HasFDerivAt uE (∫ w : L, u₀ (Φ w) • Hx' e w ∂μLa) e := by
    rw [show uE = fun e' => ∫ w : L, u₀ (Φ w) • Hx e' w ∂μLa from funext huE_eq]
    refine hasFDerivAt_integral_compactOn μLa hVo (fun e' w => u₀ (Φ w) • Hx e' w)
      (fun e' w => u₀ (Φ w) • Hx' e' w) hFx_cont hFx'_cont (fun e' he' w => by
        have hmd : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
            (fun q : E × L => Hx q.1 q.2) (e', w) :=
          hHx_sm.contMDiffAt ((hVo.prod isOpen_univ).mem_nhds ⟨he', Set.mem_univ w⟩)
        exact ((ContMDiffAt.comp e' hmd
          (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
            (by simp)).hasFDerivAt.const_smul (u₀ (Φ w))) e he
  have hF2 (e : E) (he : e ∈ V) :
      HasFDerivAt (fderiv ℝ uE) (∫ w : L, u₀ (Φ w) • Hx'' e w ∂μLa) e := by
    have heq_on : ∀ᶠ e' in 𝓝 e, fderiv ℝ uE e' = ∫ w : L, u₀ (Φ w) • Hx' e' w ∂μLa := by
      filter_upwards [hVo.mem_nhds he] with e' he'
      exact (hF1 e' he').fderiv
    refine HasFDerivAt.congr_of_eventuallyEq ?_ heq_on
    refine hasFDerivAt_integral_compactOn μLa hVo (fun e' w => u₀ (Φ w) • Hx' e' w)
      (fun e' w => u₀ (Φ w) • Hx'' e' w) hFx'_cont hFx''_cont (fun e' he' w => by
        have hmd : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
            (fun q : E × L => Hx' q.1 q.2) (e', w) :=
          hHx'_sm.contMDiffAt ((hVo.prod isOpen_univ).mem_nhds ⟨he', Set.mem_univ w⟩)
        exact ((ContMDiffAt.comp e' hmd
          (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
            (by simp)).hasFDerivAt.const_smul (u₀ (Φ w))) e he
  have hz_src : z ∈ (chartAt E z).source := mem_chart_source E z
  have hw₀_V : φ z ∈ V := mem_extChartAt_target z
  have huE_inf : ContDiffAt ℝ ∞ uE (φ z) := by
    have huL_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun z' => heatKernelFwd (I := I) S K a u₀ t (Φ z')) z :=
      (hu_slice.comp Φ.contMDiff).contMDiffAt
    have hsym_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (φ z) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := z) _ hw₀_V).contMDiffAt
        (hVo.mem_nhds hw₀_V)
    have hleft : φ.symm (φ z) = z := φ.left_inv (mem_extChartAt_source z)
    have huL_at' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun z' => heatKernelFwd (I := I) S K a u₀ t (Φ z')) (φ.symm (φ z)) := by
      simpa only [hleft] using huL_at
    exact (huL_at'.comp (φ z) hsym_at).contDiffAt
  have huE_sm : ContDiffAt ℝ 2 uE (φ z) :=
    huE_inf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have huE_congr : (uE ∘ φ) =ᶠ[𝓝 z] (fun z' => heatKernelFwd (I := I) S K a u₀ t (Φ z')) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) z] with z' hz'
    simp only [Function.comp_apply, uE, φ.left_inv hz']
  have hlap_uE :
      laplacian (leviCivitaConnection gLt) gLt
          (fun z' => heatKernelFwd (I := I) S K a u₀ t (Φ z')) z =
        laplacian (leviCivitaConnection gLt) gLt (uE ∘ φ) z :=
    laplacian_congr_of_eventuallyEq (leviCivitaConnection gLt) gLt
      (hu_slice.comp Φ.contMDiff).contMDiffAt
      (huE_inf.contMDiffAt.comp z (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := z)))
      huE_congr.symm
  have hlap_uE_coord := laplacian_comp_extChartAt (I := 𝓘(ℝ, E)) gLt z hz_src huE_sm
  have hφ_eq : extChartAt 𝓘(ℝ, E) z = φ := rfl
  rw [hφ_eq] at hlap_uE_coord
  let IntFx' : Integrable (fun w : L => u₀ (Φ w) • Hx' (φ z) w) μLa :=
    (hFx'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun w => ⟨hw₀_V, Set.mem_univ w⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let IntFx'' : Integrable (fun w : L => u₀ (Φ w) • Hx'' (φ z) w) μLa :=
    (hFx''_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun w => ⟨hw₀_V, Set.mem_univ w⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hf1_eq (k : Fin (Module.finrank ℝ E)) :
      fderiv ℝ uE (φ z) (chartModelBasis E k) =
        ∫ w : L, u₀ (Φ w) * Hx' (φ z) w (chartModelBasis E k) ∂μLa := by
    rw [(hF1 (φ z) hw₀_V).fderiv, ContinuousLinearMap.integral_apply IntFx']
    rfl
  have hf2_eq (i j : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fderiv ℝ uE) (φ z) (chartModelBasis E i) (chartModelBasis E j) =
        ∫ w : L, u₀ (Φ w) * Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j) ∂μLa := by
    rw [(hF2 (φ z) hw₀_V).fderiv, ContinuousLinearMap.integral_apply IntFx'']
    have hInt_i : Integrable
        (fun w : L => (u₀ (Φ w) • Hx'' (φ z) w) (chartModelBasis E i)) μLa := by
      have hc : Continuous fun w : L => (u₀ (Φ w) • Hx'' (φ z) w) (chartModelBasis E i) :=
        (hFx''_cont.comp_continuous (continuous_const.prodMk continuous_id)
          (fun w => ⟨hw₀_V, Set.mem_univ w⟩)).clm_apply continuous_const
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ContinuousLinearMap.integral_apply hInt_i]
    rfl
  have hterm (w : L) :
      laplacian (leviCivitaConnection gLt) gLt (fun z' => K (Φ z') t (Φ w) a) z =
        deriv (fun s => K x s (Φ w) a) t := by
    have hsm_w := hK.sliceSmooth_left (Φ w) a (D.regular_subset ha) t (D.regular_subset ht) hat
    have hpull_w :
        laplacian (leviCivitaConnection gLt) gLt (fun z' => K (Φ z') t (Φ w) a) z =
          laplacianAt (I := I) (flowG (I := I) S) t (fun x' => K x' t (Φ w) a) x := by
      rw [← hΦz]; unfold laplacianAt
      change
        laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
          (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ)
          ((fun x' => K x' t (Φ w) a) ∘ Φ) z =
        laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t)
          (fun x' => K x' t (Φ w) a) (Φ z)
      exact laplacian_pullbackCross (S.base.metric t) Φ (hsm_w.contMDiffAt.of_le (by decide))
    rw [hpull_w]
    exact (hK.heat_eq_regular (Φ w) (D.regular_subset ha) ht hat x).deriv.symm
  have hlap_eq :
      laplacianAt (I := I) (flowG (I := I) S) t (heatKernelFwd (I := I) S K a u₀ t) x =
        ∫ w : L, u₀ (Φ w) * deriv (fun s => K x s (Φ w) a) t ∂μLa := by
    rw [hlap_pull, hlap_uE, hlap_uE_coord]
    have hterm' (w : L) :
        deriv (fun s => K x s (Φ w) a) t =
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
              (Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j) -
                ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (I := 𝓘(ℝ, E)) gLt z i j k (φ z) *
                  Hx' (φ z) w (chartModelBasis E k)) := by
      rw [← hterm w]
      have hk_congr : ((fun e => Hx e w) ∘ φ) =ᶠ[𝓝 z] (fun z' => K (Φ z') t (Φ w) a) := by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) z] with z' hz'
        simp only [Function.comp_apply, Hx, φ.left_inv hz']
      have hsm_w := hK.sliceSmooth_left (Φ w) a (D.regular_subset ha) t (D.regular_subset ht) hat
      have hkw_inf : ContDiffAt ℝ ∞ (fun e => Hx e w) (φ z) := by
        have hmd : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
            (fun q : E × L => Hx q.1 q.2) (φ z, w) :=
          hHx_sm.contMDiffAt ((hVo.prod isOpen_univ).mem_nhds ⟨hw₀_V, Set.mem_univ w⟩)
        exact (ContMDiffAt.comp (φ z) hmd (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
      have hkw_sm : ContDiffAt ℝ 2 (fun e => Hx e w) (φ z) :=
        hkw_inf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hlap_congr :
          laplacian (leviCivitaConnection gLt) gLt (fun z' => K (Φ z') t (Φ w) a) z =
            laplacian (leviCivitaConnection gLt) gLt ((fun e => Hx e w) ∘ φ) z :=
        laplacian_congr_of_eventuallyEq (leviCivitaConnection gLt) gLt
          (hsm_w.comp Φ.contMDiff).contMDiffAt
          (hkw_inf.contMDiffAt.comp z (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := z)))
          hk_congr.symm
      rw [hlap_congr]
      exact laplacian_comp_extChartAt (I := 𝓘(ℝ, E)) gLt z hz_src hkw_sm
    simp_rw [hf1_eq, hf2_eq, hterm']
    have hint1 (k : Fin (Module.finrank ℝ E)) :
        Integrable (fun w : L => u₀ (Φ w) * Hx' (φ z) w (chartModelBasis E k)) μLa := by
      have hc : Continuous fun w : L => u₀ (Φ w) * Hx' (φ z) w (chartModelBasis E k) :=
        (hu₀.comp Φ.continuous).mul ((continuous_id.clm_apply continuous_const).comp
          (hHx'_sm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
            (fun w => ⟨hw₀_V, Set.mem_univ w⟩)))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 (i j : Fin (Module.finrank ℝ E)) :
        Integrable (fun w : L =>
          u₀ (Φ w) * Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j)) μLa := by
      have hc : Continuous fun w : L =>
          u₀ (Φ w) * Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j) :=
        (hu₀.comp Φ.continuous).mul ((continuous_id.clm_apply continuous_const).comp
          ((continuous_id.clm_apply continuous_const).comp
            (hHx''_sm.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
              (fun w => ⟨hw₀_V, Set.mem_univ w⟩))))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    symm
    have hsplit (w : L) :
        u₀ (Φ w) *
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
              (Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j) -
                ∑ k : Fin (Module.finrank ℝ E), chartChristoffel (I := 𝓘(ℝ, E)) gLt z i j k (φ z) *
                  Hx' (φ z) w (chartModelBasis E k)) =
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
                (u₀ (Φ w) * Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j)) -
              chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
                ∑ k : Fin (Module.finrank ℝ E),
                  chartChristoffel (I := 𝓘(ℝ, E)) gLt z i j k (φ z) *
                    (u₀ (Φ w) * Hx' (φ z) w (chartModelBasis E k))) := by
      simp only [Finset.mul_sum, mul_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hsplit]
    have h_int_ij (i j : Fin (Module.finrank ℝ E)) :
        Integrable (fun w : L =>
          chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
              (u₀ (Φ w) * Hx'' (φ z) w (chartModelBasis E i) (chartModelBasis E j)) -
            chartInvGramOnE (I := 𝓘(ℝ, E)) gLt z i j (φ z) *
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := 𝓘(ℝ, E)) gLt z i j k (φ z) *
                  (u₀ (Φ w) * Hx' (φ z) w (chartModelBasis E k))) μLa :=
      ((hint2 i j).const_mul _).sub
        ((integrable_finsetSum Finset.univ fun k _ => (hint1 k).const_mul _).const_mul _)
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => h_int_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => h_int_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_sub ((hint2 i j).const_mul _)
      ((integrable_finsetSum Finset.univ fun k _ => (hint1 k).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ => (hint1 k).const_mul _, mul_sub]
    congr 2
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [hlap_eq]
  exact hdt

/-- **Unconditional pairing for `heatKernelFwd`**:
for `a < b` with `[a, b] ⊆ D.carrier`, `[a, b] ⊆ D.regular` (or `(a, b) ⊆ D.regular` and
`a, b ∈ D.regular`), `IsHeatKernel S K`, `IsHeatKernelSmooth D K`, continuous `u₀`, and
`IsConjHeatDensityOn S J v` with `[a, b] ⊆ J`,
`∫ x, heatKernelFwd S K a u₀ b x * v b x dg_b = ∫ y, u₀ y * v a y dg_a`. -/
theorem heatKernelFwd_pairing_eq
    {D : RealTimeInterval} (hD : D.IsGenuine)
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    {a b : ℝ} (hlt : a < b) (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (ha_reg : a ∈ D.regular) (hb_reg : b ∈ D.regular)
    {u₀ : M → ℝ} (hu₀ : Continuous u₀)
    {J : Set ℝ} {v : ℝ → M → ℝ} (hv : IsConjHeatDensityOn (I := I) S J v)
    (hJ : Set.Icc a b ⊆ J) :
    ∫ x, heatKernelFwd (I := I) S K a u₀ b x * v b x
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b) =
      ∫ y, u₀ y * v a y
        ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a) := by
  have ha_car : a ∈ D.carrier := hcar ⟨le_rfl, hlt.le⟩
  have hb_car : b ∈ D.carrier := hcar ⟨hlt.le, le_rfl⟩
  have ha_J : a ∈ J := hJ ⟨le_rfl, hlt.le⟩
  have hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Set.Icc a b ×ˢ Set.univ) :=
    hv.jointSmooth.continuousOn.mono (Set.prod_mono hJ Set.Subset.rfl)
  have hpointwise (y : M) :
      ∫ x, K x b y a * v b x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b) =
        v a y := by
    have hconst (c : ℝ) (hc : c ∈ Set.Ioo a b) :
        ∫ x, K x b y a * v b x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b) =
          ∫ x, K x c y a * v c x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric c) := by
      have hcb_car : Set.Icc c b ⊆ D.carrier := fun s hs =>
        hcar ⟨hc.1.le.trans hs.1, hs.2⟩
      have hcb_reg : Set.Ioo c b ⊆ D.regular := fun s hs =>
        hreg ⟨hc.1.trans hs.1, hs.2⟩
      have hcb_J : Set.Icc c b ⊆ J := fun s hs => hJ ⟨hc.1.le.trans hs.1, hs.2⟩
      let w : IsHeatOn (RealTimeInterval.closed c b hc.2.le) (flowG (I := I) S)
          (fun t x => K x t y a) :=
        { jointSmooth := (hsm.jointSmooth_left y a ha_car).mono
            (Set.prod_mono (fun s hs => ⟨hreg ⟨hc.1.trans hs.1, hs.2⟩, hc.1.trans hs.1⟩)
              Set.Subset.rfl)
          jointCont := (hsm.jointCont_left y a ha_car).mono
            (Set.prod_mono (fun s hs => ⟨hcb_car hs, hc.1.trans_le hs.1⟩) Set.Subset.rfl)
          sliceSmooth := fun s hs =>
            hK.sliceSmooth_left y a ha_car s (hcb_car hs) (hc.1.trans_le hs.1)
          equation := fun s hs x => by
            have heq := (hK.heat_eq y a ha_car s (hcb_car ⟨hs.1.le, hs.2.le⟩)
              (hc.1.trans hs.1) x).hasDerivAt (D.regular_mem_nhds (hcb_reg hs))
            simpa only [zero_mul, add_zero] using heq }
      exact integral_mul_eq_of_heat_conjHeat S hS hc.2.le hcb_car hcb_reg w hv hcb_J
    have hIoo_sub : Set.Ioo a b ⊆ D.carrier ∩ Set.Ioi a :=
      fun c hc => ⟨hcar ⟨hc.1.le, hc.2.le⟩, hc.1⟩
    have hlim_v := (hK.heat_initial y a ha_car (v a) (hv.contMDiff a ha_J).continuous).mono_left
      (nhdsWithin_mono a hIoo_sub)
    have hlim_1 := (hK.heat_initial y a ha_car (fun _ => (1 : ℝ)) continuous_const).mono_left
      (nhdsWithin_mono a hIoo_sub)
    have hlne : (𝓝[Set.Ioo a b] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
    have hdiff_tend : Tendsto (fun c : ℝ =>
        ∫ x, K x c y a * v c x ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric c))
        (𝓝[Set.Ioo a b] a) (𝓝 (v a y)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1_ev : ∀ᶠ c in 𝓝[Set.Ioo a b] a,
          ∫ x, K x c y a ∂riemannianVolumeMeasure (I := I) (M := M) (S.base.metric c) ≤ 2 := by
        simpa only [one_mul] using
          hlim_1.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))
      have hv_ev := hlim_v.eventually (Metric.ball_mem_nhds (v a y) (half_pos hε))
      have hunif_ev := (eventually_abs_sub_lt_of_continuousOn_Icc_mem ⟨le_rfl, hlt.le⟩ hv_cont
        (div_pos hε (by norm_num : (0 : ℝ) < 4))).filter_mono
          (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
      filter_upwards [self_mem_nhdsWithin, h1_ev, hv_ev, hunif_ev] with c hc h1c hvc hunif
      rw [Real.dist_eq] at hvc ⊢
      let μc := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric c)
      let _ : IsFiniteMeasure μc :=
        riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric c)
      have hc_car : c ∈ D.carrier := hcar ⟨hc.1.le, hc.2.le⟩
      have hK_nn (x : M) : 0 ≤ K x c y a :=
        heatKernel_nonneg hD hS hK hsm x hc_car y ha_car hc.1
      have hK_cont : Continuous (fun x => K x c y a) :=
        (hK.sliceSmooth_left y a ha_car c hc_car hc.1).continuous
      have hvc_cont : Continuous (v c) :=
        (hv.contMDiff c (hJ ⟨hc.1.le, hc.2.le⟩)).continuous
      have hva_cont : Continuous (v a) := (hv.contMDiff a ha_J).continuous
      have h_int_sub : (∫ x, K x c y a * v c x ∂μc) - ∫ x, v a x * K x c y a ∂μc =
          ∫ x, K x c y a * (v c x - v a x) ∂μc := by
        have hint1 : Integrable (fun x => K x c y a * v c x) μc :=
          (hK_cont.mul hvc_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun x => v a x * K x c y a) μc :=
          (hva_cont.mul hK_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hint1 hint2]
        congr 1; ext x; ring
      have hbd1 : |∫ x, K x c y a * (v c x - v a x) ∂μc| ≤ ε / 2 := by
        calc |∫ x, K x c y a * (v c x - v a x) ∂μc|
            ≤ ∫ x, |K x c y a * (v c x - v a x)| ∂μc := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ x, (K x c y a * (ε / 4)) ∂μc := by
              refine integral_mono
                ((hK_cont.mul (hvc_cont.sub hva_cont)).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((hK_cont.mul continuous_const).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) fun x => ?_
              rw [abs_mul, abs_of_nonneg (hK_nn x)]
              exact mul_le_mul_of_nonneg_left (hunif x).le (hK_nn x)
          _ = (∫ x, K x c y a ∂μc) * (ε / 4) := by
              rw [integral_mul_const]
          _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_right h1c (by positivity)
          _ = ε / 2 := by ring
      have hsum : (∫ x, K x c y a * v c x ∂μc) - v a y =
          (∫ x, K x c y a * (v c x - v a x) ∂μc) +
          ((∫ x, v a x * K x c y a ∂μc) - v a y) := by linarith [h_int_sub]
      calc |(∫ x, K x c y a * v c x ∂μc) - v a y|
          = |(∫ x, K x c y a * (v c x - v a x) ∂μc) +
              ((∫ x, v a x * K x c y a ∂μc) - v a y)| := by rw [hsum]
        _ ≤ |∫ x, K x c y a * (v c x - v a x) ∂μc| +
              |(∫ x, v a x * K x c y a ∂μc) - v a y| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hbd1 hvc
        _ = ε := add_halves ε
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun c hc => hconst c hc)) hdiff_tend
  let μa := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric a)
  let μb := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric b)
  let _ : IsFiniteMeasure μa :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric a)
  let _ : IsFiniteMeasure μb :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric b)
  let _ : SFinite μa := inferInstance
  let _ : SFinite μb := inferInstance
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hK_b_cont : Continuous (fun p : M × M => K p.1 b p.2 a) := by
    have hmap : ContMDiff (I.prod I) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
        (fun p : M × M => ((b, p.1), (a, p.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    have hsm_all := hsm.jointSmooth_all.comp_contMDiff hmap (fun _ => ⟨ha_reg, hb_reg, hlt⟩)
    exact hsm_all.continuous
  have hvb_cont : Continuous (v b) := (hv.contMDiff b (hJ ⟨hlt.le, le_rfl⟩)).continuous
  have hFub_cont : Continuous (fun p : M × M => (K p.1 b p.2 a * u₀ p.2) * v b p.1) :=
    ((hK_b_cont.mul (hu₀.comp continuous_snd)).mul (hvb_cont.comp continuous_fst))
  have hFub_int : Integrable (fun p : M × M => (K p.1 b p.2 a * u₀ p.2) * v b p.1)
      (μb.prod μa) :=
    hFub_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ x, heatKernelFwd (I := I) S K a u₀ b x * v b x ∂μb
      = ∫ x, (∫ y, (K x b y a * u₀ y) * v b x ∂μa) ∂μb := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          unfold heatKernelFwd
          rw [← integral_mul_const]
    _ = ∫ y, (∫ x, (K x b y a * u₀ y) * v b x ∂μb) ∂μa :=
          MeasureTheory.integral_integral_swap hFub_int
    _ = ∫ y, u₀ y * v a y ∂μa := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          have heq : (fun x => (K x b y a * u₀ y) * v b x) =
              fun x => u₀ y * (K x b y a * v b x) := by
            ext x; ring
          rw [heq, integral_const_mul, hpointwise y]

/-- **Unconditional Bochner gradient contraction along `heatKernelFwd`**:
for `a ∈ D.regular`, `u₀` continuous, `a < c ≤ s₂ ≤ b` with `(a, b) ⊆ D.regular`,
any gradient bound at `c` propagates to `s₂`. -/
theorem heatKernelFwd_normGradSq_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {K : M → ℝ → M → ℝ → ℝ}
    (hK : IsHeatKernel (I := I) S K) (hsm : IsHeatKernelSmooth (I := I) D K)
    {a : ℝ} (ha : a ∈ D.regular) {u₀ : M → ℝ} (hu₀ : Continuous u₀)
    {U : Set ℝ} (hUo : IsOpen U) (hU_reg : U ⊆ D.regular) (hU_gt : ∀ t ∈ U, a < t)
    {c s₂ : ℝ} (hcs : c ≤ s₂) (hIcc : Set.Icc c s₂ ⊆ U)
    {C : ℝ} (hinit : ∀ y : M,
      normGradSqFun (I := I) (S.base.metric c) (heatKernelFwd (I := I) S K a u₀ c) y ≤ C) :
    ∀ x : M,
      normGradSqFun (I := I) (S.base.metric s₂) (heatKernelFwd (I := I) S K a u₀ s₂) x ≤ C :=
  normGradSqFun_le_of_isHeat_open S hS hUo hU_reg
    (heatKernelFwd_contMDiffOn S hsm ha hu₀ hUo hU_reg hU_gt)
    (fun t ht x => heatKernelFwd_isHeat S hK hsm ha hu₀ (hU_reg ht) (hU_gt t ht) x)
    hcs hIcc hinit s₂ ⟨hcs, le_rfl⟩

/-- Short-time gradient preservation for the heat-kernel forward evolution `heatKernelFwd`:
if `u₀ ∈ C^∞(M)` has `|∇ u₀|²_{g(a)} ≤ 1`, then `sup_M |∇ (heatKernelFwd S K a u₀ c)|²_{g(c)} → ≤ 1`
as `c ↓ a` in `D.regular`. -/
def HeatKernelFwdGradientBoundStatement : Prop :=
  ∀ (D : RealTimeInterval), D.IsGenuine →
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn (I := I) S →
  ∀ (K : M → ℝ → M → ℝ → ℝ),
    IsHeatKernel (I := I) S K → IsHeatKernelSmooth (I := I) D K →
  ∀ (a : ℝ), a ∈ D.regular →
  ∀ (u₀ : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ u₀ →
    (∀ y : M, normGradSqFun (I := I) (S.base.metric a) u₀ y ≤ 1) →
    ∀ (ε : ℝ), 0 < ε →
      ∀ᶠ c in 𝓝[D.regular ∩ Set.Ioi a] a,
        ∀ x : M, normGradSqFun (I := I) (S.base.metric c)
          (heatKernelFwd (I := I) S K a u₀ c) x ≤ 1 + ε

/-- **Conditional Part 1 + Part 2 reduction from heat-kernel existence and short-time gradient
preservation**: given `HeatKernelExistsUniqueStatement` together with the unproved short-time
gradient preservation premise `HeatKernelFwdGradientBoundStatement`,
`BamEntropyLem2_7RicciStatement` holds. -/
theorem bamEntropy_lem2_7_ricci_of_heatKernel [ConnectedSpace M]
    (huniq : HeatKernelExistsUniqueStatement (E := E) (H := H) (I := I) (M := M))
    (hgrad : HeatKernelFwdGradientBoundStatement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyLem2_7RicciStatement (E := E) (H := H) (I := I) (M := M) := by
  refine bamEntropy_lem2_7_ricci_of_regular_monotone (I := I)
    fun D' hD' S' hS' _J' _hJ' w₁ w₂ hw₁ hw₂ s₁ hs₁ s₂ hs₂ hle hreg => ?_
  obtain ⟨K, hK, hsm, _, _, _⟩ := huniq D' hD' S' hS'
  have hIcc_J : Set.Icc s₁ s₂ ⊆ _J' := hw₁.ordConnected.out hs₁ hs₂
  let W₂ : ℝ≥0∞ :=
    letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₂)
    wassersteinOne
      (volumeDensityProbabilityMeasure (I := I) S' s₂ (w₁ s₂) (hw₁.isProbability s₂ hs₂))
      (volumeDensityProbabilityMeasure (I := I) S' s₂ (w₂ s₂) (hw₂.isProbability s₂ hs₂))
  let : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₁)
  rw [wassersteinOne]
  refine iSup_le fun f => ?_
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_trans (le_iSup (fun g =>
      ENNReal.ofReal (lipschitzIntegralDiff
        (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₁ s₁) (hw₁.isProbability s₁ hs₁))
        (volumeDensityProbabilityMeasure (I := I) S' s₁ (w₂ s₁) (hw₂.isProbability s₁ hs₁)) g)) f)
      le_self_add
  · have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (by exact_mod_cast hε)
    obtain ⟨fε, hfε_sm, hfε_unif, hfε_lip⟩ := exists_contMDiff_oneLipschitz_approx (I := I)
      (S'.base.metric s₁) f hε2
    have hs₁_reg : s₁ ∈ D'.regular := hreg ⟨le_rfl, hlt.le⟩
    have hs₂_reg : s₂ ∈ D'.regular := hreg ⟨hlt.le, le_rfl⟩
    let U : Set ℝ := D'.regular ∩ Set.Ioi s₁
    have hUo : IsOpen U := D'.regular_isOpen.inter isOpen_Ioi
    let u₂ : M → ℝ := heatKernelFwd (I := I) S' K s₁ fε s₂
    have hu₂_grad : ∀ x : M, normGradSqFun (I := I) (S'.base.metric s₂) u₂ x ≤ 1 := by
      intro x
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hsub : Set.Ioo s₁ s₂ ⊆ D'.regular ∩ Set.Ioi s₁ :=
        fun c hc => ⟨hreg ⟨hc.1.le, hc.2.le⟩, hc.1⟩
      have hev := (hgrad D' hD' S' hS' K hK hsm s₁ hs₁_reg fε hfε_sm hfε_lip δ hδ).filter_mono
        (nhdsWithin_mono s₁ hsub)
      have hne : (𝓝[Set.Ioo s₁ s₂] s₁).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
      obtain ⟨c, hc_ev, hc_Ioo⟩ := (hev.and self_mem_nhdsWithin).exists
      exact heatKernelFwd_normGradSq_le S' hS' hK hsm hs₁_reg hfε_sm.continuous
        hUo (fun _ hr => hr.1) (fun _ hr => hr.2) hc_Ioo.2.le
        (fun r hr => ⟨hreg ⟨hc_Ioo.1.le.trans hr.1, hr.2⟩, hc_Ioo.1.trans_le hr.1⟩) hc_ev x
    have hu₂_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ u₂ :=
      contMDiff_slice_of_open hUo
        (heatKernelFwd_contMDiffOn S' hsm hs₁_reg hfε_sm.continuous hUo
          (fun _ hr => hr.1) (fun _ hr => hr.2))
        ⟨hs₂_reg, hlt⟩
    have hu₂_lip :
        letI : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₂)
        LipschitzWith 1 u₂ := by
      let : MetricSpace M := inducedMetricSpace (I := I) (S'.base.metric s₂)
      refine LipschitzWith.of_edist_le fun x y => ?_
      have hed := edist_le_mul_riemannianEDistOf_of_normGradSqFun_le (S'.base.metric s₂)
        hu₂_sm (L := 1) (fun z => by simpa only [NNReal.coe_one, one_pow] using hu₂_grad z) x y
      simpa only [ENNReal.coe_one, one_mul, inducedMetricSpace_edist] using hed
    have hcar : Set.Icc s₁ s₂ ⊆ D'.carrier := fun x hx => D'.regular_subset (hreg hx)
    have hreg_oo : Set.Ioo s₁ s₂ ⊆ D'.regular := fun x hx => hreg ⟨hx.1.le, hx.2.le⟩
    have hpair₁ := heatKernelFwd_pairing_eq hD' S' hS' hK hsm hlt hcar hreg_oo hs₁_reg hs₂_reg
      hfε_sm.continuous hw₁ hIcc_J
    have hpair₂ := heatKernelFwd_pairing_eq hD' S' hS' hK hsm hlt hcar hreg_oo hs₁_reg hs₂_reg
      hfε_sm.continuous hw₂ hIcc_J
    exact wassersteinOne_le_of_smooth_pairing S' hw₁ hw₂ hs₁ hs₂ f hfε_sm hfε_unif hu₂_lip
      hpair₁ hpair₂

/-- Alias for `bamEntropy_lem2_7_ricci_of_heatKernel` matching `BamEntropyLem2_7Statement`. -/
theorem bamEntropy_lem2_7_of_heatKernel [ConnectedSpace M]
    (huniq : HeatKernelExistsUniqueStatement (E := E) (H := H) (I := I) (M := M))
    (hgrad : HeatKernelFwdGradientBoundStatement (E := E) (H := H) (I := I) (M := M)) :
    BamEntropyLem2_7Statement (E := E) (H := H) (I := I) (M := M) :=
  bamEntropy_lem2_7_ricci_of_heatKernel (I := I) huniq hgrad

end HeatKernelInstantiation

end GenericTypeI.PendingPreview
