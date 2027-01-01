/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableInfrastructure
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # The metric in Definition 4.6 does not matter (Bamler III)

Source: arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the remark after Definition 4.6
(`Def_weakly_2_diff`): if (1)-(4) hold for some Riemannian metric, they hold for any other one,
possibly on a smaller set and with a larger constant.

`metricIndependenceStatement_of` proves `MetricIndependenceStatement` over two named
statement-only children, both standard facts about two smooth metrics on a compact set:

* `MetricCompareOnCompactStatement`: `g' ≤ Q g` on a compact set;
* `HessianMetricChangeStatement`: on a compact set, `|∇²_{g'} f|_{g'} ≤ A |∇²_g f|_g + B C`
  whenever `f` is `C²` and `|df|_g ≤ C`. (Here `∇²_{g'} f - ∇²_g f = -df(Γ_{g'} - Γ_g)` with a
  smooth difference tensor, and fibre norms for two metrics are comparable on compact sets.)

The proof shrinks the neighbourhood to the interior of a compact set, keeps the family and
changes the constant. The a.e. condition (2) transfers because the two volume measures are
mutually absolutely continuous (`riemannianVolumeMeasure_eq_withDensity`) and the two gradients
differ by a fixed linear isomorphism of the tangent space.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (I M) in
/-- Two smooth metrics are comparable on a compact set. Open. -/
def MetricCompareOnCompactStatement : Prop :=
  ∀ (g g' : SmoothRiemannianMetric I M) (K : Set M), IsCompact K →
    ∃ Q : ℝ, 0 < Q ∧ ∀ x ∈ K, ∀ v : TangentSpace I x, g'.inner x v v ≤ Q * g.inner x v v

variable (I M) in
/-- Changing the metric changes the Hessian norm of a `C²` function by a controlled amount on a
compact set. Open. -/
def HessianMetricChangeStatement [I.Boundaryless] : Prop :=
  ∀ (g g' : SmoothRiemannianMetric I M) (K : Set M), IsCompact K →
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (f : M → ℝ) (U : Set M), IsOpen U →
      ContMDiffOn I 𝓘(ℝ) 2 f U → ∀ x ∈ K ∩ U, ∀ C : ℝ, 0 ≤ C →
        (∀ w : TangentSpace I x,
          |(show ℝ from mfderiv I 𝓘(ℝ) f x w)| ≤ C * Real.sqrt (g.inner x w w)) →
        Real.sqrt (normSq0S g' x 2 (hessTensorAt g' f x)) ≤
          A * Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) + B * C

/-- The volume measures of two smooth metrics are mutually absolutely continuous. -/
theorem riemannianVolumeMeasure_absolutelyContinuous (g g' : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M g' ≪ riemannianVolumeMeasure I M g := by
  rw [riemannianVolumeMeasure_eq_withDensity g g']
  exact withDensity_absolutelyContinuous _ _

omit [T2Space M] [SigmaCompactSpace M] in
/-- The gradients of a function for two metrics differ by a fixed continuous map. -/
theorem exists_continuous_gradientFun_eq (g g' : SmoothRiemannianMetric I M) (x : M) :
    ∃ Φ : TangentSpace I x → TangentSpace I x, Continuous Φ ∧
      ∀ f : M → ℝ, gradientFun g' f x = Φ (gradientFun g f x) := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (metricFlatEquiv g' x).symm.toLinearMap ∘ₗ
      ((ContinuousLinearMap.coeLM ℝ).comp (g.inner x).toLinearMap)
  refine ⟨L, LinearMap.continuous_of_finiteDimensional L, fun f => ?_⟩
  have hd : (mvfderiv (I := I) f x) = g.inner x (gradientFun g f x) := by
    ext w
    exact (inner_gradientFun g f x w).symm
  change metricSharp g' x (mvfderiv (I := I) f x).toLinearMap = L (gradientFun g f x)
  rw [hd, metricSharp_eq]
  rfl

/-- **The remark after Definition 4.6**, over metric comparison on compact sets and the
Hessian change-of-metric bound. -/
theorem metricIndependenceStatement_of [I.Boundaryless]
    (hcmp : MetricCompareOnCompactStatement I M) (hhess : HessianMetricChangeStatement I M) :
    MetricIndependenceStatement I M := by
  intro u hu g'
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  refine ⟨hu.continuous, hu.locallyLipschitz, fun x => ?_⟩
  obtain ⟨U, hU, hxU, g, v, C, hA⟩ := hu.exists_local x
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hxU
  obtain ⟨Q, hQ0, hQ⟩ := hcmp g g' K hK
  obtain ⟨Q', hQ'0, hQ'⟩ := hcmp g' g K hK
  obtain ⟨A, B, hA0, hB0, hAB⟩ := hhess g g' K hK
  set C0 := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  set c := Real.sqrt (Q ^ Module.finrank ℝ E)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set W := (riemannianVolumeMeasure I M g K).toReal
  have hKfin : riemannianVolumeMeasure I M g K ≠ ⊤ :=
    (hK.measure_lt_top (μ := riemannianVolumeMeasure I M g)).ne
  set Cbig := c * (A * C0 + B * C0 * W)
  have hgrad : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ y ∈ K, ∀ w : TangentSpace I y,
      |(show ℝ from mfderiv I 𝓘(ℝ) (v ε) y w)| ≤ C0 * Real.sqrt (g.inner y w w) :=
    fun ε hε y hy w => (hA.gradient_le ε hε y (hKU hy) w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨interior K, isOpen_interior, hxK, v, max (C0 * Real.sqrt Q') Cbig, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ε hε => (hA.contMDiffOn ε hε).mono (interior_subset.trans hKU)
  · exact hA.tendstoUniformlyOn.mono (interior_subset.trans hKU)
  · have hae := ae_restrict_of_ae_restrict_of_subset (interior_subset.trans hKU)
      hA.ae_tendsto_gradient
    have hac := ((riemannianVolumeMeasure_absolutelyContinuous g g').restrict (interior K))
    filter_upwards [hac.ae_le hae] with y hy
    refine ⟨hy.1, ?_⟩
    obtain ⟨Φ, hΦ, hΦeq⟩ := exists_continuous_gradientFun_eq g g' y
    simp only [hΦeq]
    exact (hΦ.tendsto _).comp hy.2
  · intro ε hε y hy w
    have hy' : y ∈ K := interior_subset hy
    have hcmp' : Real.sqrt (g.inner y w w) ≤ Real.sqrt Q' * Real.sqrt (g'.inner y w w) := by
      rw [← Real.sqrt_mul hQ'0.le]
      exact Real.sqrt_le_sqrt (hQ' y hy' w)
    calc |(show ℝ from mfderiv I 𝓘(ℝ) (v ε) y w)| ≤ C0 * Real.sqrt (g.inner y w w) :=
          hgrad ε hε y hy' w
      _ ≤ C0 * (Real.sqrt Q' * Real.sqrt (g'.inner y w w)) :=
          mul_le_mul_of_nonneg_left hcmp' hC00
      _ = C0 * Real.sqrt Q' * Real.sqrt (g'.inner y w w) := by ring
      _ ≤ max (C0 * Real.sqrt Q') Cbig * Real.sqrt (g'.inner y w w) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · intro ε hε
    have hle : (riemannianVolumeMeasure I M g').restrict K ≤
        ENNReal.ofReal c • (riemannianVolumeMeasure I M g).restrict K :=
      volumeMeasure_restrict_le g g' hQ0 hK.measurableSet (fun y hy w => hQ y hy w)
    have hpt : ∀ y ∈ K, ENNReal.ofReal (Real.sqrt (normSq0S g' y 2 (hessTensorAt g' (v ε) y))) ≤
        ENNReal.ofReal A * ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g (v ε) y))) +
          ENNReal.ofReal (B * C0) := by
      intro y hy
      rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hAB (v ε) U hU (hA.contMDiffOn ε hε) y ⟨hy, hKU hy⟩ C0
        hC00 (hgrad ε hε y hy))
    calc ∫⁻ y in interior K, ENNReal.ofReal (Real.sqrt
          (normSq0S g' y 2 (hessTensorAt g' (v ε) y))) ∂riemannianVolumeMeasure I M g'
        ≤ ∫⁻ y in K, ENNReal.ofReal (Real.sqrt
          (normSq0S g' y 2 (hessTensorAt g' (v ε) y))) ∂riemannianVolumeMeasure I M g' :=
          lintegral_mono_set interior_subset
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt (normSq0S g' y 2 (hessTensorAt g' (v ε) y)))
            ∂(ENNReal.ofReal c • (riemannianVolumeMeasure I M g).restrict K) :=
          lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal c * ∫⁻ y in K, ENNReal.ofReal (Real.sqrt
            (normSq0S g' y 2 (hessTensorAt g' (v ε) y))) ∂riemannianVolumeMeasure I M g :=
          lintegral_smul_measure _ _
      _ ≤ ENNReal.ofReal c * ∫⁻ y in K, (ENNReal.ofReal A * ENNReal.ofReal
            (Real.sqrt (normSq0S g y 2 (hessTensorAt g (v ε) y))) + ENNReal.ofReal (B * C0))
            ∂riemannianVolumeMeasure I M g :=
          mul_le_mul' le_rfl (setLIntegral_mono' hK.measurableSet hpt)
      _ = ENNReal.ofReal c * (ENNReal.ofReal A * (∫⁻ y in K, ENNReal.ofReal
            (Real.sqrt (normSq0S g y 2 (hessTensorAt g (v ε) y))) ∂riemannianVolumeMeasure I M g)
            + ENNReal.ofReal (B * C0) * riemannianVolumeMeasure I M g K) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal A * ENNReal.ofReal C +
            ENNReal.ofReal (B * C0) * ENNReal.ofReal W) := by
          rw [ENNReal.ofReal_toReal hKfin]
          gcongr
          exact (lintegral_mono_set hKU).trans (hA.hessian_lintegral_le ε hε)
      _ ≤ ENNReal.ofReal Cbig := by
          have hCC : ENNReal.ofReal C ≤ ENNReal.ofReal C0 :=
            ENNReal.ofReal_le_ofReal (le_max_left _ _)
          calc ENNReal.ofReal c * (ENNReal.ofReal A * ENNReal.ofReal C +
                ENNReal.ofReal (B * C0) * ENNReal.ofReal W)
              ≤ ENNReal.ofReal c * (ENNReal.ofReal A * ENNReal.ofReal C0 +
                ENNReal.ofReal (B * C0) * ENNReal.ofReal W) := by gcongr
            _ = ENNReal.ofReal Cbig := by
                have hW : 0 ≤ W := ENNReal.toReal_nonneg
                rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0]
      _ ≤ ENNReal.ofReal (max (C0 * Real.sqrt Q') Cbig) :=
          ENNReal.ofReal_le_ofReal (le_max_right _ _)

end RicciFlow.Bamler.Weak
