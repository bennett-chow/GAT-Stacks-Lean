/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.GradientNormVariationEnergy
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability

/-! Scalar Laplacian absolute-density decay from actual energy oscillation and cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Uniform actual cutoff Laplacians and vanishing gradient-energy oscillation
force decay of the actual scalar Laplacian absolute-density mean.
Relative volume and integrability are derived. -/
theorem tendsto_lintegral_cond_abs_gradient_norm_density_zero_of_energy_oscillation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i))
    (u φ : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (hharm : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφK : ∀ i, tsupport (φ i) ⊆ riemannianClosedBallOf (g i) (o i) (4 * ρ))
    (hφ0 : ∀ i x, 0 ≤ φ i x) (hφ1 : ∀ i x, φ i x ≤ 1)
    (hφone : ∀ i, EqOn (φ i) (fun _ => 1) (riemannianBallOf (g i) (o i) ρ))
    (hΔ : ∀ i, ∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
      |ΔG (g i) ⟨φ i, hφ i⟩ x| ≤ D) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |(g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - 1|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      atTop (𝓝 0) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (|(normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x) +
      ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) -
      normGradSqFun (g i) (fun y => Real.sqrt (normGradSqFun (g i) (u i) y)) x) /
      Real.sqrt (normGradSqFun (g i) (u i) x)|)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ]) atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) (4 * ρ)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) ρ
  let U (i : ℕ) := riemannianBallOf (g i) (o i) (5 * ρ)
  let e (i : ℕ) (x : M i) := (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)
  let err (i : ℕ) := ∫ x, |e i x - 1| ∂(μ i)[|K i]
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (5 * ρ) /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) ρ
  have hV : 0 ≤ V := (div_pos (hyperbolicRadialVolume_pos (by norm_num) (by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) hρ)).le
  let : ∀ i, IsFiniteMeasureOnCompacts (μ i) := fun i =>
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hK (i : ℕ) : IsCompact (K i) := (hg i).closedEBall_isCompact _ _
  have hU (i : ℕ) : IsOpen (U i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hA (i : ℕ) : IsOpen (A i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hAK (i : ℕ) : A i ⊆ K i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal ρ from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hKU (i : ℕ) : K i ⊆ U i := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (4 * ρ) from hx).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
  have hAmass (i : ℕ) : μ i (A i) ≠ 0 ∧ μ i (A i) ≠ ⊤ :=
    riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hρ
  have hK0 (i : ℕ) : μ i (K i) ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr (hAmass i).1).trans_le (measure_mono (hAK i)))
  let : ∀ i, IsProbabilityMeasure (μ i)[|K i] := fun i =>
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (hK0 i) (hK i).measure_lt_top.ne
  have heint (i : ℕ) : Integrable (e i) (μ i)[|K i] := by
    have hh := integrableOn_inner_gradFun_of_contMDiffOn (g i) (hU i) (hK i) (hKU i)
      (subset_refl _) ((hu i).of_le (by simp)) ((hu i).of_le (by simp)) (μ := μ i)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hh.to_average
  have herrint (i : ℕ) : Integrable (fun x => |e i x - 1|) (μ i)[|K i] :=
    ((heint i).sub (integrable_const 1)).abs
  have herr0 (i : ℕ) : 0 ≤ err i := integral_nonneg fun x => abs_nonneg _
  have herrlim : Tendsto err atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hosc
    simp only [ENNReal.toReal_zero] at hh
    apply hh.congr'
    filter_upwards [] with i
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (e i x - 1)) (herrint i).aestronglyMeasurable).symm
  have hHinteg (i : ℕ) : Integrable
      (fun x => |(normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x) +
      ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) -
      normGradSqFun (g i) (fun y => Real.sqrt (normGradSqFun (g i) (u i) y)) x) /
      Real.sqrt (normGradSqFun (g i) (u i) x)|) (μ i)[|A i] := by
    have hd := laplacian_gradient_norm_density_of_contMDiffOn_harmonic
      (g i) (hU i) (hu i) (hharm i) (hκ i) (hRic i)
    have hh := IntegrableOn.mono_set (hd.1 (K i) (hK i) (hKU i)).abs (hAK i)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hh.to_average
  have hbound : ∀ᶠ i in atTop,
      (∫ x, |(normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x) +
      ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) -
      normGradSqFun (g i) (fun y => Real.sqrt (normGradSqFun (g i) (u i) y)) x) /
      Real.sqrt (normGradSqFun (g i) (u i) x)| ∂(μ i)[|A i]) ≤
        V * (D * err i + (2 * κ i) * (1 + err i)) := by
    filter_upwards [hκzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi
    have hn' : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Module.finrank ℝ E - 1 by omega)
    have hRic' : ricciBoundedBelowOn (g i) (U i)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
      intro x hx v
      exact (mul_le_mul_of_nonneg_right (by nlinarith)
        (metric_inner_self_nonneg (g i) x v)).trans (hRic i x hx v)
    have hmass : μ i (K i) ≤ ENNReal.ofReal V * μ i (A i) :=
      (measure_mono (hKU i)).trans
        (riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) (by norm_num)
          hρ (by linarith) hRic')
    have hratio : (μ i).real (K i) / (μ i).real (A i) ≤ V := by
      apply (div_le_iff₀ (ENNReal.toReal_pos (hAmass i).1 (hAmass i).2)).mpr
      have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAmass i).2) hmass
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] using hh
    have hb := integral_cond_abs_gradient_norm_density_le_of_gradient_energy_oscillation
      (g i) (hU i) (hu i) (hharm i) (hκ i) (hRic i)
      ⟨φ i, hφ i⟩ (hA i).measurableSet (hK i) (hKU i) (hφK i) (hφ0 i) (hφ1 i)
      (fun x hx => (hφone i hx).ge) (hΔ i) (hAmass i).1
    change (∫ x, |(normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x) +
      ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) -
      normGradSqFun (g i) (fun y => Real.sqrt (normGradSqFun (g i) (u i) y)) x) /
      Real.sqrt (normGradSqFun (g i) (u i) x)| ∂(μ i)[|A i]) ≤
      (μ i).real (K i) / (μ i).real (A i) *
        (D * err i + (2 * κ i) * (1 + err i)) at hb
    have hnonneg : 0 ≤ D * err i + (2 * κ i) * (1 + err i) :=
      add_nonneg (mul_nonneg hD (herr0 i))
        (mul_nonneg (mul_nonneg (by norm_num) (hκ i)) (by linarith [herr0 i]))
    have hl := hb.trans (mul_le_mul_of_nonneg_right hratio hnonneg)
    exact hl
  have hreal : Tendsto
      (fun i => ∫ x, |(normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x) +
      ricciTensor (g i) x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) -
      normGradSqFun (g i) (fun y => Real.sqrt (normGradSqFun (g i) (u i) y)) x) /
      Real.sqrt (normGradSqFun (g i) (u i) x)| ∂(μ i)[|A i])
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i =>
      integral_nonneg fun x => abs_nonneg _) hbound
    simpa only [mul_zero, zero_mul, zero_add, add_zero] using
      (tendsto_const_nhds (x := V)).mul (((tendsto_const_nhds (x := D)).mul herrlim).add
        ((hκzero.const_mul 2).mul (herrlim.const_add 1)))
  have hh := ENNReal.tendsto_ofReal hreal
  simp only [ENNReal.ofReal_zero] at hh
  apply hh.congr'
  filter_upwards [] with i
  exact ofReal_integral_eq_lintegral_ofReal (hHinteg i)
    (Eventually.of_forall fun x => abs_nonneg _)

end DifferentialGeometry
