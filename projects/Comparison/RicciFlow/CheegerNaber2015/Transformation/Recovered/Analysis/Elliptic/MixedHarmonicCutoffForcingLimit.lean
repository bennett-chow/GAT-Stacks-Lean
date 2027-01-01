/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.NormalizedMixedHarmonicForcing
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RicciGradientIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability

/-! Mixed harmonic forcing decay from first-energy oscillation and actual cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- First-coordinate energy oscillation and local gradient bounds force the
original mixed Laplacian to vanish in conditional L1. The second Hessian is not
assumed small. Every fixed positive Young parameter is used before taking the limit. -/
theorem tendsto_lintegral_cond_abs_mixed_laplacian_zero_of_harmonic_cutoffs
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (5 * ρ)) (-κ i))
    (f h φ : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (5 * ρ)))
    (hfh : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
      laplacian (LeviCivita (g i)) (g i) (f i) x = 0)
    (hhh : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (5 * ρ),
      laplacian (LeviCivita (g i)) (g i) (h i) x = 0)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφK : ∀ i, tsupport (φ i) ⊆ riemannianClosedBallOf (g i) (o i) (4 * ρ))
    (hφ0 : ∀ i x, 0 ≤ φ i x) (hφ1 : ∀ i x, φ i x ≤ 1)
    (hφone : ∀ i, EqOn (φ i) (fun _ => 1) (riemannianBallOf (g i) (o i) ρ))
    (hΔ : ∀ i, ∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
      |ΔG (g i) ⟨φ i, hφ i⟩ x| ≤ D)
    (c Bf Bh : ℝ) (hBf : 0 ≤ Bf) (hBh : 0 ≤ Bh)
    (hfbound : ∀ i, ∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
      normGradSqFun (g i) (f i) x ≤ Bf)
    (hhbound : ∀ i, ∀ x ∈ riemannianClosedBallOf (g i) (o i) (4 * ρ),
      normGradSqFun (g i) (h i) x ≤ Bh) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      atTop (𝓝 0) →
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |laplacian (LeviCivita (g i)) (g i)
      (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ])
      atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let μ (i : ℕ) := riemannianVolumeMeasure I (M i) (g i)
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) (4 * ρ)
  let A (i : ℕ) := riemannianBallOf (g i) (o i) ρ
  let U (i : ℕ) := riemannianBallOf (g i) (o i) (5 * ρ)
  let e (i : ℕ) := normGradSqFun (g i) (f i)
  let err (i : ℕ) := ∫ x, |e i x - c| ∂(μ i)[|K i]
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
      (subset_refl _) ((hf i).of_le (by simp)) ((hf i).of_le (by simp)) (μ := μ i)
    have hb := hh.to_average
    rw [Measure.restrict_apply_univ] at hb
    change Integrable (e i) ((μ i (K i))⁻¹ • (μ i).restrict (K i)) at hb
    exact hb
  have herrint (i : ℕ) : Integrable (fun x => |e i x - c|) (μ i)[|K i] :=
    ((heint i).sub (integrable_const c)).abs
  have herr0 (i : ℕ) : 0 ≤ err i := integral_nonneg fun x => abs_nonneg _
  have herrlim : Tendsto err atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hosc
    simp only [ENNReal.toReal_zero] at hh
    apply hh.congr'
    filter_upwards [] with i
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => abs_nonneg (e i x - c)) (herrint i).aestronglyMeasurable).symm
  let L (i : ℕ) (x : M i) := |laplacian (LeviCivita (g i)) (g i)
    (fun y => (g i).inner y (gradFun (g i) (f i) y) (gradFun (g i) (h i) y)) x|
  let meanL (i : ℕ) := ∫ x, L i x ∂(μ i)[|A i]
  have hfinite (i : ℕ) (t : ℝ) (ht : 0 < t) :=
    integral_cond_abs_mixed_laplacian_le_of_harmonic_cutoff (g i)
      (hA i).measurableSet (hK i) (hU i) (hf i) (hh i) (hφ i) (hφK i) (hKU i)
      (hφ0 i) (hφ1 i) (hφone i) hD (hκ i) ht (hΔ i) (hfh i) (hhh i) (hRic i)
      c Bf Bh (hfbound i) (hhbound i) (hAmass i).1
  have hLint (i : ℕ) : Integrable (L i) (μ i)[|A i] := (hfinite i 1 (by norm_num)).1
  have hbound (t : ℝ) (ht : 0 < t) : ∀ᶠ i in atTop,
      meanL i ≤ V * (D * t⁻¹ * err i + 2 * κ i * t⁻¹ * Bf +
        t * (D + 2 * κ i) * Bh) + κ i * (Bf + Bh) := by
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
    have hb := (hfinite i t ht).2
    change meanL i ≤ (μ i).real (K i) / (μ i).real (A i) *
      (D * t⁻¹ * err i + 2 * κ i * t⁻¹ * Bf + t * (D + 2 * κ i) * Bh) +
        κ i * (Bf + Bh) at hb
    apply hb.trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right hratio
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hD (inv_nonneg.mpr ht.le)) (herr0 i))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hκ i))
          (inv_nonneg.mpr ht.le)) hBf))
      (mul_nonneg (mul_nonneg ht.le (add_nonneg hD
        (mul_nonneg (by norm_num) (hκ i)))) hBh)
  have hreal : Tendsto meanL atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (integral_nonneg fun x => abs_nonneg _)
    · intro ε hε
      let C := V * D * Bh
      have hC : 0 ≤ C := mul_nonneg (mul_nonneg hV hD) hBh
      let t := ε / (2 * (C + 1))
      have ht : 0 < t := div_pos hε (by positivity)
      have hCt : V * (t * D * Bh) < ε := by
        have hmul : t * (2 * (C + 1)) = ε := by dsimp only [t]; field_simp
        have heq : V * (t * D * Bh) = C * t := by dsimp only [C]; ring
        rw [heq]
        nlinarith
      have hlim : Tendsto (fun i => V * (D * t⁻¹ * err i + 2 * κ i * t⁻¹ * Bf +
          t * (D + 2 * κ i) * Bh) + κ i * (Bf + Bh)) atTop (𝓝 (V * (t * D * Bh))) := by
        have hs := ((((herrlim.const_mul (D * t⁻¹)).add
          (((hκzero.const_mul 2).mul_const t⁻¹).mul_const Bf)).add
          (((hκzero.const_mul 2).const_add D).const_mul t |>.mul_const Bh)).const_mul V).add
          (hκzero.mul_const (Bf + Bh))
        simpa only [mul_zero, zero_mul, add_zero, zero_add] using hs
      filter_upwards [hbound t ht, hlim.eventually (gt_mem_nhds hCt)] with i hi hi'
      exact hi.trans_lt hi'
  have hresult := ENNReal.tendsto_ofReal hreal
  simp only [ENNReal.ofReal_zero] at hresult
  apply hresult.congr'
  filter_upwards [] with i
  exact ofReal_integral_eq_lintegral_ofReal (hLint i) (Eventually.of_forall fun x => abs_nonneg _)
end DifferentialGeometry
