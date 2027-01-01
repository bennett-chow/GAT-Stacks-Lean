/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.HarmonicBallCrossGreen
import CheegerColdingNaber.MeasureTheory.VaryingL2ConstantCoefficientTests
import CheegerColdingNaber.Topology.UniformSpace.VaryingScalarComposition
import CheegerColdingNaber.MeasureTheory.L2Norm

/-! Weighted mixed-gradient limits determined by original harmonic equations. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- A harmonic direction with cross-gradient coefficient tending to a real constant
identifies nonlinear weighted gradient tests against any interior smooth scalar
sequence with bounded L2 norms and the stated scalar test convergence. -/
theorem tendsto_nonlinear_harmonic_cross_pairing_of_scalar_tests
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) (u q φ : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (2 * R)))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (q i) (riemannianBallOf (g i) (o i) (2 * R)))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (u i) x = 0)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i))
    (hφs : ∀ i, tsupport (φ i) ⊆ riemannianBallOf (g i) (o i) R)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → ℝ} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, |q i x - F (e i x)| < ε)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ) (c : ℝ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      (((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) - c) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
      (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
        fun x : riemannianClosedBallOf (g i) (o i) R => φ i x) →
      (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
      (∀ T : Z → ℝ, Continuous T →
        Tendsto (fun i => ∫ x, b i x * T (e i x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
          atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
        Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
          ψ (q i x) * (g i).inner x
            (Geometry.Operator.gradFun (g i) (u i) x) (Geometry.Operator.gradFun (g i) (φ i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
          atTop (𝓝 (-(c * ∫ y, f y * deriv ψ (F (j y)) ∂μ))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro henergy b hb ⟨B, hB⟩ htests ψ hψ
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) R hR
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  have hsub (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal R from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * R)).mpr (by linarith))
  have hopen (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hqcont (i : ℕ) : Continuous (fun x : K i => q i x) :=
    (hq i).continuousOn.comp_continuous continuous_subtype_val (fun x => hsub i x.property)
  have hGcont (i : ℕ) : Continuous
      (fun x : K i => ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x))) :=
    (contMDiffOn_inner_gradFun (g i) (hopen i) (hu i) (hq i)).continuousOn.comp_continuous
      continuous_subtype_val (fun x => hsub i x.property)
  let D := deriv ψ
  have hD : Continuous D :=
    ((hψ.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).deriv' (n := 0)).continuous
  let FB : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩
  let DB : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨D ∘ F, hD.comp hF⟩
  have hDclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : K i, |D (q i x) - D (F (e i x))| < ε := by
    apply Filter.eventually_uniformly_close_comp_of_bounded
      (fun i (x : K i) => q i x) (fun i x => F (e i x)) (C := ‖FB‖) _ hclose hD
    intro i x
    have hh := FB.norm_coe_le_norm (e i x)
    change ‖F (e i x)‖ ≤ ‖FB‖ at hh
    simpa only [Real.norm_eq_abs] using hh
  have hAmem (i : ℕ) : MemLp (fun x : K i => D (q i x)) 2 (μs i : Measure _) :=
    ContinuousMap.memLp _ ℝ ⟨_, hD.comp (hqcont i)⟩
  have hTmem (i : ℕ) : MemLp (fun x : K i => D (F (e i x))) 2 (μs i : Measure _) :=
    MemLp.of_bound (((hD.comp hF).measurable.comp (he i).measurable).aestronglyMeasurable)
      ‖DB‖ (Filter.Eventually.of_forall fun x => DB.norm_coe_le_norm (e i x))
  have hEmem (i : ℕ) : MemLp
      (fun x : K i => ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x))) 2 (μs i : Measure _) :=
    ContinuousMap.memLp _ ℝ ⟨_, hGcont i⟩
  have hWmem (i : ℕ) : MemLp
      (fun x : K i => D (q i x) * ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)))
      2 (μs i : Measure _) :=
    ContinuousMap.memLp _ ℝ ⟨_, (hD.comp (hqcont i)).mul (hGcont i)⟩
  let A (i : ℕ) := (hAmem i).toLp _
  let T (i : ℕ) := (hTmem i).toLp _
  let E₀ (i : ℕ) := (hEmem i).toLp _
  let W (i : ℕ) := (hWmem i).toLp _
  let const (i : ℕ) : Lp ℝ 2 (μs i : Measure _) :=
    (memLp_const c).toLp (fun _ : K i => c)
  have hAT : Tendsto (fun i => ‖A i - T i‖) atTop (𝓝 0) := by
    apply Lp.tendsto_norm_sub_zero_of_uniform_ae μs A T
    intro ε hε
    filter_upwards [hDclose ε hε] with i hi
    filter_upwards [(hAmem i).coeFn_toLp, (hTmem i).coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact hi x
  have hAbound : ∀ᶠ i in atTop, ∀ᵐ x ∂(μs i : Measure _), |A i x| ≤ ‖DB‖ + 1 := by
    filter_upwards [hDclose 1 zero_lt_one] with i hi
    filter_upwards [(hAmem i).coeFn_toLp] with x hx
    rw [hx]
    have ht : |D (F (e i x))| ≤ ‖DB‖ := by
      have hh := DB.norm_coe_le_norm (e i x)
      change ‖D (F (e i x))‖ ≤ ‖DB‖ at hh
      simpa only [Real.norm_eq_abs] using hh
    have hh := abs_sub_abs_le_abs_sub (D (q i x)) (D (F (e i x)))
    linarith [hi x]
  have hEsq (i : ℕ) : ‖E₀ i - const i‖ ^ 2 =
      (∫ x in riemannianBallOf (g i) (o i) R,
        (((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) - c) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) := by
    rw [Lp.norm_sq_eq_integral_sq]
    have heq : (∫ x, ((E₀ i - const i) x) ^ 2 ∂(μs i : Measure _)) =
        ∫ x : K i, (((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) - c) ^ 2
          ∂(μs i : Measure _) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (E₀ i) (const i), (hEmem i).coeFn_toLp,
        (memLp_const c : MemLp (fun _ : K i => c)
          2 (μs i : Measure _)).coeFn_toLp] with x hx h1 h2
      change const i x = c at h2
      change E₀ i x = ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) at h1
      simp only [hx, Pi.sub_apply, h1, h2]
    rw [heq, integral_riemannianBallProbability (g i) (hg i) (o i) R hR
      (fun x => (((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) - c) ^ 2)]
    simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
  have hE : Tendsto (fun i => ‖E₀ i - const i‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun i => ‖E₀ i - const i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hEsq] using henergy
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hW : ∀ i, W i =ᵐ[(μs i : Measure _)] fun x => A i x * E₀ i x := by
    intro i
    filter_upwards [(hWmem i).coeFn_toLp, (hAmem i).coeFn_toLp, (hEmem i).coeFn_toLp]
      with x hx h1 h2
    change W i x = D (q i x) * ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) at hx
    change A i x = D (q i x) at h1
    change E₀ i x = ((g i).inner x (Geometry.Operator.gradFun (g i) (u i) x)
          (Geometry.Operator.gradFun (g i) (q i) x)) at h2
    simpa only [h1, h2] using hx
  have hpair : Tendsto (fun i => ∫ x, b i x * T i x ∂(μs i : Measure _))
      atTop (𝓝 (∫ y, f y * D (F (j y)) ∂μ)) := by
    have hh := htests (D ∘ F) (hD.comp hF)
    apply hh.congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [(hTmem i).coeFn_toLp] with x hx
    change T i x = D (F (e i x)) at hx
    simp only [hx, Function.comp_def]
  have hlimit := tendsto_integral_mul_of_varying_l2_constant_coefficients μs b A T E₀ W
    hB hAbound hW hAT hE hpair
  have hgreen (i : ℕ) :
      (∫ x : riemannianClosedBallOf (g i) (o i) R,
        ψ (q i x) * (g i).inner x
          (Geometry.Operator.gradFun (g i) (u i) x) (Geometry.Operator.gradFun (g i) (φ i) x)
        ∂(μs i : Measure _)) = -∫ x, b i x * W i x ∂(μs i : Measure _) := by
    rw [integral_ballProbability_nonlinear_cross_gradFun_eq_of_harmonic
      (g i) (hg i) (o i) hR
      ((hu i).mono (fun x hx => hsub i (show x ∈ K i from
        (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal R from hx).le)))
      ((hq i).mono (fun x hx => hsub i (show x ∈ K i from
        (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal R from hx).le)))
      (hharm i) (hφ i) (hφc i) (hφs i) hψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hb i, (hWmem i).coeFn_toLp] with x hx hw
    rw [hx, hw]
    exact mul_assoc _ _ _
  apply hlimit.neg.congr'
  exact Eventually.of_forall fun i => (hgreen i).symm
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
