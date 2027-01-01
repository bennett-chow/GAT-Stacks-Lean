/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciInteriorBallLimit
import CheegerColdingNaber.Geometry.Comparison.LocalLipschitzPoincare
import CheegerColdingNaber.MeasureTheory.VaryingVariance
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence

/-! Poincare on the same actual measured limit, with intrinsic upper-slope energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Operator Integral.Measure BonnetMyers _root_.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Local Poincare on the actual measured Ricci limit follows from the original
source geometry and the proved upper-energy recovery; no limit analytic
inequality or gradient identification is assumed. -/
theorem integral_cond_variance_le_pointwise_energy_of_local_ricci_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hRic : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * (3 * r)))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) (3 * r) → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) (3 * r)
      (by positivity)).map (e i)) atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (3 * r)
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∫ x, (F x - ∫ y, F y ∂(ν : Measure Z)[|ball p r]) ^ 2
      ∂(ν : Measure Z)[|ball p r]) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)) *
      (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : Nonempty Z := ⟨p⟩
  dsimp only
  intro hν hp
  have hr3 : 0 < 3 * r := by positivity
  have hrlt : r < 3 * r := by linarith
  let hsub (i : ℕ) : riemannianClosedBallOf (g i) (o i) r ⊆
      riemannianClosedBallOf (g i) (o i) (3 * r) :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrlt.le)
  let es (i : ℕ) := e i ∘ Set.inclusion (hsub i)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) r hr
  let νs := (ν.toFiniteMeasure.restrict (ball p r)).normalize
  obtain ⟨_, hpos, hweak⟩ := local_ricci_nested_ball_limit
    M g hg o hq.le hr hrlt (hRic q hq) e he L hL ν p hν hp
  have hpos' : ν.toFiniteMeasure (ball p r) ≠ 0 := by
    intro hz
    apply hpos
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      ENNReal.coe_zero] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hz
  have hνs : (νs : Measure Z) = (ν : Measure Z)[|ball p r] :=
    FiniteMeasure.toMeasure_normalize_restrict_eq_cond _ _ hpos'
  obtain ⟨u, C, _, hu, happ, henergy⟩ :=
    exists_local_ricci_pointwise_energy_recovery_sequence
      M g hg o hr3 hRic e he L hL ν hνL p F hF hν hp
  have hemeas (i : ℕ) : AEMeasurable (es i) (μs i : Measure _) := by
    let : TopologicalSpace.MetrizableSpace (M i) := Manifold.metrizableSpace I (M i)
    let : T3Space (M i) := inferInstance
    let : RiemannianBundle (fun x : M i => TangentSpace I x) := ⟨(g i).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
      ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : MetricSpace (M i) := HopfRinow.riemMetricSpace (I := I) (M := M i)
    have heiso : Isometry (e i) := fun x y =>
      (he i x y).trans (IsRiemannianManifold.out (I := I) (x : M i) (y : M i)).symm
    exact (heiso.continuous.comp (continuous_inclusion (hsub i))).measurable.aemeasurable
  have hucont (i : ℕ) : Continuous (u i) :=
    Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont (g i) (hu i)
  have humem (i : ℕ) : MemLp (fun x : riemannianClosedBallOf (g i) (o i) r => u i x) 2
      (μs i : Measure _) := by
    obtain ⟨B, hB⟩ := ((hg i).closedEBall_isCompact (o i) r).exists_bound_of_continuousOn
      (hucont i).continuousOn
    exact MemLp.of_bound ((hucont i).comp continuous_subtype_val).aestronglyMeasurable B
      (Eventually.of_forall fun x => hB x x.property)
  let G : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F, hF.continuous⟩
  have hvar := ProbabilityMeasure.tendsto_integral_variance_of_uniform_approximation
    μs es hemeas hweak (fun i x => u i x) humem G (fun ε hε => by
      filter_upwards [happ ε hε] with i hi
      exact Eventually.of_forall fun x => hi (Set.inclusion (hsub i) x))
  have hvar' : Tendsto (fun i => ∫ x, (u i x - ∫ y, u i y
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) ^ 2
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) atTop
      (𝓝 (∫ x, (F x - ∫ y, F y ∂(ν : Measure Z)[|ball p r]) ^ 2
        ∂(ν : Measure Z)[|ball p r])) := by
    change Tendsto _ _ (𝓝 (∫ x, (F x - ∫ y, F y ∂(νs : Measure Z)) ^ 2
      ∂(νs : Measure Z))) at hvar
    rw [hνs] at hvar
    simp only [μs, integral_riemannianBallProbability] at hvar
    apply hvar.congr'
    exact Eventually.of_forall fun i => integral_riemannianBallProbability
      (g i) (hg i) (o i) r hr (fun x => (u i x - ∫ y, u i y
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r]) ^ 2)
  let K := 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)
  have hK : 0 < K := mul_pos (by positivity)
    (div_pos (hyperbolicRadialVolume_pos hq.le hr3) (hyperbolicRadialVolume_pos hq.le hr))
  let E₀ := ∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
    ∂((ν : Measure Z).comap Subtype.val)
  have hb (η : ℝ) (hη : 0 < η) :
      (∫ x, (F x - ∫ y, F y ∂(ν : Measure Z)[|ball p r]) ^ 2
        ∂(ν : Measure Z)[|ball p r]) ≤ K * (E₀ + η) := by
    apply le_of_tendsto hvar'
    filter_upwards [henergy η hη, hRic q hq] with i hi hj
    have hRic3 := ricciBoundedBelowOn_mono
      (riemannianBallOf_mono (g i) (o i) (by linarith : 3 * r ≤ 3 * (3 * r))) hj
    have hpi := integral_cond_sub_ball_average_sq_le_gradient_sq_lipschitz
      (g i) (hg i) hn (o i) hq.le hr hRic3 (hu i)
    apply hpi.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, ← div_eq_inv_mul]
    exact hi
  change _ ≤ K * E₀
  apply le_of_forall_pos_le_add
  intro ε hε
  calc
    _ ≤ K * (E₀ + ε / K) := hb _ (div_pos hε hK)
    _ = K * E₀ + ε := by field_simp
/-- Vanishing local Ricci errors give a dimension-only Poincare coefficient
for the same limiting intrinsic upper-slope energy. -/
theorem integral_cond_variance_le_euclidean_pointwise_energy_of_local_ricci_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (hRic : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * (3 * r)))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) (3 * r) → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) (3 * r)
      (by positivity)).map (e i)) atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (3 * r)
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∫ x, (F x - ∫ y, F y ∂(ν : Measure Z)[|ball p r]) ^ 2
      ∂(ν : Measure Z)[|ball p r]) ≤
      (8 * r ^ 2 * (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        (3 : ℝ) ^ Module.finrank ℝ E) *
      (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := fun n => by dsimp only [a]; positivity
  have hazero : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio := tendsto_hyperbolicRadialVolume_ratio_zero (Module.finrank ℝ E - 1)
    hr (by positivity : 0 ≤ 3 * r) a (Eventually.of_forall fun n => (ha n).le) hazero
  have hn' : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := by omega
  have hquot : (3 * r) / r = 3 := by field_simp
  rw [hn', hquot] at hratio
  have hexp : Tendsto (fun n => Real.exp (a n * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
      (2 * r))) atTop (𝓝 1) := by
    simpa only [zero_mul, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp
        ((hazero.mul_const ((Module.finrank ℝ E - 1 : ℕ) : ℝ)).mul_const (2 * r))
  have hcoeff := ((hexp.const_mul ((2 : ℝ) ^ (Module.finrank ℝ E - 1))).const_mul
    (8 * r ^ 2)).mul hratio
  simp only [mul_one] at hcoeff
  exact ge_of_tendsto (hcoeff.mul_const _) (Eventually.of_forall fun n =>
    integral_cond_variance_le_pointwise_energy_of_local_ricci_limit
      M g hg o hn hr (ha n) hRic e he L hL ν hνL p F hF hν hp)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
