/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2Limit
import CheegerColdingNaber.Geometry.Comparison.ApproximationRate

/-! Canonical L2 limits of actual bounded-energy Ricci families. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Bounded local C1 functions with uniformly bounded normalized gradient energy
have a canonical L2 limit through the same actual measured compact realization. -/
theorem exists_riemannian_function_subseq_L2_limit_of_bounded_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r₀ ρ B Λ : ℝ}
    (hq : 0 ≤ q) (hR : 0 < R) (hr₀ : 0 < r₀) (hρ : R + 6 * r₀ < ρ)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f i) (riemannianBallOf (g i) (o i) ρ))
    (hB : 0 ≤ B) (hfB : ∀ i x, x ∈ riemannianBallOf (g i) (o i) ρ → |f i x| ≤ B)
    (hΛ : 0 ≤ Λ)
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i)) (ν : ProbabilityMeasure Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, (∫⁻ y, ENNReal.ofReal ((g i).inner y (Geometry.Operator.gradFun (g i) (f i) y)
      (Geometry.Operator.gradFun (g i) (f i) y))
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) (R + 6 * r₀)]) ≤
        ENNReal.ofReal Λ) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (G : ℕ → Z → ℝ) (F : Lp ℝ 2 (ν : Measure Z)),
      (∀ m, Continuous (G m)) ∧ (∀ m z, |G m z| ≤ B) ∧
      Tendsto (fun m => eLpNorm (fun z => G m z - F z) 2 (ν : Measure Z)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (∫⁻ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) R,
          ‖f (φ i) x - G m (e (φ i) x)‖ₑ ^ 2
          ∂(riemannianBallProbability (g (φ i)) (hg (φ i)) (o (φ i)) R hR :
            Measure (riemannianClosedBallOf (g (φ i)) (o (φ i)) R))) ≤ ENNReal.ofReal ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro henergy hν
  let d := Module.finrank ℝ E - 1
  let N := (Real.exp (q * (d : ℝ) * (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2
  let D := hyperbolicRadialVolume q d (R + 6 * r₀) / hyperbolicRadialVolume q d R
  let C := 32 * (2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * (4 * r₀)) * N * D ^ 2 * Λ
  have hC : 0 ≤ C := by dsimp only [C, N]; positivity
  let r : ℕ → ℝ := fun m => r₀ / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  have hrr (m : ℕ) : r m ≤ r₀ := by
    apply div_le_self hr₀.le
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
  let δ := fun m => C * (r m) ^ 2
  have hδ (m : ℕ) : 0 ≤ δ m := mul_nonneg hC (sq_nonneg _)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using (hrlim.pow 2).const_mul C
  let μ := fun i => riemannianBallProbability (g i) (hg i) (o i) R hR
  choose A hAL hAB hAE using fun i m =>
    exists_lipschitz_ambient_riemannianBall_approximation_of_energy_bound (g i) (hg i) hn
      hq hR (hr m) (hrr m) hρ (hRic i) (o i) (hf i) hB (hfB i) (henergy i) (e i) (he i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso (i : ℕ) : Isometry (e i) := fun x y => (he i x y).trans (hed i x y).symm
  have hfc (i : ℕ) : Continuous (fun x : riemannianClosedBallOf (g i) (o i) R => f i x) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    apply (hf i).continuousOn.mono
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr
      (by linarith : R < ρ))
  obtain ⟨φ, hφ, G, F, hG, hGB, hF, happ⟩ :=
    MeasureTheory.exists_varying_L2_limit_of_lipschitz_approximants μ e
      (fun i => (heiso i).continuous.measurable.aemeasurable) hν
      (fun i x => f i x) (fun i => (hfc i).measurable.aemeasurable) A hAL hAB hδ hδlim hAE
  exact ⟨φ, hφ, G, F, fun m => (hG m).continuous, hGB, hF, happ⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
