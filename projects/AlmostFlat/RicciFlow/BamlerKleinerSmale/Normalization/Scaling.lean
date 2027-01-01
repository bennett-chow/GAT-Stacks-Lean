/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.HyperbolicMinimizationScaling
import RicciFlow.Geometry.Metric.ConformalScaling
import RicciFlow.BamlerKleinerSmale.Normalization.ChoiceIndependence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-!
# Positive metric scaling of the actual normalization formulas

Scaling the metric tensor by `a > 0` translates a round exponent by
`-(log a)/2`. In dimension three the genuine mass, vector moment and intrinsic
objective gain exactly `a²`. The selected parameter stays fixed for these
translated data, the selected exponent translates, and the candidate metric
is literally unchanged. Actual sphere representatives supply dimension three
through their tangent equivalences.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RoundThreeSphere

namespace SphericalNormalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The literal exponential weight gains the square root of a positive metric scale. -/
theorem weight_sub_half_log (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (ha : 0 < a) :
    weight (η - ContMDiffMap.const (Real.log a / 2)) = Real.sqrt a • weight η := by
  ext x
  change Real.exp (-(η x - Real.log a / 2)) = Real.sqrt a * Real.exp (-(η x))
  rw [show -(η x - Real.log a / 2) = Real.log a / 2 + -(η x) by ring,
    Real.exp_add, Real.exp_half, Real.exp_log ha]

private theorem model_dimension (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨y, _⟩ := inclusion_nonconstant
  let e := (tangentSpaceCastModel (I := 𝓘(ℝ, E)) (ψ.symm y)).symm.trans
    ((ψ.mfderivToContinuousLinearEquiv (by simp) (ψ.symm y)).trans
      (tangentSpaceCastModel (I := 𝓡 3) (ψ (ψ.symm y))))
  simpa using e.toLinearEquiv.finrank_eq

private theorem continuous_constExponent :
    Continuous (fun c : ℝ => (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)) := by
  have h : (fun c : ℝ => (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)) =
      fun c => c • (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) := by
    funext c
    ext x
    change c = c * 1
    exact (mul_one c).symm
  rw [h]
  exact continuous_id.smul continuous_const

private theorem scaling_coefficient (a : ℝ) (ha : 0 < a) :
    Real.sqrt a ^ 3 * Real.sqrt a = a ^ 2 := by
  calc
    Real.sqrt a ^ 3 * Real.sqrt a = (Real.sqrt a ^ 2) ^ 2 := by ring
    _ = a ^ 2 := by rw [Real.sq_sqrt ha.le]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩
local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

section Measure
variable [SigmaCompactSpace M]

/-- In dimension three the actual mass of the translated weight gains exactly `a²`. -/
theorem mass_scaleMetric (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (a : ℝ) (ha : 0 < a) :
    WeightedSphereMoments.mass μ(scaleMetric a ha g)
      (weight (η - ContMDiffMap.const (Real.log a / 2))) =
      a ^ 2 * WeightedSphereMoments.mass μ(g) (weight η) := by
  unfold WeightedSphereMoments.mass
  rw [weight_sub_half_log η a ha, volume_scaleMetric, integral_smul_measure, hdim]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [← mul_assoc, scaling_coefficient a ha]

/-- The genuine weighted vector moment has the same dimension-three multiplier as the mass. -/
theorem moment_scaleMetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (f : C(M, V)) (a : ℝ) (ha : 0 < a) :
    WeightedSphereMoments.moment μ(scaleMetric a ha g)
      (weight (η - ContMDiffMap.const (Real.log a / 2))) f =
      a ^ 2 • WeightedSphereMoments.moment μ(g) (weight η) f := by
  unfold WeightedSphereMoments.moment
  rw [weight_sub_half_log η a ha, volume_scaleMetric, integral_smul_measure, hdim]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_smul]
  rw [integral_smul]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [← mul_smul, scaling_coefficient a ha]

end Measure

variable [CompactSpace M]

/-- The existing intrinsic objective has exactly the positive multiplier `a²`. -/
theorem intrinsicObjective_scaleMetric (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (a : ℝ) (ha : 0 < a) :
    intrinsicObjective (scaleMetric a ha g) (u - ContMDiffMap.const (Real.log a / 2)) =
      a ^ 2 * intrinsicObjective g u :=
  mass_scaleMetric hdim g u a ha

omit [T2Space M] [CompactSpace M] in
/-- Translation by minus half-log identifies the actual curvature-one admissible sets. -/
theorem mem_roundExponents_scaleMetric_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (ha : 0 < a) :
    u - ContMDiffMap.const (Real.log a / 2) ∈ roundExponents (scaleMetric a ha g) ↔
      u ∈ roundExponents g := by
  unfold roundExponents
  simp only [Set.mem_ofPred_eq]
  rw [SmoothRiemannianMetric.conformalMetric_scaleMetric_sub]

/-- The actual selected parameter is unchanged for the prescribed translated data. -/
theorem selectedParameter_scaleMetric (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : Coordinates E M) (a : ℝ) (ha : 0 < a) :
    selectedParameter (scaleMetric a ha g) (η - ContMDiffMap.const (Real.log a / 2)) ψ =
      selectedParameter g η ψ := by
  unfold selectedParameter
  rw [mass_scaleMetric hdim g η a ha, moment_scaleMetric hdim g η _ a ha]
  exact HyperbolicMinimization.minimizer_mul_smul _ _ (a ^ 2) (sq_pos_of_pos ha)

/-- The actual selected smooth exponent undergoes precisely the compensating translation. -/
theorem selectedExponent_scaleMetric (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : Coordinates E M) (a : ℝ) (ha : 0 < a) :
    selectedExponent (scaleMetric a ha g) (η - ContMDiffMap.const (Real.log a / 2)) ψ =
      selectedExponent g η ψ - ContMDiffMap.const (Real.log a / 2) := by
  ext x
  change selectedExponent (scaleMetric a ha g)
    (η - ContMDiffMap.const (Real.log a / 2)) ψ x =
      selectedExponent g η ψ x - Real.log a / 2
  rw [selectedExponent_apply, selectedExponent_apply,
    selectedParameter_scaleMetric hdim g η ψ a ha]
  change (η x - Real.log a / 2) - _ = (η x - _) - Real.log a / 2
  ring

/-- Positive metric scaling leaves the actual candidate metric unchanged. -/
theorem candidateMetric_scaleMetric (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : Coordinates E M) (a : ℝ) (ha : 0 < a) :
    candidateMetric (scaleMetric a ha g) (η - ContMDiffMap.const (Real.log a / 2)) ψ =
      candidateMetric g η ψ := by
  simp only [candidateMetric, selectedExponent_scaleMetric hdim g η ψ a ha]
  exact SmoothRiemannianMetric.conformalMetric_scaleMetric_sub g a ha _

omit [CompactSpace M] in
/-- The same actual sphere diffeomorphism represents the scaled metric with translated exponent. -/
theorem roundRepresentative_scaleMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (a : ℝ) (ha : 0 < a) :
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (scaleMetric a ha g) (η - ContMDiffMap.const (Real.log a / 2)) := by
  rw [SmoothRiemannianMetric.conformalMetric_scaleMetric_sub]
  exact hψ

/-- Arbitrary actual representatives of the scaled input give the same intrinsic exponent shift. -/
theorem selectedExponent_scaleMetric_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (a : ℝ) (ha : 0 < a)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (scaleMetric a ha g) θ) :
    selectedExponent (scaleMetric a ha g) θ (coordinatesOfDiffeomorph χ) =
      selectedExponent g η (coordinatesOfDiffeomorph ψ) -
        ContMDiffMap.const (Real.log a / 2) := by
  rw [selectedExponent_eq_of_roundRepresentatives (scaleMetric a ha g) θ
    (η - ContMDiffMap.const (Real.log a / 2)) χ ψ hχ
    (roundRepresentative_scaleMetric g η ψ hψ a ha)]
  exact selectedExponent_scaleMetric (model_dimension ψ) g η (coordinatesOfDiffeomorph ψ) a ha

/-- Arbitrary actual scaled representatives give literally the original candidate metric. -/
theorem candidateMetric_scaleMetric_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (a : ℝ) (ha : 0 < a)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (scaleMetric a ha g) θ) :
    candidateMetric (scaleMetric a ha g) θ (coordinatesOfDiffeomorph χ) =
      candidateMetric g η (coordinatesOfDiffeomorph ψ) := by
  simp only [candidateMetric]
  rw [selectedExponent_scaleMetric_of_roundRepresentatives g η θ ψ χ hψ a ha hχ]
  exact SmoothRiemannianMetric.conformalMetric_scaleMetric_sub g a ha _

/-- Varying positive scales and one continuous valid base family give continuous exponents,
even when the valid scaled representatives are chosen discontinuously. -/
theorem continuous_scaledSelectedExponent_of_roundRepresentatives
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (hca : Continuous a)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (g p)) (θ p)) :
    Continuous (fun p => selectedExponent (scaleMetric (a p) (ha p) (g p))
      (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he (p : P) := selectedExponent_scaleMetric_of_roundRepresentatives
    (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  simp_rw [he]
  exact (continuous_selectedExponent_of_continuous hg hη hψ).sub
    (continuous_constExponent.comp ((hca.log (fun p => (ha p).ne')).div_const 2))

/-- Scale invariance gives a continuous candidate even for arbitrary positive scale choices. -/
theorem continuous_scaledCandidateMetric_of_roundRepresentatives
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (a : P → ℝ) (ha : ∀ p, 0 < a p)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (g p)) (θ p)) :
    Continuous (fun p => candidateMetric (scaleMetric (a p) (ha p) (g p))
      (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he (p : P) := candidateMetric_scaleMetric_of_roundRepresentatives
    (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  simp_rw [he]
  exact continuous_candidateMetric_of_continuous hg hη hψ

/-- Arbitrary filters preserve the scaled exponent when the genuine base data
and positive scales converge. -/
theorem tendsto_scaledSelectedExponent_of_roundRepresentatives
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric g₀ η₀)
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hca : Tendsto a l (𝓝 a₀))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (g p)) (θ p))
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (scaleMetric a₀ ha₀ g₀) θ₀) :
    Tendsto (fun p => selectedExponent (scaleMetric (a p) (ha p) (g p))
      (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (selectedExponent (scaleMetric a₀ ha₀ g₀) θ₀ (coordinatesOfDiffeomorph χ₀))) := by
  have he (p : P) := selectedExponent_scaleMetric_of_roundRepresentatives
    (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  rw [selectedExponent_scaleMetric_of_roundRepresentatives g₀ η₀ θ₀ ψ₀ χ₀
    hrψ₀ a₀ ha₀ hrχ₀]
  simp_rw [he]
  exact (tendsto_selectedExponent hg hη hψ).sub
    ((continuous_constExponent.tendsto (Real.log a₀ / 2)).comp
      (((Real.continuousAt_log ha₀.ne').tendsto.comp hca).div_const 2))

/-- The scale-invariant candidate has filter limits without convergence
of the positive scale choices. -/
theorem tendsto_scaledCandidateMetric_of_roundRepresentatives
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric g₀ η₀)
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (g p)) (θ p))
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (scaleMetric a₀ ha₀ g₀) θ₀) :
    Tendsto (fun p => candidateMetric (scaleMetric (a p) (ha p) (g p))
      (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (candidateMetric (scaleMetric a₀ ha₀ g₀) θ₀ (coordinatesOfDiffeomorph χ₀))) := by
  have he (p : P) := candidateMetric_scaleMetric_of_roundRepresentatives
    (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  rw [candidateMetric_scaleMetric_of_roundRepresentatives g₀ η₀ θ₀ ψ₀ χ₀
    hrψ₀ a₀ ha₀ hrχ₀]
  simp_rw [he]
  exact tendsto_candidateMetric hg hη hψ

end SphericalNormalization
