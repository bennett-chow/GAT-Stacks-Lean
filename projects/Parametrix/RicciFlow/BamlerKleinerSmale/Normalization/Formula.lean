/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Factor
import RicciFlow.Geometry.Integration.RiemannianMomentsContinuity
import RicciFlow.Geometry.Metric.SmoothMetricConformalTopology

/-!
# The smooth normalization candidate from actual coordinate data

The actual Riemannian moment minimizer selects a smooth logarithmic exponent and
an actual conformal metric. The associated integral is minimized uniquely within
the displayed parameter family. Roundness, exhaustion of round conformal factors,
and independence from developing-map choices are separate geometric obligations.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RoundThreeSphere

namespace SphericalNormalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual positive exponential weight, regarded as a continuous function. -/
def weight (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : C(M, ℝ) :=
  SmoothMapTopology.toContinuousMap (PositiveSmoothFunctions.exp (-η)).val

/-- The continuous weight is literally the negative exponential of the supplied exponent. -/
@[simp] theorem weight_apply (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    weight η x = Real.exp (-(η x)) := rfl

/-- Supplied nonconstant unit coordinates and the actual exponential weight are admissible. -/
def admissible (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    RiemannianMoments.Admissible M Ambient :=
  ⟨(weight η, SmoothMapTopology.toEuclidean ψ.val), fun x => Real.exp_pos (-(η x)),
    ψ.property.1, ψ.property.2⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The genuine exponential weight varies continuously from smooth to continuous functions. -/
theorem continuous_weight : Continuous (weight (E := E) (M := M)) :=
  SmoothMapTopology.continuous_toContinuousMap.comp
    (continuous_subtype_val.comp (PositiveSmoothFunctions.continuous_exp.comp continuous_neg))

/-- The literal admissible moment data depend continuously on the smooth input functions. -/
theorem continuous_admissible :
    Continuous (fun z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M => admissible z.1 z.2) := by
  have hc : Continuous (fun z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M =>
      (weight z.1, SmoothMapTopology.toEuclidean z.2.val)) :=
    (continuous_weight.comp continuous_fst).prodMk
      (SmoothMapTopology.continuous_toEuclidean.comp
        (continuous_subtype_val.comp continuous_snd))
  exact hc.subtype_mk _

variable [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- The existing explicit minimizer of the actual geometric mass and moment. -/
def selectedParameter (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) : Ambient :=
  HyperbolicMinimization.minimizer (WeightedSphereMoments.mass μ(g) (weight η))
    (WeightedSphereMoments.moment μ(g) (weight η) (SmoothMapTopology.toEuclidean ψ.val))

/-- The actual selected parameter varies jointly continuously with all three geometric inputs. -/
theorem continuous_selectedParameter :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) => selectedParameter z.1 z.2.1 z.2.2) :=
  (RiemannianMoments.continuous_minimizer (E := E) (M := M) (V := Ambient)).comp
    (f := fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) => (z.1, admissible z.2.1 z.2.2))
    (continuous_fst.prodMk (continuous_admissible.comp continuous_snd))

/-- The smooth logarithmic exponent selected by the actual moment minimizer. -/
def selectedExponent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  exponent (selectedParameter g η ψ) η ψ.toUnit

/-- The selected smooth exponent has the literal logarithmic normalization value. -/
theorem selectedExponent_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) (x : M) :
    selectedExponent g η ψ x = η x - Real.log
      (Real.sqrt (1 + ‖selectedParameter g η ψ‖ ^ 2) -
        ⟪selectedParameter g η ψ, SmoothMapTopology.toEuclidean ψ.val x⟫_ℝ) := by
  rw [selectedExponent, exponent_apply, factor_apply]
  rfl

/-- The selected exponent depends jointly continuously in the full smooth scalar topology. -/
theorem continuous_selectedExponent :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) => selectedExponent z.1 z.2.1 z.2.2) :=
  (continuous_exponent (E := E) (M := M)).comp
    (f := fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) =>
        (selectedParameter z.1 z.2.1 z.2.2, (z.2.1, z.2.2.toUnit)))
    (continuous_selectedParameter.prodMk
      (continuous_snd.fst.prodMk ((continuous_subtype_val.comp continuous_snd.snd).subtype_mk _)))

/-- Zero actual vector moment selects the original exponent, without an exceptional formula. -/
theorem selectedExponent_of_moment_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M)
    (hB : WeightedSphereMoments.moment μ(g) (weight η)
      (SmoothMapTopology.toEuclidean ψ.val) = 0) : selectedExponent g η ψ = η := by
  simp only [selectedExponent, selectedParameter, hB, HyperbolicMinimization.minimizer,
    smul_zero, exponent_zero]

/-- The candidate metric is the pinned conformal metric of the actual selected smooth exponent. -/
def candidateMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    SmoothRiemannianMetric 𝓘(ℝ, E) M := conformalMetric g (selectedExponent g η ψ)

/-- The actual candidate metric has the prescribed conformal tangent inner products. -/
theorem candidateMetric_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (candidateMetric g η ψ).inner x v w =
      Real.exp (2 * selectedExponent g η ψ x) * g.inner x v w := rfl

/-- The existing tensor field of the candidate is the actual conformally weighted tensor. -/
theorem candidateMetric_tensor (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    Tensor0SBundle.metricTensorField (candidateMetric g η ψ) =
      SmoothTensorTopology.weight (SmoothRiemannianMetric.conformalFactor (selectedExponent g η ψ))
        (Tensor0SBundle.metricTensorField g) :=
  SmoothRiemannianMetric.metricTensorField_conformalMetric g (selectedExponent g η ψ)

/-- The candidate metric varies jointly continuously in the actual smooth metric topology. -/
theorem continuous_candidateMetric :
    Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) => candidateMetric z.1 z.2.1 z.2.2) :=
  (SmoothRiemannianMetric.continuous_conformalMetric (E := E) (M := M)).comp
    (f := fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × Coordinates E M) =>
        (selectedExponent z.1 z.2.1 z.2.2, z.1))
    (continuous_selectedExponent.prodMk continuous_fst)

/-- The actual normalization integral for a member of the displayed smooth factor family. -/
def objective (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : UnitCoordinates E M) (c : Ambient) : ℝ :=
  ∫ x, Real.exp (-(exponent c η ψ x)) ∂μ(g)

/-- The actual exponential integral equals precisely the genuine weighted-moment objective. -/
theorem objective_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : UnitCoordinates E M) (c : Ambient) :
    objective g η ψ c = WeightedSphereMoments.objective μ(g) (weight η)
      (SmoothMapTopology.toEuclidean ψ.val) c := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change Real.exp (-(exponent c η ψ x)) =
      weight η x * (Real.sqrt (1 + ‖c‖ ^ 2) - ⟪SmoothMapTopology.toEuclidean ψ.val x, c⟫_ℝ)
    rw [exp_neg_exponent, factor_apply]
    change Real.exp (-(η x)) * _ = Real.exp (-(η x)) * _
    rw [real_inner_comm c]

private theorem coefficients_strict (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    ‖WeightedSphereMoments.moment μ(g) (weight η) (SmoothMapTopology.toEuclidean ψ.val)‖ <
      WeightedSphereMoments.mass μ(g) (weight η) :=
  RiemannianMoments.norm_moment_lt_mass g _ _ (fun x => Real.exp_pos (-(η x)))
    ψ.property.1 ψ.property.2

/-- The actual exponential integral satisfies the sharp global moment bound. -/
theorem lower_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) (c : Ambient) :
    Real.sqrt ((WeightedSphereMoments.mass μ(g) (weight η)) ^ 2 -
      ‖WeightedSphereMoments.moment μ(g) (weight η) (SmoothMapTopology.toEuclidean ψ.val)‖ ^ 2) ≤
      objective g η ψ.toUnit c := by
  rw [objective_eq, RiemannianMoments.objective_eq]
  exact HyperbolicMinimization.lower_bound (coefficients_strict g η ψ) c

/-- The selected parameter attains the exact value of the actual exponential integral. -/
theorem objective_selectedParameter (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    objective g η ψ.toUnit (selectedParameter g η ψ) =
      Real.sqrt ((WeightedSphereMoments.mass μ(g) (weight η)) ^ 2 -
        ‖WeightedSphereMoments.moment μ(g) (weight η)
          (SmoothMapTopology.toEuclidean ψ.val)‖ ^ 2) := by
  rw [objective_eq]
  exact RiemannianMoments.objective_minimizer g _ _ (fun x => Real.exp_pos (-(η x)))
    ψ.property.1 ψ.property.2

/-- The displayed parameter family has exactly the actual selected global minimizing parameter. -/
theorem isMinOn_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) (c : Ambient) :
    IsMinOn (objective g η ψ.toUnit) univ c ↔ c = selectedParameter g η ψ := by
  have he : objective g η ψ.toUnit = WeightedSphereMoments.objective μ(g) (weight η)
      (SmoothMapTopology.toEuclidean ψ.val) := funext (objective_eq g η ψ.toUnit)
  rw [he]
  exact RiemannianMoments.isMinOn_iff g _ _ (fun x => Real.exp_pos (-(η x)))
    ψ.property.1 ψ.property.2 c

/-- Every minimizing member of the displayed family has exactly the selected smooth exponent. -/
theorem exponent_eq_selected_of_isMinOn (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) (c : Ambient)
    (hc : IsMinOn (objective g η ψ.toUnit) univ c) :
    exponent c η ψ.toUnit = selectedExponent g η ψ := by
  rw [(isMinOn_iff g η ψ c).mp hc]
  rfl

/-- Independent continuous geometric input families have continuous selected smooth exponents. -/
theorem continuous_selectedExponent_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → Coordinates E M} (hg : Continuous g) (hη : Continuous η) (hψ : Continuous ψ) :
    Continuous (fun p => selectedExponent (g p) (η p) (ψ p)) :=
  (continuous_selectedExponent (E := E) (M := M)).comp
    (f := fun p => (g p, (η p, ψ p))) (hg.prodMk (hη.prodMk hψ))

/-- Arbitrary simultaneous input filters preserve convergence of the actual selected exponent. -/
theorem tendsto_selectedExponent {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → Coordinates E M} {ψ₀ : Coordinates E M}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀)) (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    Tendsto (fun p => selectedExponent (g p) (η p) (ψ p)) l
      (𝓝 (selectedExponent g₀ η₀ ψ₀)) :=
  ((continuous_selectedExponent (E := E) (M := M)).tendsto (g₀, (η₀, ψ₀))).comp
    (f := fun p => (g p, (η p, ψ p))) (hg.prodMk_nhds (hη.prodMk_nhds hψ))

/-- Continuous geometric input families give continuous actual candidate metrics. -/
theorem continuous_candidateMetric_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → Coordinates E M} (hg : Continuous g) (hη : Continuous η) (hψ : Continuous ψ) :
    Continuous (fun p => candidateMetric (g p) (η p) (ψ p)) :=
  (continuous_candidateMetric (E := E) (M := M)).comp
    (f := fun p => (g p, (η p, ψ p))) (hg.prodMk (hη.prodMk hψ))

/-- Arbitrary simultaneous input filters preserve convergence of actual candidate metrics. -/
theorem tendsto_candidateMetric {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → Coordinates E M} {ψ₀ : Coordinates E M}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀)) (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    Tendsto (fun p => candidateMetric (g p) (η p) (ψ p)) l
      (𝓝 (candidateMetric g₀ η₀ ψ₀)) :=
  ((continuous_candidateMetric (E := E) (M := M)).tendsto (g₀, (η₀, ψ₀))).comp
    (f := fun p => (g p, (η p, ψ p))) (hg.prodMk_nhds (hη.prodMk_nhds hψ))

end SphericalNormalization
