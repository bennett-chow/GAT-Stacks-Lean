/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian

/-! # The weighted Laplacian as a linear map on normalized smooth functions -/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Weighted integration on smooth functions, with its actual linear laws. -/
def smoothWeightedMean (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ where
  toFun u := ∫ y, u y ∂weightedVolume g f
  map_add' u v := integral_add
    (u.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (v.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c u := integral_const_mul c (fun y => u y)

/-- The space of smooth functions whose weighted integral vanishes. -/
def smoothWeightedMeanZero (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    Submodule ℝ C^∞⟮I, M; ℝ⟯ := (smoothWeightedMean g f).ker

/-- Membership means precisely zero integral, without a boundary condition. -/
theorem mem_smoothWeightedMeanZero (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) :
    u ∈ smoothWeightedMeanZero g f ↔ (∫ y, u y ∂weightedVolume g f) = 0 := Iff.rfl

/-- The bilinear integral pairing of smooth functions against the actual weight. -/
def smoothWeightedPairing (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ C^∞⟮I, M; ℝ⟯).compr₂ (smoothWeightedMean g f)

/-- The pairing is the integral of the product, with no totalized-integral ambiguity. -/
theorem smoothWeightedPairing_apply (g : SmoothRiemannianMetric I M)
    (f u v : C^∞⟮I, M; ℝ⟯) :
    smoothWeightedPairing g f u v = ∫ y, u y * v y ∂weightedVolume g f := rfl

variable [I.Boundaryless]

/-- The positive weighted Laplacian, bundled as a linear operator on smooth functions. -/
def positiveWeightedLaplacianLinear (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun u := ⟨positiveWeightedLaplacian g f u, (weightedLaplacian_contMDiff g f u).neg⟩
  map_add' u v := by
    ext y
    exact (congrArg Neg.neg (weightedLaplacian_add g f u v y)).trans (neg_add _ _)
  map_smul' c u := by
    ext y
    change -weightedLaplacian g f (c • u) y = c * -weightedLaplacian g f u y
    rw [weightedLaplacian_const_smul, mul_neg]

omit [CompactSpace M] in
/-- Evaluation of the bundled operator is the geometric weighted Laplacian. -/
theorem positiveWeightedLaplacianLinear_apply (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (y : M) :
    positiveWeightedLaplacianLinear g f u y = positiveWeightedLaplacian g f u y := rfl

/-- The smooth weighted Dirichlet form, bundled bilinearly using Green's identity. -/
def smoothWeightedEnergy (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ :=
  (smoothWeightedPairing g f).compl₂ (positiveWeightedLaplacianLinear g f)

/-- The bilinear energy is exactly the integral of the geometric gradient pairing. -/
theorem smoothWeightedEnergy_apply (g : SmoothRiemannianMetric I M)
    (f u v : C^∞⟮I, M; ℝ⟯) :
    smoothWeightedEnergy g f u v =
      ∫ y, g.inner y (gradFun g u y) (gradFun g v y) ∂weightedVolume g f :=
  positiveWeightedLaplacian_green g f u v

/-- Zero weighted Dirichlet energy forces a smooth function to be constant. -/
theorem exists_eq_const_of_smoothWeightedEnergy_eq_zero [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯)
    (hu : smoothWeightedEnergy g f u u = 0) : ∃ c : ℝ, ∀ y, u y = c := by
  rw [smoothWeightedEnergy_apply, integral_weightedVolume] at hu
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (fun y =>
      g.inner y (gradFun g u y) (gradFun g u y) * Real.exp (-f y)) :=
    (DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g u).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (metric_inner_self_nonneg g y _) (Real.exp_pos _).le) hi).mp hu
  have hz : ∀ y, gradFun g u y = 0 := by
    intro y
    have heq := congrFun (Measure.eq_of_ae_eq hae hc continuous_zero) y
    have hn := (mul_eq_zero.mp heq).resolve_right (Real.exp_ne_zero _)
    by_contra hne
    exact (g.pos y _ hne).ne' hn
  have hl : IsLocallyConstant (fun y => u y) := by
    apply isLocallyConstant_of_mfderiv_eq_zero (u.contMDiff.mdifferentiable (by simp))
    intro y
    ext v
    rw [← inner_gradFun g u y v, hz y]
    exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L v) (map_zero (g.inner y))
  obtain ⟨c, hc⟩ := hl.exists_eq_const
  exact ⟨c, fun y => congrFun hc y⟩

/-- On the normalized smooth space, zero energy is equivalent to the zero function. -/
theorem smoothWeightedEnergy_self_eq_zero_iff [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    [IsProbabilityMeasure (weightedVolume g f)] (u : smoothWeightedMeanZero g f) :
    smoothWeightedEnergy g f u.val u.val = 0 ↔ u = 0 := by
  constructor
  · intro hu
    obtain ⟨c, hc⟩ := exists_eq_const_of_smoothWeightedEnergy_eq_zero g f u.val hu
    have hm : (∫ y, u.val y ∂weightedVolume g f) = 0 := u.property
    simp only [hc, integral_const, probReal_univ, one_smul] at hm
    apply Subtype.ext
    ext y
    exact (hc y).trans hm
  · intro hu
    subst u
    exact map_zero (smoothWeightedEnergy g f 0)

/-- The geometric operator preserves the normalized space by Green's identity. -/
def normalizedWeightedLaplacian (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    smoothWeightedMeanZero g f →ₗ[ℝ] smoothWeightedMeanZero g f :=
  ((positiveWeightedLaplacianLinear g f).codRestrict (smoothWeightedMeanZero g f)
    (fun u => integral_positiveWeightedLaplacian g f u)).comp
      (smoothWeightedMeanZero g f).subtype

/-- Normalization changes the space but not the differential operator. -/
theorem normalizedWeightedLaplacian_apply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (u : smoothWeightedMeanZero g f) (y : M) :
    (normalizedWeightedLaplacian g f u).val y = positiveWeightedLaplacian g f u.val y := rfl

/-- On a connected probability-weighted manifold the normalized operator is injective. -/
theorem normalizedWeightedLaplacian_injective [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    [IsProbabilityMeasure (weightedVolume g f)] :
    Function.Injective (normalizedWeightedLaplacian g f) := by
  intro u v h
  apply Subtype.ext
  apply eq_of_positiveWeightedLaplacian_eq_of_integral_eq g f u.val v.val
  · intro y
    exact congrArg (fun w : smoothWeightedMeanZero g f => w.val y) h
  · exact u.property.trans v.property.symm

end RicciFlow.Geometry.Operator
