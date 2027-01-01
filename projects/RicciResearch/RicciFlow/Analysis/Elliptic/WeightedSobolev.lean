/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.Defs
import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothBridge
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Weighted Dirichlet forms on the canonical Sobolev completion

The form is defined on the existing `H1Compl`, using bounded multiplication and
the bounded first-order operator `gradInnerCLM`. Its value on smooth functions
is the integral of the actual Riemannian gradient pairing against the weight.
This construction does not assume existence of a weighted Poisson solution.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The continuous weighted Dirichlet form on the usual first Sobolev space. -/
def weightedDirichletForm (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (smoothMulH1Compl g ρ) -
    (innerSL ℝ).bilinearComp (H1ComplToLp g)
      ((H1ComplToLp g).comp (smoothMulH1Compl g ρ)) -
    (innerSL ℝ).bilinearComp (gradInnerCLM g ρ) (H1ComplToLp g)

/-- The formula used to construct the bounded form. -/
theorem weightedDirichletForm_apply (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedDirichletForm g ρ u v =
      ⟪u, smoothMulH1Compl g ρ v⟫_ℝ -
        ⟪H1ComplToLp g u, H1ComplToLp g (smoothMulH1Compl g ρ v)⟫_ℝ -
        ⟪gradInnerCLM g ρ u, H1ComplToLp g v⟫_ℝ := rfl

private theorem inner_smoothToLp (g : SmoothRiemannianMetric I M)
    (u v : SmoothScalar g) :
    ⟪smoothToLp g u, smoothToLp g v⟫_ℝ =
      ∫ x, u.toFun x * v.toFun x ∂riemannianVolumeMeasure I M g := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp u.memLp_two, MemLp.coeFn_toLp v.memLp_two]
    with x hu hv
  simp only [smoothToLp_apply, hu, hv, Real.inner_apply]

private theorem inner_gradInnerSmooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    ⟪gradInnerSmooth g ρ u, smoothToLp g v⟫_ℝ =
      ∫ x, v.toFun x * g.inner x (gradFun g ρ x) (gradFun g u.toFun x)
        ∂riemannianVolumeMeasure I M g := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gradInnerSmooth_coeFn g ρ u, MemLp.coeFn_toLp v.memLp_two]
    with x hu hv
  simp only [smoothToLp_apply, hu, hv, Real.inner_apply]
  ring

/-- On smooth functions this is exactly the weighted Riemannian energy. -/
theorem weightedDirichletForm_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    weightedDirichletForm g ρ (smoothToH1Compl g u) (smoothToH1Compl g v) =
      ∫ x, ρ x * g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x)
        ∂riemannianVolumeMeasure I M g := by
  rw [weightedDirichletForm_apply, smoothMulH1Compl_smoothToH1Compl,
    inner_smoothToH1Compl_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
    H1ComplToLp_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
    gradInnerCLM_smoothToH1Compl, inner_smoothToLp, inner_gradInnerSmooth]
  simp only [smoothScalarH1Inner, add_sub_cancel_left]
  have hvol : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h₁ : Integrable (fun x => ρ x *
      g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x))
        (riemannianVolumeMeasure I M g) :=
    (ρ.contMDiff.continuous.mul (u.continuous_inner_grad v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun x => v.toFun x *
      g.inner x (gradFun g ρ x) (gradFun g u.toFun x))
        (riemannianVolumeMeasure I M g) :=
    (v.smooth.continuous.mul (gradInnerSmooth_continuous g ρ u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun x => g.inner x (gradFun g u.toFun x)
      (gradFun g (smoothScalarMulFun g ρ v).toFun x)) =
      (fun x => ρ x * g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x) +
        v.toFun x * g.inner x (gradFun g ρ x) (gradFun g u.toFun x)) := by
    funext x
    rw [gradFun_smoothScalarMulFun, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, g.symm x (gradFun g u.toFun x) (gradFun g ρ x)]
  change (∫ x, g.inner x (gradFun g u.toFun x)
      (gradFun g (smoothScalarMulFun g ρ v).toFun x) ∂riemannianVolumeMeasure I M g) - _ = _
  rw [he, integral_add h₁ h₂, add_sub_cancel_right]

/-- Symmetry holds on the full Sobolev completion. -/
theorem weightedDirichletForm_symm (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedDirichletForm g ρ u v = weightedDirichletForm g ρ v u := by
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : H1Compl g => weightedDirichletForm g ρ u v =
      weightedDirichletForm g ρ v u) u v ?_ ?_
  · exact isClosed_eq
      (((weightedDirichletForm g ρ).continuous.comp continuous_fst).clm_apply continuous_snd)
      (((weightedDirichletForm g ρ).continuous.comp continuous_snd).clm_apply continuous_fst)
  · intro u v
    change weightedDirichletForm g ρ (smoothToH1Compl g u) (smoothToH1Compl g v) =
      weightedDirichletForm g ρ (smoothToH1Compl g v) (smoothToH1Compl g u)
    rw [weightedDirichletForm_smooth, weightedDirichletForm_smooth]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => congrArg (ρ x * ·) (g.symm x _ _)))

/-- Nonnegative density gives a nonnegative form on the whole first Sobolev space. -/
theorem weightedDirichletForm_nonneg (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x, 0 ≤ ρ x) (u : H1Compl g) :
    0 ≤ weightedDirichletForm g ρ u u := by
  refine UniformSpace.Completion.induction_on
    (p := fun v : H1Compl g => 0 ≤ weightedDirichletForm g ρ v v) u ?_ ?_
  · exact isClosed_le continuous_const
      ((weightedDirichletForm g ρ).continuous.clm_apply continuous_id)
  · intro u
    change 0 ≤ weightedDirichletForm g ρ (smoothToH1Compl g u) (smoothToH1Compl g u)
    rw [weightedDirichletForm_smooth]
    exact integral_nonneg (fun x => mul_nonneg (hρ x) (metric_inner_self_nonneg g x _))

/-- The density-weighted scalar pairing, on the same canonical Sobolev space. -/
def weightedL2Form (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] H1Compl g →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (H1ComplToLp g)
    ((H1ComplToLp g).comp (smoothMulH1Compl g ρ))

/-- The scalar pairing has the expected integral on smooth representatives. -/
theorem weightedL2Form_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    weightedL2Form g ρ (smoothToH1Compl g u) (smoothToH1Compl g v) =
      ∫ x, ρ x * (u.toFun x * v.toFun x) ∂riemannianVolumeMeasure I M g := by
  change ⟪H1ComplToLp g (smoothToH1Compl g u),
    H1ComplToLp g (smoothMulH1Compl g ρ (smoothToH1Compl g v))⟫_ℝ = _
  rw [smoothMulH1Compl_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
    H1ComplToLp_smoothToH1Compl, inner_smoothToLp]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    simp only [smoothScalarMulFun_toFun]; ring))

/-- The scalar form is symmetric on the Sobolev completion. -/
theorem weightedL2Form_symm (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u v : H1Compl g) :
    weightedL2Form g ρ u v = weightedL2Form g ρ v u := by
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : H1Compl g => weightedL2Form g ρ u v = weightedL2Form g ρ v u) u v ?_ ?_
  · exact isClosed_eq
      (((weightedL2Form g ρ).continuous.comp continuous_fst).clm_apply continuous_snd)
      (((weightedL2Form g ρ).continuous.comp continuous_snd).clm_apply continuous_fst)
  · intro u v
    change weightedL2Form g ρ (smoothToH1Compl g u) (smoothToH1Compl g v) =
      weightedL2Form g ρ (smoothToH1Compl g v) (smoothToH1Compl g u)
    rw [weightedL2Form_smooth, weightedL2Form_smooth]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => congrArg (ρ x * ·) (mul_comm _ _)))

/-- A pointwise lower bound on the density controls the full Sobolev norm. -/
theorem weightedForms_control_H1 (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (m : ℝ) (hm : ∀ x, m ≤ ρ x) (u : H1Compl g) :
    m * ‖u‖ ^ 2 ≤ weightedL2Form g ρ u u + weightedDirichletForm g ρ u u := by
  refine UniformSpace.Completion.induction_on
    (p := fun v : H1Compl g => m * ‖v‖ ^ 2 ≤ weightedL2Form g ρ v v +
      weightedDirichletForm g ρ v v) u ?_ ?_
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (((weightedL2Form g ρ).continuous.clm_apply continuous_id).add
        ((weightedDirichletForm g ρ).continuous.clm_apply continuous_id))
  · intro u
    change m * ‖(u : H1Compl g)‖ ^ 2 ≤
      weightedL2Form g ρ (smoothToH1Compl g u) (smoothToH1Compl g u) +
      weightedDirichletForm g ρ (smoothToH1Compl g u) (smoothToH1Compl g u)
    rw [UniformSpace.Completion.norm_coe, SmoothScalar.norm_sq_eq_inner_self,
      weightedL2Form_smooth, weightedDirichletForm_smooth]
    change m * ((∫ x, u.toFun x * u.toFun x ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g u.toFun x) (gradFun g u.toFun x)
        ∂riemannianVolumeMeasure I M g) ≤ _
    rw [mul_add, ← integral_const_mul, ← integral_const_mul]
    have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    apply add_le_add
    · apply integral_mono
      · exact (u.integrable_mul u).const_mul m
      · exact (ρ.contMDiff.continuous.mul (u.continuous_mul u)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        exact mul_le_mul_of_nonneg_right (hm x) (mul_self_nonneg _)
    · apply integral_mono
      · exact (u.integrable_inner_grad u).const_mul m
      · exact (ρ.contMDiff.continuous.mul
          (u.continuous_inner_grad u)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        exact mul_le_mul_of_nonneg_right (hm x) (metric_inner_self_nonneg g x _)

/-- Integration against the smooth density extends continuously to `H1Compl`. -/
def weightedMean (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] ℝ :=
  (innerSL ℝ (smoothToLp g ⟨ρ, ρ.contMDiff⟩)).comp (H1ComplToLp g)

/-- Agreement of the Sobolev mean with the actual integral. -/
theorem weightedMean_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u : SmoothScalar g) :
    weightedMean g ρ (smoothToH1Compl g u) =
      ∫ x, ρ x * u.toFun x ∂riemannianVolumeMeasure I M g := by
  change ⟪smoothToLp g ⟨ρ, ρ.contMDiff⟩, H1ComplToLp g (smoothToH1Compl g u)⟫_ℝ = _
  rw [H1ComplToLp_smoothToH1Compl, inner_smoothToLp]

/-- The constant unit function as an element of the canonical Sobolev space. -/
def oneH1 (g : SmoothRiemannianMetric I M) : H1Compl g :=
  smoothToH1Compl g ⟨fun _ => 1, contMDiff_const⟩

/-- The mean of the constant unit is the mass of the density. -/
theorem weightedMean_oneH1 (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    weightedMean g ρ (oneH1 g) = ∫ x, ρ x ∂riemannianVolumeMeasure I M g := by
  rw [oneH1, weightedMean_smooth]
  simp only [mul_one]

/-- Subtracting the weighted mean, for use with a probability density. -/
def weightedCenter (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] H1Compl g :=
  ContinuousLinearMap.id ℝ _ - (weightedMean g ρ).smulRight (oneH1 g)

/-- Centering preserves smooth representatives. -/
theorem weightedCenter_smooth (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u : SmoothScalar g) :
    weightedCenter g ρ (smoothToH1Compl g u) =
      smoothToH1Compl g (u - weightedMean g ρ (smoothToH1Compl g u) •
        (⟨fun _ => 1, contMDiff_const⟩ : SmoothScalar g)) := by
  simp only [weightedCenter, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_smul, oneH1]

/-- Centering has zero mean when the density has total mass one. -/
theorem weightedMean_center (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hρ : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    (u : H1Compl g) : weightedMean g ρ (weightedCenter g ρ u) = 0 := by
  change weightedMean g ρ (u - weightedMean g ρ u • oneH1 g) = 0
  rw [map_sub, map_smul, weightedMean_oneH1, hρ, smul_eq_mul, mul_one, sub_self]

/-- A mean-zero Sobolev function is fixed by centering. -/
theorem weightedCenter_eq_self (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (u : H1Compl g) (hu : weightedMean g ρ u = 0) :
    weightedCenter g ρ u = u := by
  change u - weightedMean g ρ u • oneH1 g = u
  rw [hu, zero_smul, sub_zero]

/-- A smooth Poincaré estimate extends to the actual mean-zero Sobolev space. -/
theorem weightedPoincare_H1 (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hρ : (∫ x, ρ x ∂riemannianVolumeMeasure I M g) = 1)
    (C : ℝ)
    (hP : ∀ u : SmoothScalar g,
      (∫ x, ρ x * u.toFun x ∂riemannianVolumeMeasure I M g) = 0 →
      (∫ x, ρ x * (u.toFun x * u.toFun x) ∂riemannianVolumeMeasure I M g) ≤
        C * ∫ x, ρ x * g.inner x (gradFun g u.toFun x) (gradFun g u.toFun x)
          ∂riemannianVolumeMeasure I M g)
    (u : H1Compl g) (hu : weightedMean g ρ u = 0) :
    weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u := by
  have hall : ∀ v : H1Compl g,
      weightedL2Form g ρ (weightedCenter g ρ v) (weightedCenter g ρ v) ≤
        C * weightedDirichletForm g ρ (weightedCenter g ρ v) (weightedCenter g ρ v) := by
    intro v
    refine UniformSpace.Completion.induction_on
      (p := fun v : H1Compl g =>
        weightedL2Form g ρ (weightedCenter g ρ v) (weightedCenter g ρ v) ≤
          C * weightedDirichletForm g ρ (weightedCenter g ρ v) (weightedCenter g ρ v))
      v ?_ ?_
    · exact isClosed_le
        (((weightedL2Form g ρ).continuous.comp
          (weightedCenter g ρ).continuous).clm_apply (weightedCenter g ρ).continuous)
        (continuous_const.mul (((weightedDirichletForm g ρ).continuous.comp
          (weightedCenter g ρ).continuous).clm_apply (weightedCenter g ρ).continuous))
    · intro w
      change weightedL2Form g ρ (weightedCenter g ρ (smoothToH1Compl g w))
        (weightedCenter g ρ (smoothToH1Compl g w)) ≤
          C * weightedDirichletForm g ρ (weightedCenter g ρ (smoothToH1Compl g w))
            (weightedCenter g ρ (smoothToH1Compl g w))
      rw [weightedCenter_smooth, weightedL2Form_smooth, weightedDirichletForm_smooth]
      apply hP
      rw [← weightedMean_smooth, ← weightedCenter_smooth]
      exact weightedMean_center g ρ hρ _
  simpa only [weightedCenter_eq_self g ρ u hu] using hall u

/-- The closed subspace of Sobolev functions with weighted mean zero. -/
def weightedMeanZero (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) :
    Submodule ℝ (H1Compl g) := (weightedMean g ρ).ker

instance weightedMeanZero_completeSpace (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : CompleteSpace (weightedMeanZero g ρ) :=
  (weightedMean g ρ).isClosed_ker.completeSpace_coe

/-- The Dirichlet form restricted to the normalized Sobolev space. -/
def normalizedWeightedDirichletForm (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) :
    weightedMeanZero g ρ →L[ℝ] weightedMeanZero g ρ →L[ℝ] ℝ :=
  (weightedDirichletForm g ρ).bilinearComp
    (weightedMeanZero g ρ).subtypeL (weightedMeanZero g ρ).subtypeL

/-- Positivity of the density and Poincaré imply coercivity in the usual H1 norm. -/
theorem normalizedWeightedDirichletForm_coercive (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u) :
    IsCoercive (normalizedWeightedDirichletForm g ρ) := by
  refine ⟨m / (C+1), div_pos hm (by linarith), ?_⟩
  intro u
  have hu : weightedMean g ρ (u : H1Compl g) = 0 := u.property
  have hp := hP u hu
  have hb := weightedForms_control_H1 g ρ m hρ u
  change m / (C+1) * ‖(u : H1Compl g)‖ * ‖(u : H1Compl g)‖ ≤
    weightedDirichletForm g ρ u u
  calc
    _ = (m * ‖(u : H1Compl g)‖ ^ 2) / (C+1) := by ring
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by nlinarith)

/-- The weak normalized weighted Poisson problem has one solution for every
continuous load. The coercivity used here is derived from density bounds and
Poincaré, rather than included as a Poisson-existence assumption. -/
theorem existsUnique_weightedWeakSolution (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) {m C : ℝ} (hm : 0 < m) (hρ : ∀ x, m ≤ ρ x) (hC : 0 ≤ C)
    (hP : ∀ u : H1Compl g, weightedMean g ρ u = 0 →
      weightedL2Form g ρ u u ≤ C * weightedDirichletForm g ρ u u)
    (ℓ : StrongDual ℝ (weightedMeanZero g ρ)) :
    ∃! u : weightedMeanZero g ρ, ∀ v : weightedMeanZero g ρ,
      weightedDirichletForm g ρ u v = ℓ v := by
  let hc := normalizedWeightedDirichletForm_coercive g ρ hm hρ hC hP
  let A := hc.continuousLinearEquivOfBilin
  let u := A.symm ((InnerProductSpace.toDual ℝ (weightedMeanZero g ρ)).symm ℓ)
  have hu : ∀ v : weightedMeanZero g ρ, weightedDirichletForm g ρ u v = ℓ v := by
    intro v
    change normalizedWeightedDirichletForm g ρ u v = ℓ v
    rw [← hc.continuousLinearEquivOfBilin_apply]
    change ⟪A (A.symm ((InnerProductSpace.toDual ℝ (weightedMeanZero g ρ)).symm ℓ)), v⟫_ℝ = ℓ v
    rw [A.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  refine ⟨u, hu, ?_⟩
  intro w hw
  apply A.injective
  apply ext_inner_right ℝ
  intro v
  change ⟪hc.continuousLinearEquivOfBilin w, v⟫_ℝ =
    ⟪hc.continuousLinearEquivOfBilin u, v⟫_ℝ
  rw [hc.continuousLinearEquivOfBilin_apply, hc.continuousLinearEquivOfBilin_apply]
  exact (hw v).trans (hu v).symm

end RicciFlow.Analysis
