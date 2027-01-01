/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorCore
import RicciFlow.Geometry.Measure.VectorMassProjection
import RicciFlow.Geometry.Flow.RicciFlow.ReversedVectorGalerkin
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projection onto native finite vector cores in completed tensor L2

The embedding is the canonical covector-evaluation tensor followed by completion. Its injectivity
comes from physical mass positivity. Orthogonal projection onto its finite range gives a continuous
linear coefficient map, with coefficient-one energy bounds and agreement with smooth physical mass
projection. No density, Sobolev regularity or PDE limit is asserted.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (g : SmoothRiemannianMetric I M)
  (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))

/-- The canonical smooth vector core embedded continuously into completed tensor L2. -/
def vectorCoreToL2 : V →L[ℝ] TensorL2 1 0 g :=
  ((UniformSpace.Completion.toComplL : SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g).toLinearMap.comp
    (vectorCoreToTensor g J hJ)).toContinuousLinearMap

/-- The completed embedding is exactly completion of the original covector-evaluation tensor. -/
@[simp] theorem vectorCoreToL2_apply (v : V) :
    vectorCoreToL2 g J hJ v = (vectorCoreToTensor g J hJ v : TensorL2 1 0 g) := rfl

/-- The native completed pairing is the actual finite-core mass. -/
theorem inner_vectorCoreToL2 (v w : V) :
    ⟪vectorCoreToL2 g J hJ v, vectorCoreToL2 g J hJ w⟫_ℝ =
      vectorGalerkinMass g J hJ v w :=
  inner_vectorCoreToTensor g J hJ v w

/-- The completed core norm squared is physical mass, not the arbitrary coefficient norm. -/
theorem norm_sq_vectorCoreToL2 (v : V) :
    ‖vectorCoreToL2 g J hJ v‖ ^ 2 = vectorGalerkinMass g J hJ v v := by
  rw [← real_inner_self_eq_norm_sq, inner_vectorCoreToL2]

/-- Actual physical positivity makes the canonical completed core injective. -/
theorem vectorCoreToL2_injective (hJi : Function.Injective J) :
    Function.Injective (vectorCoreToL2 g J hJ) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  by_contra hn
  have hp := vectorGalerkinMass_pos g J hJ hJi hn
  have hz : vectorGalerkinMass g J hJ v v = 0 := by
    rw [← norm_sq_vectorCoreToL2 g J hJ, hv, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact (ne_of_gt hp) hz

/-- The actual finite completed range is closed. -/
theorem vectorCoreToL2_isClosed_range :
    IsClosed ((vectorCoreToL2 g J hJ).range : Set (TensorL2 1 0 g)) :=
  (vectorCoreToL2 g J hJ).range.closed_of_finiteDimensional

/-- Canonical ambient orthogonal projection onto the actual completed finite vector range. -/
def vectorL2Projection : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  (vectorCoreToL2 g J hJ).range.starProjection

private def coreRangeEquiv (hJi : Function.Injective J) :
    V ≃L[ℝ] (vectorCoreToL2 g J hJ).range :=
  (LinearEquiv.ofInjective (vectorCoreToL2 g J hJ).toLinearMap
    (vectorCoreToL2_injective g J hJ hJi)).toContinuousLinearEquiv

/-- The unique coefficient map of the native orthogonal projection, as a continuous linear map. -/
def vectorL2ProjectionCoeff (hJi : Function.Injective J) : TensorL2 1 0 g →L[ℝ] V :=
  (coreRangeEquiv g J hJ hJi).symm.toContinuousLinearMap.comp
    (vectorCoreToL2 g J hJ).range.orthogonalProjectionOnto

/-- The projection and its coefficient commute with the canonical completed embedding. -/
theorem vectorL2Projection_eq_core (hJi : Function.Injective J) (u : TensorL2 1 0 g) :
    vectorL2Projection g J hJ u =
      vectorCoreToL2 g J hJ (vectorL2ProjectionCoeff g J hJ hJi u) := by
  have h := (coreRangeEquiv g J hJ hJi).apply_symm_apply
    ((vectorCoreToL2 g J hJ).range.orthogonalProjectionOnto u)
  exact (congrArg Subtype.val h).symm

/-- Each projected completed field has exactly one coefficient in the original core. -/
theorem existsUnique_vectorL2ProjectionCoeff (hJi : Function.Injective J)
    (u : TensorL2 1 0 g) :
    ∃! v : V, vectorCoreToL2 g J hJ v = vectorL2Projection g J hJ u := by
  refine ⟨vectorL2ProjectionCoeff g J hJ hJi u,
    (vectorL2Projection_eq_core g J hJ hJi u).symm, ?_⟩
  intro v hv
  exact vectorCoreToL2_injective g J hJ hJi
    (hv.trans (vectorL2Projection_eq_core g J hJ hJi u))

/-- The coefficient map is unique among continuous linear lifts of the native projection. -/
theorem vectorL2ProjectionCoeff_unique (hJi : Function.Injective J)
    (q : TensorL2 1 0 g →L[ℝ] V)
    (hq : (vectorCoreToL2 g J hJ).comp q = vectorL2Projection g J hJ) :
    q = vectorL2ProjectionCoeff g J hJ hJi := by
  ext u
  apply vectorCoreToL2_injective g J hJ hJi
  exact (congrArg (fun f : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g => f u) hq).trans
    (vectorL2Projection_eq_core g J hJ hJi u)

/-- A represented finite-core vector is fixed by the native orthogonal projection. -/
theorem vectorL2Projection_on_range (v : V) :
    vectorL2Projection g J hJ (vectorCoreToL2 g J hJ v) = vectorCoreToL2 g J hJ v :=
  (vectorCoreToL2 g J hJ).range.starProjection_eq_self_iff.mpr ⟨v, rfl⟩

/-- The coefficient of a represented finite-core vector is its original coefficient. -/
theorem vectorL2ProjectionCoeff_on_range (hJi : Function.Injective J) (v : V) :
    vectorL2ProjectionCoeff g J hJ hJi (vectorCoreToL2 g J hJ v) = v := by
  apply vectorCoreToL2_injective g J hJ hJi
  rw [← vectorL2Projection_eq_core, vectorL2Projection_on_range]

/-- The actual completed residual pairs to zero with every native core vector. -/
theorem vectorL2Projection_orthogonal (u : TensorL2 1 0 g) (v : V) :
    ⟪u - vectorL2Projection g J hJ u, vectorCoreToL2 g J hJ v⟫_ℝ = 0 :=
  (vectorCoreToL2 g J hJ).range.starProjection_inner_eq_zero u _ ⟨v, rfl⟩

/-- The constructed coefficient solves the actual physical-mass normal equation. -/
theorem vectorL2ProjectionCoeff_normal (hJi : Function.Injective J)
    (u : TensorL2 1 0 g) (v : V) :
    vectorGalerkinMass g J hJ (vectorL2ProjectionCoeff g J hJ hJi u) v =
      ⟪u, vectorCoreToL2 g J hJ v⟫_ℝ := by
  have h := vectorL2Projection_orthogonal g J hJ u v
  rw [inner_sub_left, vectorL2Projection_eq_core g J hJ hJi,
    inner_vectorCoreToL2] at h
  exact (sub_eq_zero.mp h).symm

/-- The completed projection satisfies the coefficient-one Pythagorean identity. -/
theorem vectorL2Projection_pythagoras (u : TensorL2 1 0 g) :
    ‖u‖ ^ 2 = ‖vectorL2Projection g J hJ u‖ ^ 2 +
      ‖u - vectorL2Projection g J hJ u‖ ^ 2 := by
  simpa only [vectorL2Projection, Submodule.starProjection_orthogonal_val] using
    Submodule.norm_sq_eq_add_norm_sq_starProjection u (vectorCoreToL2 g J hJ).range

/-- The canonical residual minimizes squared distance to the actual finite core. -/
theorem vectorL2Projection_best_approximation (u : TensorL2 1 0 g) (q : V) :
    ‖u - vectorL2Projection g J hJ u‖ ^ 2 ≤ ‖u - vectorCoreToL2 g J hJ q‖ ^ 2 := by
  have h : ‖u - vectorL2Projection g J hJ u‖ ≤ ‖u - vectorCoreToL2 g J hJ q‖ := by
    rw [vectorL2Projection, Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, fun z hz => by obtain ⟨w, rfl⟩ := hz; exact norm_nonneg _⟩
      (⟨vectorCoreToL2 g J hJ q, ⟨q, rfl⟩⟩ : (vectorCoreToL2 g J hJ).range)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The ambient native orthogonal projection is a contraction. -/
theorem norm_vectorL2Projection_le (u : TensorL2 1 0 g) :
    ‖vectorL2Projection g J hJ u‖ ≤ ‖u‖ :=
  (vectorCoreToL2 g J hJ).range.norm_starProjection_apply_le u

/-- Physical projected mass is bounded by the squared norm of arbitrary completed initial data. -/
theorem vectorL2ProjectionCoeff_mass_le (hJi : Function.Injective J) (u : TensorL2 1 0 g) :
    vectorGalerkinMass g J hJ (vectorL2ProjectionCoeff g J hJ hJi u)
      (vectorL2ProjectionCoeff g J hJ hJi u) ≤ ‖u‖ ^ 2 := by
  rw [← norm_sq_vectorCoreToL2, ← vectorL2Projection_eq_core g J hJ hJi]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_vectorL2Projection_le g J hJ u) 2

/-- On any compact smooth covector-evaluation representative, the completed coefficient is exactly
    the physical smooth mass projection coefficient. -/
theorem vectorL2ProjectionCoeff_eq_vectorMassProjection (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    (S : SmoothCcTensor g 1 0) (hS : S.toSection = covectorEvaluationField U) :
    vectorL2ProjectionCoeff g J hJ hJi (S : TensorL2 1 0 g) =
      vectorMassProjection g J hJ hJi U hU := by
  apply vectorMassProjection_eq_of_normal
  intro v
  rw [vectorL2ProjectionCoeff_normal, vectorCoreToL2_apply,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change tensorInnerPointwise g 1 0 x (TensorRSSpace.toModel (S.toSection x))
      (TensorRSSpace.toModel (interiorProduct 0 x (J v x))) = g.inner x (U x) (J v x)
    rw [hS]
    exact tensorInnerPointwise_interiorProduct_zero g x (U x) (J v x)

/-- Every compact smooth tangent field has its native representative, and the constructed completed
    projection agrees exactly with physical smooth projection on it. -/
theorem vectorL2ProjectionCoeff_smooth (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    ∃ S : SmoothCcTensor g 1 0, S.toSection = covectorEvaluationField U ∧
      vectorL2ProjectionCoeff g J hJ hJi (S : TensorL2 1 0 g) =
        vectorMassProjection g J hJ hJi U hU := by
  let L := LinearMap.toSpanSingleton ℝ _ U
  have hL : ∀ a, HasCompactSupport (L a : ∀ x, TangentSpace I x) := by
    intro a
    apply HasCompactSupport.intro hU
    intro x hx
    change a • U x = 0
    have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    exact (congrArg (fun z : TangentSpace I x => a • z) hz).trans (smul_zero a)
  let S := vectorCoreToTensor g L hL 1
  have hS : S.toSection = covectorEvaluationField U := by
    change covectorEvaluationField (L 1) = covectorEvaluationField U
    congr 1
    exact one_smul ℝ U
  exact ⟨S, hS, vectorL2ProjectionCoeff_eq_vectorMassProjection g J hJ hJi U hU S hS⟩

end DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- Construct reversed finite evolution from canonical projection of arbitrary completed data. -/
theorem exists_reversed_vectorGalerkin_from_completed_initial_norm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T K : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -K ≤ metricScalarAt (S.family.metric (c - t)) x)
    (u : TensorL2 1 0 (S.family.metric c)) :
    ∃ γ : ℝ → V, γ 0 = vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u ∧
      ContinuousOn γ (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
        HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
        ∀ v : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w v +
          vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) v = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤
          ‖u‖ ^ 2 * Real.exp (K * t)) ∧
      IntervalIntegrable (fun t =>
        vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        2 * (∫ s in (0 : ℝ)..t,
          vectorDirichletForm (S.family.metric (c - s)) J hJ (γ s) (γ s)) ≤
        ‖u‖ ^ 2 *
          (1 + max K 0 * t * Real.exp (max K 0 * t)) := by
  let p := vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u
  obtain ⟨γ, hγ0, hγcont, hγsol, hm, hi, he⟩ :=
    exists_reversed_vectorGalerkin_with_energy S hS J hJ hJi hT hreg hscalar p
  have hp := vectorL2ProjectionCoeff_mass_le (S.family.metric c) J hJ hJi u
  refine ⟨γ, hγ0, hγcont, hγsol, ?_, hi, ?_⟩
  · intro t ht
    exact (hm t ht).trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  · intro t ht
    exact (he t ht).trans (mul_le_mul_of_nonneg_right hp (by
      have ht0 : 0 ≤ t := ht.1
      positivity))

end DifferentialGeometry.PDE.RicciFlow
end
