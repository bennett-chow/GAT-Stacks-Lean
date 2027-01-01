/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapSeminorms
import RicciFlow.Geometry.Manifold.SmoothScalarCovariantDerivatives
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-!
# Intrinsic covariant seminorms on smooth scalar functions

For a fixed smooth Riemannian metric, the actual iterated Levi-Civita derivatives
of a scalar function define pointwise seminorms. Compactness permits their
suprema over the manifold and finite maxima over derivative order.
-/

noncomputable section
open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
  simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)

private def scalarFieldLM :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 0 where
  toFun f := Tensor0SField.fromScalarField ∞ f f.contMDiff
  map_add' f h := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext
    intro v
    simp only [Tensor0SField.fromScalarField_apply, ContMDiffSection.coe_add,
      Pi.add_apply, Tensor0SSpace.add_apply, ContMDiffMap.coe_add]
  map_smul' a f := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext
    intro v
    simp only [Tensor0SField.fromScalarField_apply, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, ContMDiffMap.coe_smul, RingHom.id_apply]

/-- The actual iterated covariant derivative of a smooth scalar function is linear. -/
def covariantDerivativeLM (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (r : ℕ) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ]
      Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ (0 + r) where
  toFun f := iterCov g 0 (scalarFieldLM f) r
  map_add' f h := by rw [map_add, iterCov_add]
  map_smul' a f := by
    rw [map_smul, DifferentialGeometry.Geometry.Tensor.iterCov_smul]
    rfl

/-- The derivative map uses the pinned scalar tensor field and covariant iteration. -/
@[simp]
theorem covariantDerivativeLM_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    covariantDerivativeLM g r f =
      iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) r := rfl

/-- The intrinsic Hilbert-Schmidt norm of a scalar covariant derivative at one point. -/
def covariantPointSeminorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (x : M) : Seminorm ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  Seminorm.of (fun f => tensor0SFiberNorm g x (0 + r) (covariantDerivativeLM g r f x))
    (fun f h => by
      rw [map_add]
      exact sqrt_normSq0S_add_le g x (0 + r) _ _)
    (fun a f => by
      rw [map_smul]
      exact sqrt_normSq0S_smul g x (0 + r) a _)

/-- The pointwise seminorm evaluates to the genuine intrinsic derivative norm. -/
theorem covariantPointSeminorm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (x : M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    covariantPointSeminorm g r x f =
      tensor0SFiberNorm g x (0 + r)
        (iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) r x) := rfl

/-- For a fixed function and order, the intrinsic derivative norm is continuous on the base. -/
theorem continuous_covariantPointSeminorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Continuous (fun x => covariantPointSeminorm g r x f) :=
  Real.continuous_sqrt.comp (normSq0S_cont g (covariantDerivativeLM g r f))

/-- At derivative order zero the intrinsic seminorm is the scalar absolute value. -/
@[simp]
theorem covariantPointSeminorm_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : covariantPointSeminorm g 0 x f = |f x| := by
  change Real.sqrt (f x * f x) = |f x|
  rw [← pow_two, Real.sqrt_sq_eq_abs]

variable [CompactSpace M]

private theorem bddAbove_covariantPointSeminorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) : BddAbove (range (covariantPointSeminorm g r)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro f
  exact (isCompact_range (continuous_covariantPointSeminorm g r f)).bddAbove

/-- Uniform intrinsic seminorm of a fixed derivative order on a compact manifold. -/
def covariantOrderSeminorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) : Seminorm ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  Seminorm.of (fun f => ⨆ x : M, covariantPointSeminorm g r x f)
    (fun f h => by
      simp only [← Seminorm.iSup_apply (bddAbove_covariantPointSeminorm g r)]
      exact map_add_le_add _ f h)
    (fun a f => by
      simp only [← Seminorm.iSup_apply (bddAbove_covariantPointSeminorm g r)]
      exact map_smul_eq_mul _ a f)

/-- The uniform seminorm is exactly the supremum of the intrinsic pointwise norms. -/
theorem covariantOrderSeminorm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    covariantOrderSeminorm g r f = ⨆ x : M, covariantPointSeminorm g r x f :=
  rfl

/-- Every pointwise intrinsic derivative norm is bounded by its uniform seminorm. -/
theorem covariantPointSeminorm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (x : M) : covariantPointSeminorm g r x ≤ covariantOrderSeminorm g r :=
  fun f => le_ciSup (Seminorm.bddAbove_range_iff.mp
    (bddAbove_covariantPointSeminorm g r) f) x

/-- Uniform bounds for all pointwise norms bound the covariant order seminorm. -/
theorem covariantOrderSeminorm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (r : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, covariantPointSeminorm g r x f ≤ C) :
    covariantOrderSeminorm g r f ≤ C := by
  rw [covariantOrderSeminorm_apply]
  exact Real.iSup_le h hC

/-- Maximum of the uniform intrinsic covariant derivative seminorms through order `m`. -/
def covariantSeminorm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (m : ℕ) : Seminorm ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  (Finset.range (m + 1)).sup (covariantOrderSeminorm g)

/-- Each derivative order up to `m` is controlled by the covariant `Cᵐ` seminorm. -/
theorem covariantOrderSeminorm_le_covariantSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {j m : ℕ} (hjm : j ≤ m) :
    covariantOrderSeminorm g j ≤ covariantSeminorm g m :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjm))

/-- Uniform bounds on every derivative through order `m` bound the finite-order seminorm. -/
theorem covariantSeminorm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (m : ℕ) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ m, ∀ x, covariantPointSeminorm g j x f ≤ C) :
    covariantSeminorm g m f ≤ C :=
  Seminorm.finset_sup_apply_le hC fun j hj =>
    covariantOrderSeminorm_le g j f hC (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Every covariant pointwise norm up to the specified order is controlled by the seminorm. -/
theorem covariantPointSeminorm_le_covariantSeminorm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {j m : ℕ} (hjm : j ≤ m) (x : M) :
    covariantPointSeminorm g j x ≤ covariantSeminorm g m :=
  (covariantPointSeminorm_le g j x).trans (covariantOrderSeminorm_le_covariantSeminorm g hjm)

/-- On an empty manifold every intrinsic covariant seminorm is zero. -/
theorem covariantSeminorm_eq_zero_of_isEmpty [IsEmpty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (m : ℕ) : covariantSeminorm g m = 0 := by
  apply le_antisymm
  · intro f
    exact covariantSeminorm_le g m f (le_refl 0) (fun _ _ x => isEmptyElim x)
  · exact bot_le

/-- The zeroth covariant seminorm is the ordinary uniform norm of the scalar function. -/
@[simp]
theorem covariantSeminorm_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : covariantSeminorm g 0 f = ‖toContinuousMap f‖ := by
  apply le_antisymm
  · apply covariantSeminorm_le g 0 f (norm_nonneg _)
    intro j hj x
    have : j = 0 := by omega
    subst j
    rw [covariantPointSeminorm_zero, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (toContinuousMap f) x
  · apply (ContinuousMap.norm_le (toContinuousMap f) (apply_nonneg _ _)).mpr
    intro x
    rw [toContinuousMap_apply, Real.norm_eq_abs, ← covariantPointSeminorm_zero g x f]
    exact covariantPointSeminorm_le_covariantSeminorm g (le_refl 0) x f

end SmoothMapTopology
