/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialCylinder
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-! # Intrinsic curvature-jet norms at moving centers

The Gram matrix, inverse Gram matrix, and all covariant tensor components are
taken at the same points. Their finite contractions recover the physical norms
after passing through an actual local isometry.
-/

noncomputable section
open Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian BryantBlueprint NormalEndChart
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) (n := ∞)
private abbrev b₄ : Module.Basis (Fin 4) ℝ Cart := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
variable {ι : Type*} {L : Filter ι} {p : ι → Cart} {x : Cart} {g : ι → Metric₄} {G : Metric₄}

/-- The intrinsic squared norm of every covariant derivative converges if the
metric jets and covariant tensor jets converge in the same coordinates. -/
theorem tendsto_covariant_tensor_normSq {r : ℕ} {A : ι → Cov r} {U : Cov r}
    (hg : JetsConverge L p x (fun i => euclideanGram (g i)) (euclideanGram G))
    (hA : ∀ v : Fin r → Cart, JetsConverge L p x (fun i y => A i y v) (fun y => U y v))
    (k : ℕ) :
    Tendsto (fun i => normSq0S (g i) (p i) (r+k) (iterCov (g i) r (A i) k (p i))) L
      (𝓝 (normSq0S G x (r+k) (iterCov G r U k x))) := by
  let N (m : Metric₄) (B : Cov r) (y : Cart) := normSq0S m y (r+k) (iterCov m r B k y)
  have he (m : Metric₄) (B : Cov r) (y : Cart) : N m B y =
      ∑ a : Fin (r+k) → Fin 4, ∑ b : Fin (r+k) → Fin 4,
        (∏ t, inverseBasisGram (x := y) m b₄ (a t) (b t)) *
          modelCovComponent m B k (fun t => b₄ (a t)) y *
          modelCovComponent m B k (fun t => b₄ (b t)) y :=
    normSq0S_eq_coord m y (r+k) b₄ _ (basisGram_inverse m b₄) _
  change Tendsto (fun i => N (g i) (A i) (p i)) L (𝓝 (N G U x))
  simp_rw [he]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    ((tendsto_finsetProd _ fun t _ => (invGram_component_jets hg (a t) (b t)).value).mul
      (modelCovComponent_jetsConverge hg hA k _).value).mul
        (modelCovComponent_jetsConverge hg hA k _).value

private theorem rm_components (m : Metric₄) (y : Cart) (v : Fin 4 → Cart) :
    metricRm04 m y v = metricRm04StandardAt m y (v 0) (v 1) (v 2) (v 3) := by
  change metricRm04At m y v = metricRm04At m y
    (vec4 (I := I₄) (x := y) (v 0) (v 1) (v 2) (v 3))
  apply congrArg (metricRm04At m y)
  funext i
  fin_cases i <;> rfl

/-- Metric jet convergence controls the norm of the full curvature tensor with
all its covariant derivatives at the moving physical centers. -/
theorem tendsto_spatial_curvature_jet_normSq
    (hg : JetsConverge L p x (fun i => euclideanGram (g i)) (euclideanGram G)) (k : ℕ) :
    Tendsto (fun i => normSq0S (g i) (p i) (4+k) (iterCov (g i) 4 (metricRm04 (g i)) k (p i))) L
      (𝓝 (normSq0S G x (4+k) (iterCov G 4 (metricRm04 G) k x))) := by
  apply tendsto_covariant_tensor_normSq hg _ k
  intro v
  apply (metricRm04_jetsConverge hg (v 0) (v 1) (v 2) (v 3)).congr
  · exact .of_forall fun i => .of_forall fun y => (rm_components (g i) y v).symm
  · exact .of_forall fun y => (rm_components G y v).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]

/-- Every curvature derivative has the same intrinsic squared norm before
and after pulling back through an actual local coordinate diffeomorphism. -/
theorem curvature_jet_normSq_localPull [T2Space M] (m : SmoothRiemannianMetric I₄ M) (F : Cart → M)
    (hF : IsLocalDiffeomorph I₄ I₄ ∞ F) (k : ℕ) (y : Cart) :
    let H := localPullMetric m F hF
    normSq0S H y (4+k) (iterCov H 4 (metricRm04 H) k y) =
      normSq0S m (F y) (4+k) (iterCov m 4 (metricRm04 m) k (F y)) :=
  Geometry.Tensor.normSq0S_iterCov_localPullMetric m F hF _ _
    (fun z v => Geometry.Tensor.metricRm04At_localPullMetric m F hF z v) k y

theorem scalar_jet_normSq_localPull [T3Space M] (m : SmoothRiemannianMetric I₄ M) (F : Cart → M)
    (hF : IsLocalDiffeomorph I₄ I₄ ∞ F) (k : ℕ) (y : Cart) :
    let H := localPullMetric m F hF
    normSq0S H y (0+k) (iterCov H 0 (scalarCurvatureTensor H) k y) =
      normSq0S m (F y) (0+k) (iterCov m 0 (scalarCurvatureTensor m) k (F y)) := by
  apply Geometry.Tensor.normSq0S_iterCov_localPullMetric
  intro z v
  rw [scalarCurvatureTensor_apply,scalarCurvatureTensor_apply,metricScalarAt_localPull]

/-- In a cylinder chart the covariant differential of the scalar curvature is zero. -/
theorem scalar_jet_one_zero_of_constant (m : Metric₄) (c : ℝ) (hc : ∀ z, metricScalarAt m z = c)
    (y : Cart) : normSq0S m y 1 (iterCov m 0 (scalarCurvatureTensor m) 1 y) = 0 := by
  have h : iterCov m 0 (scalarCurvatureTensor m) 1 y = 0 := by
    apply tensor0SSpace_ext (I := I₄) 1 y
    intro v
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    conv_lhs => rw [hv,scalarCurvatureTensor_covStep_apply,show metricScalarAt m = fun _ => c
      from funext hc,mvfderiv_const]
    rfl
  exact (normSq0S_eq_zero_iff m y _ _).mpr h

end BryantLaw
