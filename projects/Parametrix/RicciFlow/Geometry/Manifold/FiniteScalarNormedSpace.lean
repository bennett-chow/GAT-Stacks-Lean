/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarGlobalNorms
import RicciFlow.Geometry.Manifold.FiniteScalarCovariantAlgebra
import RicciFlow.Geometry.Manifold.CompactChartCover
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The intrinsic normed space of actual finitely differentiable scalar functions

The norm is the supremum of the sum of the genuine finite covariant tensor
norms. This constructs the normed space on the original Cm functions, without
completing arbitrary jet fields or imposing smoothness on the input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
namespace FiniteCovariantComponents
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private def lowerScalarLM (m : ℕ) (j : Fin (m + 1)) :
    C^m⟮I, M; ℝ⟯ →ₗ[ℝ] C^j.val⟮I, M; ℝ⟯ where
  toFun f := ⟨f, f.contMDiff.of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def finiteCovariantOrderPointSeminorm (g : SmoothRiemannianMetric I M)
    (m : ℕ) (j : Fin (m + 1)) (x : M) : Seminorm ℝ C^m⟮I, M; ℝ⟯ :=
  Seminorm.of (fun f => tensor0SFiberNorm g x (0 + j.val)
    ((finiteScalarCovariantTensorLM g j.val x).comp (lowerScalarLM m j) f))
    (fun f h => by
      rw [map_add]
      exact sqrt_normSq0S_add_le g x (0 + j.val) _ _)
    (fun c f => by
      rw [map_smul]
      exact sqrt_normSq0S_smul g x (0 + j.val) c _)

/-- The sum of actual intrinsic derivative norms at a point is a seminorm
on the original bundled finite-Cm scalar functions. -/
def finiteCovariantPointSeminorm (g : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    Seminorm ℝ C^m⟮I, M; ℝ⟯ := ∑ j : Fin (m + 1), finiteCovariantOrderPointSeminorm g m j x

/-- The point seminorm is exactly the genuine finite intrinsic norm sum. -/
theorem finiteCovariantPointSeminorm_apply (g : SmoothRiemannianMetric I M) (m : ℕ)
    (x : M) (f : C^m⟮I, M; ℝ⟯) :
    finiteCovariantPointSeminorm g m x f = finiteCovariantPointNorm g m f f.contMDiff x := by
  simp only [finiteCovariantPointSeminorm, sum_apply]
  rfl

variable [CompactSpace M]

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- A compact manifold has a covering finite family of compact genuine
extended-chart cores, including when the manifold is empty. -/
theorem exists_finite_preferred_core_cover :
    ∃ S : Finset M, ∃ K : S → CompactPreferredChartCore I M,
      ∀ x : M, ∃ i, x ∈ (extChartAt I (K i).center).symm '' (K i).carrier := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  obtain ⟨S, K, hK, hc⟩ := exists_finite_compact_chart_cover (H := H) (M := M)
  let C (p : S) : CompactPreferredChartCore I M := {
    center := p
    carrier := I '' K p
    isCompact := (hK p).1.image I.continuous
    subset_target := by
      rw [extChartAt_target, ← I.image_eq]
      exact image_mono (hK p).2 }
  refine ⟨S, C, fun x => ?_⟩
  obtain ⟨p, hp, hxp, hxK⟩ := hc x
  refine ⟨⟨p, hp⟩, extChartAt I p x, ?_, ?_⟩
  · exact ⟨chartAt H p x, hxK, rfl⟩
  · exact (extChartAt I p).left_inv (by simpa only [extChartAt_source] using hxp)

private theorem bddAbove_finiteCovariantPointSeminorm (g : SmoothRiemannianMetric I M) (m : ℕ) :
    BddAbove (range (finiteCovariantPointSeminorm g m)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro f
  obtain ⟨S, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
  obtain ⟨_, _, h⟩ := exists_finiteCovariantNorm_observation_equivalence g K hc m
  simpa only [finiteCovariantPointSeminorm_apply] using (h f f.contMDiff).1

private theorem finiteCovariantNorm_eq_iSup (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : C^m⟮I, M; ℝ⟯) :
    finiteCovariantNorm g m f f.contMDiff = (⨆ x, finiteCovariantPointSeminorm g m x) f := by
  rw [Seminorm.iSup_apply (bddAbove_finiteCovariantPointSeminorm g m)]
  exact congrArg iSup (funext (fun x => (finiteCovariantPointSeminorm_apply g m x f).symm))

/-- The global intrinsic finite norm is a seminorm on actual Cm functions. -/
def finiteCovariantSeminorm (g : SmoothRiemannianMetric I M) (m : ℕ) :
    Seminorm ℝ C^m⟮I, M; ℝ⟯ :=
  Seminorm.of (fun f => finiteCovariantNorm g m f f.contMDiff)
    (fun f h => by
      rw [finiteCovariantNorm_eq_iSup g m (f + h),
        finiteCovariantNorm_eq_iSup g m f, finiteCovariantNorm_eq_iSup g m h]
      exact map_add_le_add _ f h)
    (fun c f => by
      rw [finiteCovariantNorm_eq_iSup g m (c • f), finiteCovariantNorm_eq_iSup g m f]
      exact map_smul_eq_mul _ c f)

/-- The intrinsic seminorm is exactly the stated supremum norm. -/
theorem finiteCovariantSeminorm_apply (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : C^m⟮I, M; ℝ⟯) : finiteCovariantSeminorm g m f = finiteCovariantNorm g m f f.contMDiff :=
  rfl

/-- The intrinsic finite norm separates actual functions; order zero
already rules out every nonzero function, including on a disconnected manifold. -/
theorem finiteCovariantSeminorm_eq_zero_iff (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : C^m⟮I, M; ℝ⟯) : finiteCovariantSeminorm g m f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    obtain ⟨S, K, hc⟩ := exists_finite_preferred_core_cover (I := I) (M := M)
    obtain ⟨C, _, h⟩ := exists_finiteCovariantNorm_observation_equivalence g K hc m
    have hb := (h f f.contMDiff).2.2.2
    change _ ≤ C * finiteCovariantSeminorm g m f at hb
    rw [hf, mul_zero] at hb
    have hz := (finiteChartJetObservation_norm_eq_zero_iff K hc m f f.contMDiff).mp
      (le_antisymm hb (norm_nonneg _))
    exact DFunLike.ext' hz
  · intro hf; rw [hf, map_zero]

/-- The actual bundled Cm functions with their fixed-background intrinsic norm. -/
@[instance_reducible]
def finiteCovariantNormedAddCommGroup (g : SmoothRiemannianMetric I M) (m : ℕ) :
    NormedAddCommGroup C^m⟮I, M; ℝ⟯ := by
  letI := (finiteCovariantSeminorm g m).toAddGroupSeminorm.toSeminormedAddCommGroup
  exact NormedAddCommGroup.ofSeparation
    (fun f hf => (finiteCovariantSeminorm_eq_zero_iff g m f).mp hf)

/-- Scalar multiplication has the genuine norm law in the intrinsic finite
normed space; no additional regularity is imposed on its elements. -/
@[instance_reducible]
def finiteCovariantNormedSpace (g : SmoothRiemannianMetric I M) (m : ℕ) :
    letI := finiteCovariantNormedAddCommGroup g m
    NormedSpace ℝ C^m⟮I, M; ℝ⟯ := by
  letI := finiteCovariantNormedAddCommGroup g m
  exact ⟨fun c f => (map_smul_eq_mul (finiteCovariantSeminorm g m) c f).le⟩

/-- The normed-space norm is exactly the intrinsic covariant supremum norm. -/
theorem norm_finiteCovariantNormedSpace (g : SmoothRiemannianMetric I M) (m : ℕ)
    (f : C^m⟮I, M; ℝ⟯) :
    letI := finiteCovariantNormedAddCommGroup g m
    ‖f‖ = finiteCovariantNorm g m f f.contMDiff := rfl

/-- The original bundled Cm scalar functions, with the background metric
recorded in the type so its intrinsic norm instances are unambiguous. -/
def IntrinsicScalarSpace (_g : SmoothRiemannianMetric I M) (m : ℕ) := C^m⟮I, M; ℝ⟯

namespace IntrinsicScalarSpace
variable (g : SmoothRiemannianMetric I M) (m : ℕ)
instance : AddCommGroup (IntrinsicScalarSpace g m) := inferInstanceAs (AddCommGroup C^m⟮I, M; ℝ⟯)
instance : Module ℝ (IntrinsicScalarSpace g m) := inferInstanceAs (Module ℝ C^m⟮I, M; ℝ⟯)
instance : FunLike (IntrinsicScalarSpace g m) M ℝ := inferInstanceAs (FunLike C^m⟮I, M; ℝ⟯ M ℝ)
instance : NormedAddCommGroup (IntrinsicScalarSpace g m) := finiteCovariantNormedAddCommGroup g m
instance : NormedSpace ℝ (IntrinsicScalarSpace g m) := finiteCovariantNormedSpace g m
instance : IsBoundedSMul ℝ (IntrinsicScalarSpace g m) := NormedSpace.toIsBoundedSMul

/-- Forget the selected norm while retaining the original finite function. -/
def toContMDiff (f : IntrinsicScalarSpace g m) : C^m⟮I, M; ℝ⟯ := f

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Every element is an actual function of exactly the original finite class. -/
theorem contMDiff (f : IntrinsicScalarSpace g m) : ContMDiff I 𝓘(ℝ, ℝ) m f :=
  (toContMDiff g m f).contMDiff

/-- The norm of the intrinsic space is the genuine covariant supremum norm. -/
theorem norm_eq (f : IntrinsicScalarSpace g m) :
    ‖f‖ = finiteCovariantNorm g m f (contMDiff g m f) := rfl

end IntrinsicScalarSpace
end FiniteCovariantComponents
