/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Pullback of the Ricci tensor by a smooth map of arbitrary codimension

The pointwise operation uses Qin's tangent-to-model maps. The smoothness proof
uses the local-frame argument from Qin's cross-manifold tensor pullback and
evaluates the ambient Ricci bilinear form on vector fields along the map.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [J.Boundaryless]

private def ricciPullbackValue (u : M → N) (g : SmoothRiemannianMetric J N) (x : M) :
    Tensor0SSpace 2 I x :=
  Tensor0SSpace.ofModel (I := I) (x := x) ((Tensor0SSpace.toModel (metricRicciAt g (u x)))
    |>.compContinuousLinearMap (fun _ : Fin 2 => tangentLinearMapToModel (mfderiv I J u x)))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem ricciPullbackValue_eval (u : M → N) (g : SmoothRiemannianMetric J N)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    ricciPullbackValue u g x v = ricciTensor g (u x) (mfderiv I J u x (v 0))
      (mfderiv I J u x (v 1)) := by
  change Tensor0SSpace.eval (ricciPullbackValue u g x) v = _
  rw [ricciPullbackValue, Tensor0SSpace.eval_ofModel,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply,
    Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]
  rw [← metricRicciAt_apply_eq_ricciTensor]
  congr 1
  funext a
  fin_cases a <;> simp [vec2]

/-- The ambient Ricci tensor pulled back to a smooth map's domain. -/
def pullbackRicciField (u : M → N) (hu : ContMDiff I J ∞ u) (g : SmoothRiemannianMetric J N) :
    Tensor0SField (I := I) (M := M) (n := ∞) 2 := by
  classical
  unfold Tensor0SField
  let := tensor0SBundleTopology (I := I) (M := M) 2
  refine ⟨ricciPullbackValue u g, fun p => ?_⟩
  rw [contMDiffAt_section]
  let coords (x : M) := ((trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 I x) p) ⟨x, ricciPullbackValue u g x⟩).2
  let e := trivializationAt E (TangentSpace I : M → Type _) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  obtain ⟨V, hV⟩ := (e.isLocalFrameOn_localFrame_baseSet I (∞ : WithTop ℕ∞) (chartModelBasis E))
    |>.exists_contMDiffSection_eqOn_nhd e.open_baseSet hp
  have hs (i j : Fin (Module.finrank ℝ E)) : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M =>
      ricciTensor g (u x) (mfderiv I J u x (V i x)) (mfderiv I J u x (V j x))) p := by
    have hvec (k : Fin (Module.finrank ℝ E)) := (hu.contMDiff_tangentMap (le_refl _)).comp
      (V k).contMDiff
    have ht := ContMDiff.clm_bundle_apply₂
      (E₁ := fun y : N => TangentSpace J y) (E₂ := fun y : N => TangentSpace J y)
      (E₃ := fun _ : N => ℝ) (b := u) (ψ := fun x => ricciTensor g (u x))
      (v := fun x => mfderiv I J u x (V i x)) (w := fun x => mfderiv I J u x (V j x))
      ((ricciTensor_contMDiff g).comp hu) (hvec i) (hvec j)
    exact (contMDiffAt_totalSpace.mp (ht p)).2
  have hcoords (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x => eval0SCLE (E := E) 2 (coords x) σ) p := by
    apply (hs (σ 0) (σ 1)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hp, hV] with x hx hv
    rw [eval0SCLE_apply]
    dsimp only [coords]
    rw [Tensor0SSpace.trivializationAt_apply, ricciPullbackValue_eval]
    have hslot (k : Fin (Module.finrank ℝ E)) : e.symmL ℝ x (chartModelBasis E k) = V k x := by
      rw [hv k, Trivialization.localFrame_apply_of_mem_baseSet (hx := hx)]
      exact e.symmL_apply hx _
    rw [hslot, hslot]
  have hfull := (eval0SCLE (E := E) 2).symm.toContinuousLinearMap.contMDiffAt.comp p
    (contMDiffAt_pi_space.mpr hcoords)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
    using hfull

theorem pullbackRicciField_apply (u : M → N) (hu : ContMDiff I J ∞ u)
    (g : SmoothRiemannianMetric J N) (x : M) (v w : TangentSpace I x) :
    pullbackRicciField u hu g x (vec2 (I := I) v w) =
      ricciTensor g (u x) (mfderiv I J u x v) (mfderiv I J u x w) := by
  change ricciPullbackValue u g x (vec2 v w) = _
  simpa [vec2] using
    ricciPullbackValue_eval u g x (vec2 (I := I) v w)

end DifferentialGeometry.Geometry
