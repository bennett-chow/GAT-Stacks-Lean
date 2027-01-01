/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionCoefficients
/-!
# Exact pointwise norms of the actual constant-mode projection

The actual projected coefficient array is globally constant, so its normalized
metric pairing is constant even on a disconnected manifold. Integrating gives
the exact pointwise pairing and squared norm from the actual L2 projection.
The divided statement derives positive total volume from its evaluation point;
no nonempty or connectedness assumption is added. This is a finite-mode identity,
not an estimate upgrading general L2 forms to pointwise bounds.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Actual projected form pairings are globally constant, even on disconnected manifolds. -/
theorem normalizedMetric_frameMeanProjection_const {k : ℕ} (u v : FormL2 g k) (x y : M) :
    (normalizedMetric g k).inner x
      (frameMeanProjection g X hframe horth k u x) (frameMeanProjection g X hframe horth k v x) =
    (normalizedMetric g k).inner y
      (frameMeanProjection g X hframe horth k u y)
      (frameMeanProjection g X hframe horth k v y) := by
  rw [normalizedMetric_inner_eq_coefficients g X hframe horth,
    normalizedMetric_inner_eq_coefficients g X hframe horth]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [formCoefficient_frameMeanProjection_const g X hframe horth u a x y,
    formCoefficient_frameMeanProjection_const g X hframe horth v a x y]

/-- The actual projected pairing times volume equals its L2 pairing. -/
theorem volume_mul_normalizedMetric_frameMeanProjection {k : ℕ}
    (u v : FormL2 g k) (x : M) :
    (riemannianVolumeMeasure I M g).real Set.univ *
      (normalizedMetric g k).inner x
        (frameMeanProjection g X hframe horth k u x) (frameMeanProjection g X hframe horth k v x) =
    ⟪frameMeanProjectionL2 g X hframe horth k u,
      frameMeanProjectionL2 g X hframe horth k v⟫_ℝ := by
  rw [← toFormL2_frameMeanProjection, ← toFormL2_frameMeanProjection, toFormL2_inner,
    l2Pairing_apply]
  calc
    _ = ∫ _ : M, (normalizedMetric g k).inner x
        (frameMeanProjection g X hframe horth k u x) (frameMeanProjection g X hframe horth k v x)
        ∂riemannianVolumeMeasure I M g := by rw [integral_const, smul_eq_mul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
      normalizedMetric_frameMeanProjection_const g X hframe horth u v x y)

/-- Actual projection has exact pointwise squared norm given by its volume-normalized L2 norm. -/
theorem normalizedMetric_frameMeanProjection_self_eq {k : ℕ} (u : FormL2 g k) (x : M) :
    (normalizedMetric g k).inner x
      (frameMeanProjection g X hframe horth k u x) (frameMeanProjection g X hframe horth k u x) =
    ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
      ‖frameMeanProjectionL2 g X hframe horth k u‖ ^ 2 := by
  let : Nonempty M := ⟨x⟩
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hv : (riemannianVolumeMeasure I M g).real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have h := volume_mul_normalizedMetric_frameMeanProjection g X hframe horth u u x
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
end DifferentialGeometry.Geometry.Hodge.Frame
