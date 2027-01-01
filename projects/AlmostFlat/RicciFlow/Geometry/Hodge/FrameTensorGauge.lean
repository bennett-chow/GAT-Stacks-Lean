/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FiberwisePullback
import RicciFlow.Geometry.Hodge.FrameTensorProjectionAlgebra
import RicciFlow.Geometry.Connection.GaugeBilinear

/-! # Actual constant modes in the transported frame

Fiberwise pullback acts on the scalar input slots, while the inverse frame
transports the output. Together these reconstruct the full type (1,2) gauge
action. The transported old mean has globally constant new coefficients and
is fixed by the actual new Hilbert projection. The new fluctuation is therefore
bounded by twice the actual residual against the transported old mean.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι]
variable (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
  (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
  (hY : ∀ i x, Y i x = (φ x).symm (X i x))

omit [FiniteDimensional ℝ E] [T2Space M] [Fintype ι] in
include hY in
/-- Actual pulled-back scalar forms have unchanged coefficients in the
inverse frame, in every degree. -/
theorem formCoefficient_fiberwisePullback_inverseFrame {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) :
    formCoefficient Y (fiberwisePullback α ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩) v =
      formCoefficient X α v := by
  ext x
  simp only [formCoefficient_apply, fiberwisePullback_apply]
  congr 1
  funext i
  change φ x (Y (v i) x) = X (v i) x
  rw [hY, ContinuousLinearEquiv.apply_symm_apply]

include hY in
/-- Scalar input pullback and inverse output frame together give the actual
full gauge transport of the synthesized tensor. -/
theorem frameTensor_fiberwisePullback_inverseFrame
    (α : ι → DifferentialForm I M 2) :
    frameTensor Y (fun k => fiberwisePullback (α k)
      ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩) =
      (frameTensor X α).gaugeBilinear φ hφ := by
  apply ContMDiffSection.ext
  intro x
  ext v w
  rw [frameTensor_apply, ContMDiffSection.gaugeBilinear_apply, frameTensor_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, hY, fiberwisePullback_apply]
  congr 1
  congr 1
  ext i
  fin_cases i <;> rfl

variable [CompactSpace M] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, (g.gaugeMetric φ hφ).inner x (Y i x) (Y j x) =
    if i = j then 1 else 0)

include hY in
/-- The actual transported old mean is fixed by the genuine new projection.
No connectedness, smallness, or identification of all parallel tensors is used. -/
theorem frameTensorMeanProjection_gauge_mean
    (α : ι → DifferentialForm I M 2) :
    frameTensorMeanProjection (g.gaugeMetric φ hφ) Y hYframe hYorth
      (fun k => fiberwisePullback
        (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k)))
        ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩) =
      (frameTensorMeanProjection g X hframe horth α).gaugeBilinear φ hφ := by
  let β := fun k => fiberwisePullback
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k)))
    ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩
  have hfix (k : ι) : frameMeanProjection (g.gaugeMetric φ hφ) Y hYframe hYorth 2
      (toFormL2 (g.gaugeMetric φ hφ) 2 (β k)) = β k := by
    apply frameMeanProjection_eq_self_of_coefficients_const
    intro v x y
    change formCoefficient Y (fiberwisePullback _ _) v x =
      formCoefficient Y (fiberwisePullback _ _) v y
    rw [formCoefficient_fiberwisePullback_inverseFrame X Y φ hφ hY]
    exact formCoefficient_frameMeanProjection_const g X hframe horth _ v x y
  change frameTensor Y (fun k => frameMeanProjection (g.gaugeMetric φ hφ) Y hYframe hYorth 2
    (toFormL2 (g.gaugeMetric φ hφ) 2 (β k))) = _
  simp only [hfix]
  exact frameTensor_fiberwisePullback_inverseFrame X Y φ hφ hY _

include hY in
/-- The actual new fluctuation is controlled by the residual against the
full transported old mean, with factor two in the actual new metric/frame. -/
theorem orderedBilinearNorm_newComplement_le_gauge_residual
    (α α' : ι → DifferentialForm I M 2) {t : ℝ}
    (ht : ∀ x, orderedBilinearNorm ((g.gaugeMetric φ hφ).inner x) (fun i => Y i x)
      (frameTensor Y α' x -
        (frameTensorMeanProjection g X hframe horth α).gaugeBilinear φ hφ x) ≤ t)
    (x : M) :
    orderedBilinearNorm ((g.gaugeMetric φ hφ).inner x) (fun i => Y i x)
      (frameTensor Y α' x -
        frameTensorMeanProjection (g.gaugeMetric φ hφ) Y hYframe hYorth α' x) ≤ 2 * t := by
  let β := fun k => fiberwisePullback
    (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k)))
    ⟨fun x => (φ x).toContinuousLinearMap, hφ⟩
  apply orderedBilinearNorm_frameTensorComplement_sub_const_le
    (g.gaugeMetric φ hφ) Y hYframe hYorth α' β
  · intro k v y z
    change formCoefficient Y (fiberwisePullback _ _) v y =
      formCoefficient Y (fiberwisePullback _ _) v z
    rw [formCoefficient_fiberwisePullback_inverseFrame X Y φ hφ hY]
    exact formCoefficient_frameMeanProjection_const g X hframe horth _ v y z
  · intro y
    change orderedBilinearNorm _ _ (frameTensor Y α' y -
      frameTensor Y (fun k => fiberwisePullback _ _) y) ≤ t
    rw [frameTensor_fiberwisePullback_inverseFrame X Y φ hφ hY]
    exact ht y

end DifferentialGeometry.Geometry.Hodge.Frame
