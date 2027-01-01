/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorProjectionNorm
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction

/-! # Actual constant modes and the complementary tensor estimate

Globally constant frame coefficients are fixed by the genuine scalar mean
projection. Subtracting any such actual tensor before applying the complement
therefore preserves the fluctuation. This does not identify parallel sections
with globally constant modes on a disconnected manifold.
-/

noncomputable section
open Bundle MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Tensor synthesis is linear under subtraction of actual scalar components. -/
theorem frameTensor_sub
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α β : ι → DifferentialForm I M 2) :
    frameTensor X (α - β) = frameTensor X α - frameTensor X β := by
  apply ContMDiffSection.ext
  intro x
  ext v w
  have hs (k : ι) : (α k - β k) x = α k x - β k x := by
    rw [DifferentialForm.sub_apply, neg_one_smul, sub_eq_add_neg]
  simp only [frameTensor_apply, Pi.sub_apply, hs, ContMDiffSection.coe_sub,
    ContinuousAlternatingMap.sub_apply, sub_smul, Finset.sum_sub_distrib, _root_.sub_apply]

variable [CompactSpace M]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- A form with globally constant actual frame coefficients is fixed by
the genuine Hilbert projection. All degrees and empty manifolds are allowed. -/
theorem frameMeanProjection_eq_self_of_coefficients_const {k : ℕ}
    (α : DifferentialForm I M k)
    (hc : ∀ v x y, formCoefficient X α v x = formCoefficient X α v y) :
    frameMeanProjection g X hframe horth k (toFormL2 g k α) = α := by
  have he (v : Fin k → ι) :
      formCoefficient X (frameMeanProjection g X hframe horth k (toFormL2 g k α)) v =
        formCoefficient X α v := by
    ext x
    let μ := riemannianVolumeMeasure I M g
    let : Nonempty M := ⟨x⟩
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    have hv : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
    rw [formCoefficient_frameMeanProjection_smooth, integralSmooth_apply]
    have hi : (∫ y, formCoefficient X α v y ∂μ) = μ.real Set.univ * formCoefficient X α v x := by
      calc
        _ = ∫ _ : M, formCoefficient X α v x ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall (fun y => hc v y x))
        _ = _ := by rw [integral_const, smul_eq_mul]
    change (μ.real Set.univ)⁻¹ * (∫ y, formCoefficient X α v y ∂μ) = _
    rw [hi, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  calc
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        scalarMultiply
          (formCoefficient X (frameMeanProjection g X hframe horth k (toFormL2 g k α)) v)
          (coefficientRepresenter g X k v) :=
      (sum_coefficients_coframe g X hframe horth _).symm
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        scalarMultiply (formCoefficient X α v) (coefficientRepresenter g X k v) := by
      simp only [he]
    _ = α := sum_coefficients_coframe g X hframe horth α

/-- The actual componentwise tensor projection is linear under subtraction. -/
theorem frameTensorMeanProjection_sub (α β : ι → DifferentialForm I M 2) :
    frameTensorMeanProjection g X hframe horth (α - β) =
      frameTensorMeanProjection g X hframe horth α -
        frameTensorMeanProjection g X hframe horth β := by
  unfold frameTensorMeanProjection
  have he : (fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 ((α - β) k))) =
      (fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k))) -
        (fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (β k))) := by
    funext k
    simp only [Pi.sub_apply, map_sub]
  rw [he, frameTensor_sub]

/-- The complement can be estimated after subtracting any actual constant-mode
tensor. The sharp projection bound gives factor two for the residual. -/
theorem orderedBilinearNorm_frameTensorComplement_sub_const_le
    (α β : ι → DifferentialForm I M 2)
    (hβ : ∀ k v x y, formCoefficient X (β k) v x = formCoefficient X (β k) v y)
    {t : ℝ} (ht : ∀ x, orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensor X α x - frameTensor X β x) ≤ t) (x : M) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensor X α x - frameTensorMeanProjection g X hframe horth α x) ≤ 2 * t := by
  have hfix : frameTensorMeanProjection g X hframe horth β = frameTensor X β := by
    unfold frameTensorMeanProjection
    congr 1
    funext k
    exact frameMeanProjection_eq_self_of_coefficients_const g X hframe horth (β k) (hβ k)
  have h := orderedBilinearNorm_frameTensorMeanComplement_le g X hframe horth (α - β)
    (fun y => by simpa only [frameTensor_sub, ContMDiffSection.coe_sub, Pi.sub_apply] using ht y) x
  rw [frameTensor_sub, frameTensorMeanProjection_sub, hfix] at h
  simpa only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_sub_sub_cancel_right] using h

end DifferentialGeometry.Geometry.Hodge.Frame
