/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanProjection
/-!
# Coefficient averaging for the actual finite-mode projection

Orthogonality preserves the actual coefficient integrals. The smooth finite
synthesis has globally constant coefficients, so its projected coefficients are
precisely the Riemannian averages. The square-root factorial factors cancel
explicitly. The volume-multiplied identities need no positive-volume hypothesis;
a point in the final averaging identity supplies nonemptiness and positive volume.
No unrestricted coefficient-array surjectivity or connectedness is assumed.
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

/-- The actual orthogonal projection preserves every coefficient integral. -/
theorem coefficientIntegralsL2_frameMeanProjectionL2 {k : ℕ} (u : FormL2 g k) :
    coefficientIntegralsL2 g X hframe horth k (frameMeanProjectionL2 g X hframe horth k u) =
      coefficientIntegralsL2 g X hframe horth k u := by
  have h := (constantFrameFormsL2 g X hframe horth k).sub_starProjection_mem_orthogonal u
  rw [constantFrameFormsL2_orthogonal] at h
  change coefficientIntegralsL2 g X hframe horth k
    (u - frameMeanProjectionL2 g X hframe horth k u) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
include horth in
private theorem meanRepresenter_coefficient_const {k : ℕ}
    (a : PiLp 2 (fun _ : Fin k → ι => ℝ)) (v : Fin k → ι) (x y : M) :
    formCoefficient X (meanRepresenter g X k a) v x =
      formCoefficient X (meanRepresenter g X k a) v y := by
  change (formCoefficientLinear X k v (meanRepresenter g X k a)) x =
    (formCoefficientLinear X k v (meanRepresenter g X k a)) y
  rw [meanRepresenter_apply, map_sum]
  simp only [map_smul]
  simp only [formCoefficientLinear, LinearMap.coe_mk, AddHom.coe_mk,
    formCoefficient_coefficientRepresenter g X horth]
  let ev (z : M) : C^∞⟮I, M; ℝ⟯ →+ ℝ := (ContMDiffMap.evalRingHom z).toAddMonoidHom
  change ev x _ = ev y _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rfl

/-- The smooth representative has point-independent actual frame coefficients. -/
theorem formCoefficient_frameMeanProjection_const {k : ℕ} (u : FormL2 g k)
    (v : Fin k → ι) (x y : M) :
    formCoefficient X (frameMeanProjection g X hframe horth k u) v x =
      formCoefficient X (frameMeanProjection g X hframe horth k u) v y := by
  exact meanRepresenter_coefficient_const g X horth _ v x y

/-- Actual projected coefficients are their volume-normalized integrals, without volume division. -/
theorem volume_mul_formCoefficient_frameMeanProjection {k : ℕ} (u : FormL2 g k)
    (v : Fin k → ι) (x : M) :
    (riemannianVolumeMeasure I M g).real Set.univ *
      formCoefficient X (frameMeanProjection g X hframe horth k u) v x =
      Real.sqrt (k.factorial : ℝ) * coefficientIntegralsL2 g X hframe horth k u v := by
  have h := congrArg (fun a : PiLp 2 (fun _ : Fin k → ι => ℝ) => a v)
    (coefficientIntegralsL2_frameMeanProjectionL2 g X hframe horth u)
  rw [← toFormL2_frameMeanProjection, coefficientIntegralsL2_apply_smooth] at h
  have hi : integralSmooth g (formCoefficient X (frameMeanProjection g X hframe horth k u) v) =
      (riemannianVolumeMeasure I M g).real Set.univ *
        formCoefficient X (frameMeanProjection g X hframe horth k u) v x := by
    rw [integralSmooth_apply]
    calc
      _ = ∫ _ : M, formCoefficient X (frameMeanProjection g X hframe horth k u) v x
          ∂riemannianVolumeMeasure I M g := integral_congr_ae (Filter.Eventually.of_forall
        fun y => formCoefficient_frameMeanProjection_const g X hframe horth u v y x)
      _ = _ := by rw [integral_const, smul_eq_mul]
  rw [hi] at h
  have hs : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- For smooth input, orthogonal projection is exactly raw coefficient averaging. -/
theorem volume_mul_formCoefficient_frameMeanProjection_smooth {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (x : M) :
    (riemannianVolumeMeasure I M g).real Set.univ *
      formCoefficient X (frameMeanProjection g X hframe horth k (toFormL2 g k α)) v x =
      integralSmooth g (formCoefficient X α v) := by
  rw [volume_mul_formCoefficient_frameMeanProjection, coefficientIntegralsL2_apply_smooth,
    ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.factorial_pos k)))), one_mul]

/-- The actual smooth orthogonal projection is coefficientwise Riemannian averaging. -/
theorem formCoefficient_frameMeanProjection_smooth {k : ℕ}
    (α : DifferentialForm I M k) (v : Fin k → ι) (x : M) :
    formCoefficient X (frameMeanProjection g X hframe horth k (toFormL2 g k α)) v x =
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        integralSmooth g (formCoefficient X α v) := by
  let : Nonempty M := ⟨x⟩
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hv : (riemannianVolumeMeasure I M g).real Set.univ ≠ 0 := measureReal_univ_ne_zero
  rw [← volume_mul_formCoefficient_frameMeanProjection_smooth g X hframe horth α v x,
    ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

end DifferentialGeometry.Geometry.Hodge.Frame
