/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernelDomination
import RicciFlow.Analysis.Heat.Evolving.HodgeTargetForm

/-! Normalizing the actual covector kernel by the scalar heat density.
Its adjoint for the geometric endpoint metrics recovers the constructed
smooth target form exactly. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Dividing the actual Hodge kernel by the scalar heat density gives
the normalized map from the earlier to the terminal cotangent fiber. -/
def oneFormHeatNormalizedKernel (K : KernelFunction M) (x y : M) :
    Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  (K x t y s)⁻¹ • oneFormHeatKernel g hst hg hflow x y

variable {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

private def targetAt (x y : M) : TangentSpace I x →ₗ[ℝ] Tensor0SSpace 1 I y where
  toFun v := oneFormHeatTargetForm g hst hg hflow hK x v y
  map_add' v w := congrArg (fun A : Tensor0SField (I := I) (M := M) ∞ 1 => A y)
    ((oneFormHeatTargetForm g hst hg hflow hK x).map_add v w)
  map_smul' c v := congrArg (fun A : Tensor0SField (I := I) (M := M) ∞ 1 => A y)
    ((oneFormHeatTargetForm g hst hg hflow hK x).map_smul c v)

/-- The normalized geometric adjoint is constructed from the smooth
target forms and the terminal metric sharp map. -/
def oneFormHeatNormalizedKernelAdjoint (x y : M) :
    Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I y :=
  LinearMap.toContinuousLinearMap
    ((targetAt g hst hg hflow hK x y).comp (cotangentSharpLinear (g t) x))

/-- Normalization identifies the actual pointwise kernel pairing with
the smooth target form, at every target point. -/
theorem oneFormHeatNormalizedKernel_apply (x y : M) (a : Tensor0SSpace 1 I y)
    (v : TangentSpace I x) :
    oneFormHeatNormalizedKernel g hst hg hflow K x y a (fun _ => v) =
      inner0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y) a := by
  change (K x t y s)⁻¹ * oneFormHeatKernel g hst hg hflow x y a (fun _ => v) = _
  rw [oneFormHeatKernel_apply, ← kernel_smul_oneFormHeatTargetForm g hst hg hflow hK x v y,
    inner0S_smul_left, ← mul_assoc, inv_mul_cancel₀
      (hK.positive s t le_rfl hst le_rfl x y).ne', one_mul]

/-- This is the adjoint for the actual endpoint cotangent metrics, not
for a norm chosen on the manifold's model space. -/
theorem oneFormHeatNormalizedKernel_adjoint_pairing (x y : M)
    (a : Tensor0SSpace 1 I y) (b : Tensor0SSpace 1 I x) :
    inner0S (g t) x 1 (oneFormHeatNormalizedKernel g hst hg hflow K x y a) b =
      inner0S (g s) y 1 a (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y b) := by
  rw [inner0S_one_eq_eval_sharp_right, cotangentToDual_apply,
    oneFormHeatNormalizedKernel_apply g hst hg hflow hK]
  exact inner0S_symm (g s) y _ _

/-- The geometric adjoint applied to the terminal metric dual of a source
vector is exactly the smooth target covector previously constructed. -/
theorem oneFormHeatNormalizedKernelAdjoint_flat (x y : M) (v : TangentSpace I x) :
    oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y
      (dualToCotangent (tangentFlatLinear (g t) x v)) =
        oneFormHeatTargetForm g hst hg hflow hK x v y := by
  change oneFormHeatTargetForm g hst hg hflow hK x
    (cotangentSharp (g t) x (dualToCotangent (tangentFlatLinear (g t) x v))) y = _
  rw [cotangentSharp_dualToCotangent_tangentFlat]

include hK in
/-- The normalized kernel representation uses precisely the conjugate
heat probability measure. -/
theorem oneFormHeatNormalizedKernel_representation (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (v : TangentSpace I x) :
    (∫ y, oneFormHeatNormalizedKernel g hst hg hflow K x y (η y) (fun _ => v)
      ∂conjugateKernelMeasure g K t x s) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
  simp only [oneFormHeatNormalizedKernel_apply g hst hg hflow hK]
  exact oneFormHeatTargetForm_pairing g hst hg hflow hK x v η

include hK in
/-- The normalized actual kernel is a contraction for the original
initial and terminal covector metrics at every endpoint. -/
theorem oneFormHeatNormalizedKernel_norm_le (x y : M) (a : Tensor0SSpace 1 I y) :
    Real.sqrt (normSq0S (g t) x 1 (oneFormHeatNormalizedKernel g hst hg hflow K x y a)) ≤
      Real.sqrt (normSq0S (g s) y 1 a) := by
  have hp := hK.positive s t le_rfl hst le_rfl x y
  change Real.sqrt (normSq0S (g t) x 1
    ((K x t y s)⁻¹ • oneFormHeatKernel g hst hg hflow x y a)) ≤ _
  rw [normSq0S_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left (oneFormHeatKernel_norm_le g hst hg hflow hK x y a)
    (inv_nonneg.mpr hp.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul])

/-- The actual target form is pointwise bounded by its source direction,
not just after integrating its energy. -/
theorem oneFormHeatTargetForm_norm_le (x y : M) (v : TangentSpace I x) :
    Real.sqrt (normSq0S (g s) y 1 (oneFormHeatTargetForm g hst hg hflow hK x v y)) ≤
      Real.sqrt ((g t).inner x v v) := by
  have hp := hK.positive s t le_rfl hst le_rfl x y
  have hb := oneFormHeatSmoothRow_norm_le_kernel g hst hg hflow hK x v y
  rw [← kernel_smul_oneFormHeatTargetForm g hst hg hflow hK x v y,
    normSq0S_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hp.le] at hb
  exact (mul_le_mul_iff_right₀ hp).mp hb

/-- The actual geometric adjoint is also a contraction between the two
endpoint cotangent metrics. -/
theorem oneFormHeatNormalizedKernelAdjoint_norm_le (x y : M) (a : Tensor0SSpace 1 I x) :
    Real.sqrt (normSq0S (g s) y 1
      (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y a)) ≤
        Real.sqrt (normSq0S (g t) x 1 a) := by
  have h := oneFormHeatTargetForm_norm_le g hst hg hflow hK x y (cotangentSharp (g t) x a)
  rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, cotangentInner_eq_sharp]
  exact h

end RicciFlow.Analysis.Heat.Evolving
