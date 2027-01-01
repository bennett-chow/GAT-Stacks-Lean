/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Row
import RicciFlow.Analysis.Heat.Evolving.KernelSquareRootDensity
import RicciFlow.Analysis.Integration.TensorL2Multiplication
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! Normalized L² rows of the actual Hodge heat propagator. Multiplication
by the reciprocal square root of the scalar kernel removes its energy weight.
The construction is in the actual geometric L² space; smoothness of these
rows and the smooth bundle-kernel representation are separate dependencies. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

private def normalizedRow (x : M) (v : TangentSpace I x) : TensorL2 0 1 (g s) :=
  tensorL2ScalarMul (g s) 0 1 (kernelInvSqrtDensity hK le_rfl hst le_rfl x)
    (oneFormHeatL2Row g hst hg hflow x v)

private theorem normalizedRow_pairing (x : M) (v : TangentSpace I x)
    (T : SmoothCcTensor (g s) 0 1) :
    ⟪normalizedRow g hst hg hflow hK x v, SmoothCcTensor.toL2 T⟫_ℝ =
      oneFormHeatMap g hst hg hflow
        (compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
          (kernelInvSqrtDensity hK le_rfl hst le_rfl x) T)) x (fun _ => v) := by
  rw [normalizedRow, tensorL2ScalarMul_inner, tensorL2ScalarMul_toL2,
    oneFormHeatL2Row_pairing]

/-- The normalized L² row depends linearly on the source tangent direction.
It is the raw propagator row multiplied by the actual reciprocal square root
of the scalar kernel, with no chosen frame or supplied bundle kernel. -/
def oneFormHeatNormalizedL2Row (x : M) : TangentSpace I x →ₗ[ℝ] TensorL2 0 1 (g s) where
  toFun := normalizedRow g hst hg hflow hK x
  map_add' v w := by
    apply ext_inner_right ℝ
    intro U
    refine (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1)).induction_on U ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
    · intro T
      rw [inner_add_left, normalizedRow_pairing, normalizedRow_pairing, normalizedRow_pairing]
      exact map_add (cotangentToCLM _) v w
  map_smul' c v := by
    apply ext_inner_right ℝ
    intro U
    refine (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1)).induction_on U ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
    · intro T
      rw [real_inner_smul_left, normalizedRow_pairing, normalizedRow_pairing]
      exact map_smul (cotangentToCLM _) c v

/-- Pairing a normalized row against a smooth datum evaluates the actual
propagator on the datum divided by the square root of the kernel density. -/
theorem oneFormHeatNormalizedL2Row_pairing (x : M) (v : TangentSpace I x)
    (T : SmoothCcTensor (g s) 0 1) :
    ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v, SmoothCcTensor.toL2 T⟫_ℝ =
      oneFormHeatMap g hst hg hflow
        (compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
          (kernelInvSqrtDensity hK le_rfl hst le_rfl x) T)) x (fun _ => v) :=
  normalizedRow_pairing g hst hg hflow hK x v T

/-- Normalizing the initial datum by the square root of the heat density
gives a contraction estimate with the exact, unweighted geometric L² norm. -/
theorem oneFormHeatMap_invSqrt_normSq_le (x : M) (T : SmoothCcTensor (g s) 0 1) :
    normSq0S (g t) x 1 (oneFormHeatMap g hst hg hflow
      (compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
        (kernelInvSqrtDensity hK le_rfl hst le_rfl x) T)) x) ≤ ‖T‖ ^ 2 := by
  let ξ := kernelInvSqrtDensity hK le_rfl hst le_rfl x
  let S := smoothTensorScalarMul (g s) 0 1 ξ T
  have h := oneFormHeatMap_normSq_le_kernelEvolution g hst hg hflow hK
    (compactTensorToCovariant (g s) S) x
  simp only [kernelEvolution, hst.ne', ↓reduceIte] at h
  have he : (∫ y, K x t y s * normSq0S (g s) y 1
      (compactTensorToCovariant (g s) S y) ∂sliceVolume g s) = ‖T‖ ^ 2 := by
    rw [← integral_normSq_compactTensorToCovariant (g s) 1 T]
    apply integral_congr_ae
    filter_upwards [] with y
    have hc : compactTensorToCovariant (g s) S y =
        ξ y • compactTensorToCovariant (g s) T y := rfl
    rw [hc, normSq0S_smul, ← mul_assoc, kernel_mul_invSqrtDensity_sq, one_mul]
  exact he ▸ h

/-- Every normalized L² row is bounded by the actual terminal metric norm
of its source direction. The proof first uses smooth data, then density. -/
theorem oneFormHeatNormalizedL2Row_norm_le (x : M) (v : TangentSpace I x) :
    ‖oneFormHeatNormalizedL2Row g hst hg hflow hK x v‖ ≤
      Real.sqrt ((g t).inner x v v) := by
  let Z := oneFormHeatNormalizedL2Row g hst hg hflow hK x v
  have hb (T : SmoothCcTensor (g s) 0 1) :
      |⟪Z, SmoothCcTensor.toL2 T⟫_ℝ| ≤
        Real.sqrt ((g t).inner x v v) * ‖SmoothCcTensor.toL2 T‖ := by
    rw [SmoothCcTensor.norm_toL2]
    change |⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v, _⟫_ℝ| ≤ _
    rw [oneFormHeatNormalizedL2Row_pairing]
    have hs := Real.sqrt_le_sqrt (oneFormHeatMap_invSqrt_normSq_le g hst hg hflow hK x T)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg T)] at hs
    have ha := abs_apply_le_norm0S (g t) x 1
      (oneFormHeatMap g hst hg hflow
        (compactTensorToCovariant (g s) (smoothTensorScalarMul (g s) 0 1
          (kernelInvSqrtDensity hK le_rfl hst le_rfl x) T)) x) (fun _ => v)
    simp only [Fin.prod_univ_one] at ha
    exact ha.trans ((mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hall (U : TensorL2 0 1 (g s)) :
      |⟪Z, U⟫_ℝ| ≤ Real.sqrt ((g t).inner x v v) * ‖U‖ := by
    refine (SmoothCcTensor.denseRange_toL2 (g := g s) (r := 0) (s := 1)).induction_on U ?_ hb
    exact isClosed_le (continuous_const.inner continuous_id).abs
      (continuous_const.mul continuous_norm)
  have hz := hall Z
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hz
  by_cases hzero : ‖Z‖ = 0
  · change ‖Z‖ ≤ _
    rw [hzero]
    exact Real.sqrt_nonneg _
  · have hp : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    change ‖Z‖ ≤ _
    nlinarith

end RicciFlow.Analysis.Heat.Evolving
