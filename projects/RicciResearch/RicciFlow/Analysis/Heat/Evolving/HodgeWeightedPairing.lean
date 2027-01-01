/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.HodgeEnergyForm

/-! The normalized L² rows pair with arbitrary actual smooth one-form data.
Their Gram form gives the directional estimate with the exact conjugate
heat measure and earlier covector metric. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev RicciFlow.HeatTensors
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Multiplication by the square root of the actual scalar-kernel density
identifies the weighted covector energy with the ordinary geometric L² norm. -/
theorem kernelSqrtData_norm_sq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (T : SmoothCcTensor (g s) 0 1) :
    ‖SmoothCcTensor.toL2 (smoothTensorScalarMul (g s) 0 1
        (kernelSqrtDensity hK has hst htb x) T)‖ ^ 2 =
      ∫ y, normSq0S (g s) y 1 (compactTensorToCovariant (g s) T y)
        ∂conjugateKernelMeasure g K t x s := by
  rw [SmoothCcTensor.norm_toL2,
    ← integral_normSq_compactTensorToCovariant (g s) 1,
    ← hK.kernelEvolution_eq_integral has hst.le htb]
  simp only [kernelEvolution, hst.ne', ↓reduceIte]
  apply integral_congr_ae
  filter_upwards [] with y
  have hc : compactTensorToCovariant (g s)
      (smoothTensorScalarMul (g s) 0 1 (kernelSqrtDensity hK has hst htb x) T) y =
      kernelSqrtDensity hK has hst htb x y • compactTensorToCovariant (g s) T y := rfl
  rw [hc, normSq0S_smul, kernelSqrtDensity_sq]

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

/-- The actual Hodge propagator is represented on every smooth datum by its
normalized L² row, with the matching square-root-density data identification. -/
theorem oneFormHeatNormalizedL2Row_weighted_pairing (x : M) (v : TangentSpace I x)
    (T : SmoothCcTensor (g s) 0 1) :
    ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v,
      SmoothCcTensor.toL2 (smoothTensorScalarMul (g s) 0 1
        (kernelSqrtDensity hK le_rfl hst le_rfl x) T)⟫_ℝ =
      oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) T) x (fun _ => v) := by
  rw [oneFormHeatNormalizedL2Row_pairing]
  have he : smoothTensorScalarMul (g s) 0 1
      (kernelInvSqrtDensity hK le_rfl hst le_rfl x)
      (smoothTensorScalarMul (g s) 0 1 (kernelSqrtDensity hK le_rfl hst le_rfl x) T) = T := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro y
    rw [smoothTensorScalarMul_apply, smoothTensorScalarMul_apply, smul_smul,
      mul_comm, kernelSqrtDensity_mul_inv, one_smul]
  rw [he]

/-- Directional Cauchy--Schwarz for the actual propagator and arbitrary smooth
one-form data, using exactly the earlier covector metric and heat measure. -/
theorem oneFormHeatMap_directional_sq_le (x : M) (v : TangentSpace I x)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (oneFormHeatMap g hst hg hflow η x (fun _ => v)) ^ 2 ≤
      hodgeHeatEnergyForm g hst hg hflow hK x v v *
        ∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s := by
  have h := hodgeHeatEnergyForm_pairing_sq_le g hst hg hflow hK x v
    (SmoothCcTensor.toL2 (smoothTensorScalarMul (g s) 0 1
      (kernelSqrtDensity hK le_rfl hst le_rfl x) (compactCovariantTensor (g s) η)))
  rw [oneFormHeatNormalizedL2Row_weighted_pairing, kernelSqrtData_norm_sq,
    compactTensorToCovariant_compactCovariantTensor] at h
  exact h

end RicciFlow.Analysis.Heat.Evolving
