/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeNormalizedL2Row
import RicciFlow.LinearAlgebra.PositiveFormDual

/-! The intrinsic energy form of the constructed Hodge heat propagator.
This Gram form is defined through its actual normalized geometric L² rows.
Its smooth bundle-kernel and stochastic representations remain separate. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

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

/-- The actual normalized Hodge evaluation rows define a real bilinear
form on the terminal tangent space. -/
def hodgeHeatEnergyForm (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) where
  toFun v :=
    { toFun w := ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v,
        oneFormHeatNormalizedL2Row g hst hg hflow hK x w⟫_ℝ
      map_add' w z := by rw [map_add, inner_add_right]
      map_smul' c w := by rw [map_smul, real_inner_smul_right]; rfl }
  map_add' v w := by
    ext z
    simp only [map_add, inner_add_left, LinearMap.add_apply]
    rfl
  map_smul' c v := by
    ext w
    simp only [map_smul, real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul]
    rfl

/-- The form is precisely the Gram pairing in the initial geometric L² space. -/
theorem hodgeHeatEnergyForm_apply (x : M) (v w : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v w =
      ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v,
        oneFormHeatNormalizedL2Row g hst hg hflow hK x w⟫_ℝ := rfl

/-- Symmetry and nonnegativity come from the actual L² inner product. -/
theorem hodgeHeatEnergyForm_isPosSemidef (x : M) :
    (hodgeHeatEnergyForm g hst hg hflow hK x).IsPosSemidef where
  isSymm := ⟨fun v w => by
    rw [hodgeHeatEnergyForm_apply, hodgeHeatEnergyForm_apply]
    exact real_inner_comm _ _⟩
  nonneg v := by
    rw [hodgeHeatEnergyForm_apply]
    exact real_inner_self_nonneg

/-- In each source direction the form lies between zero and the squared
norm for the actual terminal metric, with no Ricci sign assumption. -/
theorem hodgeHeatEnergyForm_bounds (x : M) (v : TangentSpace I x) :
    0 ≤ hodgeHeatEnergyForm g hst hg hflow hK x v v ∧
      hodgeHeatEnergyForm g hst hg hflow hK x v v ≤ (g t).inner x v v := by
  refine ⟨(hodgeHeatEnergyForm_isPosSemidef g hst hg hflow hK x).nonneg v, ?_⟩
  rw [hodgeHeatEnergyForm_apply, real_inner_self_eq_norm_sq]
  have h := oneFormHeatNormalizedL2Row_norm_le g hst hg hflow hK x v
  have hv : 0 ≤ (g t).inner x v v := by
    by_cases hz : v = 0
    · simp [hz]
    · exact ((g t).pos x v hz).le
  calc
    _ ≤ (Real.sqrt ((g t).inner x v v)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h
    _ = _ := Real.sq_sqrt hv

/-- The energy form controls all pairings against the normalized L² data. -/
theorem hodgeHeatEnergyForm_pairing_sq_le (x : M) (v : TangentSpace I x)
    (U : TensorL2 0 1 (g s)) :
    ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v, U⟫_ℝ ^ 2 ≤
      hodgeHeatEnergyForm g hst hg hflow hK x v v * ‖U‖ ^ 2 := by
  rw [hodgeHeatEnergyForm_apply, real_inner_self_eq_norm_sq]
  simpa only [real_inner_self_eq_norm_sq, pow_two] using
    real_inner_mul_inner_self_le (oneFormHeatNormalizedL2Row g hst hg hflow hK x v) U

end RicciFlow.HeatTensors
