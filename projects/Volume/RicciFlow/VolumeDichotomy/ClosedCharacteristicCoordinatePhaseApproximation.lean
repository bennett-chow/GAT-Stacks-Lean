/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicEuclideanJointCutoff
import RicciFlow.VolumeDichotomy.ClosedCharacteristicLocalPhaseCutoff

/-! # Pulling actual coordinate convolutions into the covered spacetime

The hypotheses concern the raw phase and the differential of a genuine
coordinate map. The smooth approximants and their derivative estimates are
constructed, rather than supplied as cutoff hypotheses.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ E] in
/-- Joint Euclidean convolution in one actual coordinate patch gives the
local input for noncompact smoothing, with the coordinate distortion shown
explicitly. The raw radius can be infinite. -/
theorem exists_radius_phase_approximation_in_coordinates
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) (r : ℝ)
    (U : Set M) (openU : IsOpen U) (V : Set A)
    (coordinate : M → A) (smoothCoordinate : ContMDiffOn I 𝓘(ℝ, A) ∞ coordinate U)
    (image : MapsTo coordinate U V) (radius : A → ℝ≥0∞)
    (same : ∀ x ∈ U, radius (coordinate x) = R x)
    (L : ℝ≥0) (K : ℝ)
    (phase : LipschitzOnWith L (fun y => characteristicRadiusPhase r (radius y)) V)
    (distortion : ∀ x ∈ U, ∀ v : TangentSpace I x,
      ‖mfderiv I 𝓘(ℝ, A) coordinate x v‖ ≤ K * Real.sqrt (G.inner x v v))
    {δ : ℝ} (positive : 0 < δ) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
      (∀ x ∈ U, |u x - characteristicRadiusPhase r (R x)| ≤ δ) ∧
      ∀ x ∈ U, ∀ v : TangentSpace I x,
        |mvfderiv I u x v| ≤ ((L : ℝ) * K) * Real.sqrt (G.inner x v v) := by
  obtain ⟨h, smooth, lipschitz, error⟩ :=
    exists_smooth_joint_radius_phase_approximation radius r V L phase positive
  refine ⟨h ∘ coordinate, smooth.contMDiff.comp_contMDiffOn smoothCoordinate, ?_, ?_⟩
  · intro x hx
    simpa only [Function.comp_apply, same x hx] using (error (coordinate x) (image hx)).le
  · intro x hx v
    have differential := (smoothCoordinate x hx).contMDiffAt (openU.mem_nhds hx)
    have chain := mvfderiv_comp_apply (I := 𝓘(ℝ, A)) (I' := I)
      (f := coordinate) (g := h) x
      (smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (differential.mdifferentiableAt (by simp)) v
    rw [chain, mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ h (coordinate x)‖ * ‖mfderiv I 𝓘(ℝ, A) coordinate x v‖ :=
        (fderiv ℝ h (coordinate x)).le_opNorm _
      _ ≤ (L : ℝ) * (K * Real.sqrt (G.inner x v v)) :=
        mul_le_mul (norm_fderiv_le_of_lipschitz ℝ lipschitz) (distortion x hx v)
          (norm_nonneg _) L.coe_nonneg
      _ = _ := by ring

end RicciFlow.VolumeDichotomy
