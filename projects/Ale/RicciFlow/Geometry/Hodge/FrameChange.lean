/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficient

/-! # Actual form coefficients under a constant change of fields -/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι κ : Type*} [Fintype ι]

/-- Multilinearity gives the actual ordered coefficient change formula.
The supplied smooth fields need not be frames, and the coefficient matrix
need not be square or invertible. -/
theorem formCoefficient_change_fields
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : κ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : κ → ι → ℝ) (hY : ∀ i x, Y i x = ∑ j, A i j • X j x)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → κ) :
    formCoefficient Y α v = ∑ w : Fin k → ι,
      (∏ a, A (v a) (w a)) • formCoefficient X α w := by
  classical
  ext x
  change _ = (ContMDiffMap.coeFnAddMonoidHom
    (∑ w : Fin k → ι, (∏ a, A (v a) (w a)) • formCoefficient X α w)) x
  rw [map_sum]
  simp only [Finset.sum_apply, formCoefficient_apply]
  simp_rw [hY]
  change (α x).toContinuousMultilinearMap.toMultilinearMap
      (fun a => ∑ j, A (v a) j • X j x) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (α x).toContinuousMultilinearMap.toMultilinearMap.map_smul_univ
    (fun a => A (v a) (w a)) (fun a => X (w a) x)

end DifferentialGeometry.Geometry.Hodge.Frame
