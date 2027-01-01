/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Geodesic.FiniteDistance

/-!
# Continuous radial paths realizing finite intrinsic distance
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
/-- Finite intrinsic distance admits a continuous radial path with linearly
controlled distance from its initial point. -/
theorem exists_radial_path_of_finite_edist (g : SmoothRiemannianMetric I M)
    (p q : M) (hfinite : riemannianEDistOf g p q ≠ ⊤) :
    ∃ γ : ℝ → M, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ η ∈ Icc (0:ℝ) 1, riemannianEDistOf g p (γ η) ≤
        ENNReal.ofReal (η * (riemannianEDistOf g p q).toReal) := by
  by_cases he : p = q
  · subst q
    refine ⟨fun _ => p,continuous_const,rfl,rfl,?_⟩
    intro η hη
    simp only [riemannianEDistOf_self,ENNReal.toReal_zero,mul_zero,ENNReal.ofReal_zero,le_refl]
  obtain ⟨γ,hγ,_,hzero,hend,_,hd⟩ := exists_unit_geodesic_of_finite_edist g p q he hfinite
  refine ⟨fun η => γ (η*(riemannianEDistOf g p q).toReal),
    hγ.continuous.comp (continuous_id.mul continuous_const),?_,?_,?_⟩
  · simpa only [zero_mul] using hzero
  · simpa only [one_mul] using hend
  · intro η hη
    simpa only [abs_of_nonneg (mul_nonneg hη.1 ENNReal.toReal_nonneg)] using
      hd (η*(riemannianEDistOf g p q).toReal)
end DifferentialGeometry
