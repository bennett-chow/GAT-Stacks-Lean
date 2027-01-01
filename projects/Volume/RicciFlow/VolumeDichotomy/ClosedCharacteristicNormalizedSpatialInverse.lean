/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedProductChart

/-! # The actual spatial inverse differential inside a normalized product chart -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Differentiating the literal, time-independent inverse spatial chart is
exactly the spatial component of the full inverse differential on `(0,w)`. -/
theorem normalizedProductPartialChart_spatial_inverse_differential
    (T : TopologicalSpace.Opens ℝ) (g : SmoothRiemannianMetric I M) (t : T) (p : M)
    (z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hz : z ∈ (normalizedProductPartialChart T g t p).target)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    let Φ := normalizedProductPartialChart T g t p
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
      (fun y => (extChartAt I p).symm ((metricChartEuclideanEquiv g p).symm y)) z.2 w =
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        ((𝓘(ℝ)).prod I) Φ.symm z (0,w)).2 := by
  intro Φ
  let ψ := fun y => (extChartAt I p).symm ((metricChartEuclideanEquiv g p).symm y)
  have equal : ψ = fun y => (Φ.symm (z.1,y)).2 := by
    funext y
    exact (normalizedProductPartialChart_symm_snd T g t p (z.1,y)).symm
  have backward : MDifferentiableAt
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      ((𝓘(ℝ)).prod I) Φ.symm z :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have insert : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun y => (z.1,y)) z.2 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have inserted :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (fun y => (z.1,y)) z.2 w = (0,w) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prod_right]
    rfl
  change mfderiv _ _ ψ z.2 w = _
  rw [equal]
  change mfderiv _ _ ((Prod.snd ∘ Φ.symm) ∘ (fun y => (z.1,y))) z.2 w = _
  rw [mfderiv_comp z.2 (mdifferentiableAt_snd.comp z backward) insert,
    mfderiv_comp z mdifferentiableAt_snd backward, mfderiv_snd]
  change (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    ((𝓘(ℝ)).prod I) Φ.symm z
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (fun y => (z.1,y)) z.2 w) : ℝ × E).2 = _
  rw [inserted]
end RicciFlow.VolumeDichotomy
