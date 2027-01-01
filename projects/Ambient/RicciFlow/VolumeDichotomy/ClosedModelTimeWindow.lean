/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import RicciFlow.VolumeDichotomy.ClassicalModel

/-! # Rebase a finite pre-extinction test window into one old open slab -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- One fixed spatial diffeomorphism and one positive homothety send every time
of a prescribed window ending at 1-d into the interior of the same old witness
slab. Its upper endpoint is -1, leaving room before the terminal slice. -/
theorem canonical_test_window_inside_classical_slab (hn : normalizedGradientRicciSoliton g f)
    (L d : ℝ) (hd : 0 < d) :
    ∃ (a : ℝ) (ha : a < 1) (n : ℕ), a + (1-a)*(1-d) = -1 ∧
      ∀ t ∈ Icc L (1-d), a + (1-a)*t ∈ (classicalSlab n).regular ∧
        scalarCanonicalMetric hn (a + (1-a)*t) = scaleMetric (1-a) (sub_pos.mpr ha)
          (Diffeomorph.pullbackMetric (scalarCanonicalMetric hn t)
            (canonicalPoleDiffeomorph hn a)) := by
  let a := 1 - 2/d
  have hpos : 0 < 2/d := by positivity
  have ha : a < 1 := by dsimp [a]; linarith
  have hend : a + (1-a)*(1-d) = -1 := by dsimp [a]; field_simp; ring
  obtain ⟨n,hn'⟩ := exists_nat_gt (-(a+(1-a)*L))
  refine ⟨a,ha,n,hend,?_⟩
  intro t ht
  have hlo := mul_le_mul_of_nonneg_left ht.1 (sub_pos.mpr ha).le
  have hhi := mul_le_mul_of_nonneg_left ht.2 (sub_pos.mpr ha).le
  refine ⟨?_,scalarCanonicalMetric_rebase hn ha (by linarith [ht.2])⟩
  change -((n:ℝ)+1) < a+(1-a)*t ∧ a+(1-a)*t < 0
  constructor <;> linarith

end RicciFlow.VolumeDichotomy
