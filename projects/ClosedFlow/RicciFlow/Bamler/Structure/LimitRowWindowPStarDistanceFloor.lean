/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowPStarDistance
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements

/-! # `P* ⊆ P` on a limit row from the floor `RegularScaleFloor'`

The form of `limitRowWindowPStarDistance` that the base-point child `L1`
(`LimitRowRegularScaleWindowBaseStatement'`) can feed directly: the centre is a row point at the
relative slab time `-s` carrying `LimitRow.RegularScaleFloor' s ρ` (curvature radius `≥ ρ` of
the original flow at `T - s`), and the distance is read at the time of the second point.
Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925.
-/

set_option autoImplicit false
noncomputable section
open Set
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`P* ⊆ P` from the regular-scale floor.** There are dimensional `c, Λ > 0` such that for
every limit row `Z`, slab points `p, q` with `t(p) = -s` and `RegularScaleFloor' s ρ` at `p`,
and `r ≤ c ρ`: if `t(p) - 2r²` is a slab time and `q ∈ P*(p; 2r, -2r², 2r²)`, then
`d_{g(T + t(q))}(q, p) < Λ r`. -/
theorem limitRowWindowPStarDistance_of_regularScaleFloor' [NeZero (Module.finrank ℝ E)] :
    ∃ c Λ : ℝ, 0 < c ∧ 0 < Λ ∧
    ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (s ρ : ℝ) (p q : Z.slabPair.flow.SpaceTime) (r : ℝ≥0),
      0 < ρ → (p.time : ℝ) = -s → Z.RegularScaleFloor' s ρ (show Z.M from p.point.val) →
      (r : ℝ) ≤ c * ρ →
      ∀ hb : (p.time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ Icc Z.shiftStart 0,
        q ∈ Z.slabPair.flow.parabolicNeighborhood p (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb →
        riemannianEDistOf (Z.S.base.metric (Z.T + q.time)) (show Z.M from q.point.val)
          (show Z.M from p.point.val) < ENNReal.ofReal (Λ * r) := by
  obtain ⟨c, Λ, hc, hΛ, h⟩ := limitRowWindowPStarDistance.{u} (E := E)
  refine ⟨c, Λ, hc, hΛ, ?_⟩
  intro Y Z s ρ p q r hρ hps hfloor hrc hb hq
  have hp : ENNReal.ofReal ρ ≤
      curvatureRadius Z.S (show Z.M from p.point.val) (Z.T + p.time) := by
    rw [hps, ← sub_eq_add_neg]
    exact hfloor.1
  exact h Y Z p q ρ r hρ hrc hp hb hq

end RicciFlow.Bamler.Structure
