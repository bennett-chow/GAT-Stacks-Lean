/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.NormalGraphTangent
import HarmonicMaps.Geometry.NormalGraphMass
import HarmonicMaps.Geometry.JonesBetaCompetitor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Jones beta of a C² normal graph with ambient truncation

This assembles the actual tangent affine plane and actual Hausdorff mass
transport. The unit-ball
Hausdorff mass is retained verbatim, avoiding a change of normalization. It is
finite in the displayed finite-dimensional parameter plane. No volume lower
bound, closest-projection map or comparison with a second surface is claimed.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

private theorem normalGraph_beta_coefficient
    (k : ℕ) (M : ℝ≥0) {s : ℝ} (hs : 0 < s) (C H : ℝ≥0∞) :
    (ENNReal.ofReal s)⁻¹ ^ (k + 2) * ENNReal.ofReal (((M : ℝ) * s ^ 2) ^ 2) *
        (C * (ENNReal.ofReal (s ^ k) * H)) =
      C * H * ENNReal.ofReal ((M : ℝ) ^ 2 * s ^ 2) := by
  let a : ℝ≥0∞ := ENNReal.ofReal s
  have ha0 : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : (a⁻¹) ^ (k + 2) * a ^ (k + 2) = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel ha0 hat, one_pow]
  have hnum : ENNReal.ofReal (((M : ℝ) * s ^ 2) ^ 2) =
      (M : ℝ≥0∞) ^ 2 * a ^ 4 := by
    rw [ENNReal.ofReal_pow (mul_nonneg M.coe_nonneg (sq_nonneg s)),
      ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_pow hs.le]
    simp only [ENNReal.ofReal_coe_nnreal]
    dsimp only [a]
    ring
  have hlast : ENNReal.ofReal ((M : ℝ) ^ 2 * s ^ 2) =
      (M : ℝ≥0∞) ^ 2 * a ^ 2 := by
    rw [ENNReal.ofReal_mul (sq_nonneg (M : ℝ)), ENNReal.ofReal_pow M.coe_nonneg,
      ENNReal.ofReal_pow hs.le, ENNReal.ofReal_coe_nnreal]
  rw [hnum, hlast, ENNReal.ofReal_pow hs.le]
  change (a⁻¹) ^ (k + 2) * ((M : ℝ≥0∞) ^ 2 * a ^ 4) *
    (C * (a ^ k * H)) = C * H * ((M : ℝ≥0∞) ^ 2 * a ^ 2)
  calc
    (a⁻¹) ^ (k + 2) * ((M : ℝ≥0∞) ^ 2 * a ^ 4) * (C * (a ^ k * H)) =
        C * H * ((M : ℝ≥0∞) ^ 2 * a ^ 2) *
          ((a⁻¹) ^ (k + 2) * a ^ (k + 2)) := by
      simp only [pow_add]
      ring
    _ = C * H * ((M : ℝ≥0∞) ^ 2 * a ^ 2) := by rw [hc, mul_one]

namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance normalGraphBetaNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P := P.normedSpace

/-- The subscale beta bound of a C² normal graph, valid after arbitrary ambient
truncation. Only points in the ball need to belong to the graph. Its actual
tangent plane supplies the competitor; its derivative supplies the mass bound.
The coefficient is Mathlib's exact Hausdorff unit-ball mass in the base plane. -/
theorem jonesBetaSq_restrict_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    {v₀ : P} (hv₀ : v₀ ∈ U) {s : ℝ} (hs : 0 < s) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) s ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    Measure.jonesBetaSq
      ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T)
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P) (ball 0 1) *
          ENNReal.ofReal ((M : ℝ) ^ 2 * s ^ 2) := by
  let k := Module.finrank ℝ P
  let x := q + (v₀ : E) + (g v₀ : E)
  let Q := P.normalGraphTangentPlane q g v₀
  let μ : Measure E := Measure.hausdorffMeasure (k : ℝ)
  let ν : Measure P := Measure.hausdorffMeasure (k : ℝ)
  have hQne : (Q : Set E).Nonempty := ⟨x, AffineSubspace.self_mem_mk' _ _⟩
  have hQdim : Module.finrank ℝ Q.direction = k :=
    P.normalGraphTangentPlane_finrank q g v₀
  let : FiniteDimensional ℝ Q.direction := by
    have hdir : Q.direction = LinearMap.range
        (P.subtypeL + Pᗮ.subtypeL.comp (fderiv ℝ g v₀)).toLinearMap :=
      AffineSubspace.direction_mk' _ _
    exact (congrArg (fun W : Submodule ℝ E => FiniteDimensional ℝ W) hdir).mpr
      inferInstance
  have hdiff (v : P) (hv : v ∈ U) : DifferentiableAt ℝ g v :=
    ((hg v hv).contDiffAt (hU.mem_nhds hv)).differentiableAt (by norm_num)
  have hlip : LipschitzOnWith K g U :=
    hUc.lipschitzOnWith_of_nnnorm_fderiv_le hdiff
      (fun v hv => by exact_mod_cast hK v hv)
  have hdist (y : E) (hy : y ∈ T ∩ ball x s) :
      infDist y (Q : Set E) ≤ (M : ℝ) * s ^ 2 := by
    obtain ⟨v, hv, rfl⟩ := hT hy
    exact (P.infDist_normalGraph_tangentPlane_le q hg hU hUc hM hv₀ hv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy.2.le 2) M.coe_nonneg)
  have hmass : μ (T ∩ ball x s) ≤ ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k * ν (ball v₀ s) :=
    P.hausdorffMeasure_inter_ball_normalGraph_le q hlip k v₀ s hT
  have hscale : ν (ball v₀ s) = ENNReal.ofReal (s ^ k) * ν (ball 0 1) :=
    ν.addHaar_ball_of_pos v₀ hs
  calc
    (μ.restrict T).jonesBetaSq k x s ≤
        (ENNReal.ofReal s)⁻¹ ^ (k + 2) * ENNReal.ofReal (((M : ℝ) * s ^ 2) ^ 2) *
          μ (T ∩ ball x s) :=
      μ.jonesBetaSq_restrict_le_of_infDist_le k x s Q hQne hQdim hdist
    _ ≤ (ENNReal.ofReal s)⁻¹ ^ (k + 2) * ENNReal.ofReal (((M : ℝ) * s ^ 2) ^ 2) *
        (((1 + K : ℝ≥0) : ℝ≥0∞) ^ k * ν (ball v₀ s)) :=
      mul_le_mul_right hmass _
    _ = ((1 + K : ℝ≥0) : ℝ≥0∞) ^ k * ν (ball 0 1) *
        ENNReal.ofReal ((M : ℝ) ^ 2 * s ^ 2) := by
      rw [hscale]
      exact normalGraph_beta_coefficient k M hs _ _

end Submodule
