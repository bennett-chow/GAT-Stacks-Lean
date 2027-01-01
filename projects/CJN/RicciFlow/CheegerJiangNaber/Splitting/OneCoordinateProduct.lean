/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.OriginalProductGH
import RicciFlow.CheegerJiangNaber.Splitting.ProductParameters

/-!
Uniform small splitting tolerance for the original-centered one-coordinate product model.
-/

noncomputable section

namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
/-- A dimension, rank and curvature-scale tolerance for the actual compact
one-coordinate product model. All geometric error parameters are selected
before the original splitting map or manifold. -/
def oneCoordinateProductTolerance (n k : ℕ) (a θ : ℝ) : ℝ :=
  let s := coordinateProductParameter θ
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (2 / s) ^ n
  coordinateCrossTimeGoodSetTolerance n k a (s ^ 2) (s ^ 2) (1 / (12 * D)) s
theorem oneCoordinateProductTolerance_pos (n k : ℕ) (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    0 < oneCoordinateProductTolerance n k a θ := by
  have hs := (coordinateProductParameter_bounds hθ).1
  unfold oneCoordinateProductTolerance
  apply coordinateCrossTimeGoodSetTolerance_pos n k a <;> positivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smallness of the original harmonic splitting map on B16r constructs
an actual compact one-coordinate product model whose radius-r/4096 ball
is within the requested relative GH error of the original centered ball.
The transverse factor lies in the actual coordinate fiber. This proves
one line factor; it does not assert rank-k product or cone symmetry. -/
theorem IsHarmonicSplittingOnBall.exists_one_coordinate_product_gh
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a θ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a) (hθ : 0 < θ)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < oneCoordinateProductTolerance (Module.finrank ℝ E) k a θ) (j : Fin k) :
    letI : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
    let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
    ∃ hY : IsCompact Y,
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
      ∃ p ∈ riemannianBallOf g o (coordinateProductParameter θ * r),
        ∃ Z : Set Y, ∃ hZ : IsCompact Z,
        letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        ∃ z₀ : Z, Metric.ghDistClosedBalls o (toLp 2 (u j p, z₀))
          ⟨r / 4096, by linarith [h.radius_pos]⟩ ≤ θ * (r / 4096) := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
  let s := coordinateProductParameter θ
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / s) ^ Module.finrank ℝ E
  let β := 1 / (12 * D)
  obtain ⟨hs, hsρ, hsζ, hsη, herror, hbuffer, hout⟩ := coordinateProductParameter_bounds hθ
  have hD : 0 < D := by positivity
  have hβ : 0 < β := by positivity
  have hβsmall : 3 * β < 1 / D := by
    have hD0 := hD.ne'
    dsimp only [β]
    apply (lt_div_iff₀ hD).mpr
    field_simp
    norm_num
  obtain ⟨hY, p, hp, Z, hZ, z₀, hgh⟩ :=
    h.exists_coordinate_product_gh hEnorm hn hq hscale (sq_pos_of_pos hs) hsη
      (sq_pos_of_pos hs) hβ hs hsζ hs hsρ hβsmall herror hbuffer hRic hsmall j
  refine ⟨hY, p, hp, Z, hZ, z₀, ?_⟩
  apply hgh.trans
  exact (mul_le_mul_of_nonneg_right hout hr.le).trans_eq (by ring)
end CheegerJiangNaber
