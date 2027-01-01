/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.FullCoordinateProductGH

/-!
Uniform full positive-rank product approximation from the original harmonic splitting map.
-/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
/-- A positive dimension, rank, curvature-scale and accuracy threshold
chosen before the manifold and original harmonic splitting map. -/
def fullCoordinateProductTolerance (n k : ℕ) (a θ : ℝ) : ℝ :=
  let s := fullCoordinateParameter k θ
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (2 / s ^ 2) ^ n
  commonCoordinateGoodSetTolerance n k a (s ^ 2) (s ^ 2) (1 / (12 * D)) (s ^ 2)
theorem fullCoordinateProductTolerance_pos (n k : ℕ) (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    0 < fullCoordinateProductTolerance n k a θ := by
  have hs := (fullCoordinateParameter_bounds k hθ).2.1
  unfold fullCoordinateProductTolerance
  apply commonCoordinateGoodSetTolerance_pos n k a <;> positivity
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
/-- Original harmonic splitting smallness gives a full positive-rank
compact product model at the original center, with any requested relative
GH error. Its tolerance precedes all geometry. The radius is the explicit
rank-dependent fraction `r / (262144 * (k+1)^2)`. The compact transverse
factor is constructed from the actual coordinate corrections; cone
structure and the source neck good set are not asserted. -/
theorem IsHarmonicSplittingOnBall.exists_full_rank_product_gh
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a θ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a) (hθ : 0 < θ)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} [NeZero k] {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < fullCoordinateProductTolerance (Module.finrank ℝ E) k a θ) :
    letI : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
    let Y := riemannianClosedBallOf g o (r / 4)
    ∃ hY : IsCompact Y,
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
      ∃ p ∈ riemannianBallOf g o ((fullCoordinateParameter k θ) ^ 2 * r),
        ∃ Z : Set Y, ∃ hZ : IsCompact Z,
        letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        ∃ z₀ : Z, Metric.ghDistClosedBalls o (toLp 2 (coordinateValue u p, z₀))
          ⟨fullCoordinateModelWidth k * r / 64, by
            have hw := (fullCoordinateParameter_bounds k hθ).1
            have hr : 0 < r := by linarith [h.radius_pos]
            positivity⟩ ≤ θ * (fullCoordinateModelWidth k * r / 64) := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
  let s := fullCoordinateParameter k θ
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / s ^ 2) ^ Module.finrank ℝ E
  let β := 1 / (12 * D)
  obtain ⟨hw, hs, hη, hρ, herror, hbuffer, hout⟩ := fullCoordinateParameter_bounds k hθ
  have hD : 0 < D := by positivity
  have hβ : 0 < β := by positivity
  have hβsmall : 3 * β < 1 / D := by
    dsimp only [β]
    rw [show 3 * (1 / (12 * D)) = 3 / (12 * D) by ring]
    apply (div_lt_div_iff₀ (by positivity : 0 < 12 * D) hD).mpr
    nlinarith only [hD]
  obtain ⟨hY, p, hp, Z, hZ, z₀, hgh⟩ :=
    h.exists_full_coordinate_product_gh hEnorm hn hq hscale (sq_pos_of_pos hs) hη
      (sq_pos_of_pos hs) hβ (sq_pos_of_pos hs) (sq_pos_of_pos hs) hw le_rfl hρ
      hβsmall herror hbuffer hRic hsmall
  refine ⟨hY, p, hp, Z, hZ, z₀, ?_⟩
  apply hgh.trans
  exact (mul_le_mul_of_nonneg_right hout hr.le).trans_eq (by ring)
end CheegerJiangNaber
