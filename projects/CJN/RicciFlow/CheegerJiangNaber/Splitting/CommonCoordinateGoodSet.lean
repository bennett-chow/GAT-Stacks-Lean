/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.UniformCrossTimeGoodSet

/-! One measurable retained set for all actual original-coordinate flows. -/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A tolerance for all coordinate flows with one common good set. -/
def commonCoordinateGoodSetTolerance (n k : ℕ) (a η ε β ζ : ℝ) : ℝ :=
  coordinateCrossTimeGoodSetTolerance n k a η ε (β / ((k : ℝ) + 1)) ζ

theorem commonCoordinateGoodSetTolerance_pos (n k : ℕ) (a : ℝ)
    {η ε β ζ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ) :
    0 < commonCoordinateGoodSetTolerance n k a η ε β ζ := by
  apply coordinateCrossTimeGoodSetTolerance_pos n k a hη hε (by positivity) hζ

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- All actual original-coordinate flows share one measurable good set,
chosen before any coordinate, endpoint or pair of independent times. The
finite intersection costs no more than the prescribed total bad mass. -/
theorem IsHarmonicSplittingOnBall.exists_common_coordinateFlow_good_set
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < commonCoordinateGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ) :
    ∃ X : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hX : ∀ j, HasCompactSupport (X j),
      let hc := fun j => exists_globalIntegralCurve_of_compactSupport
        (fun y => X j y) (X j).contMDiff (hX j)
      let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
      let μ := riemannianVolumeMeasure I M g
      (∀ j, tsupport (fun x => X j x) ⊆ riemannianBallOf g o (16 * r) ∧
        ((fun x => X j x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (12 * r))]
          (fun x => gradFun g (u j) x)) ∧
        (∀ x, Real.sqrt (g.inner x (X j x) (X j x)) ≤ 1 + δ) ∧
        ∀ t, |t| ≤ r / 4 → MapsTo (Φ j t) (riemannianBallOf g o r)
            (riemannianBallOf g o (2 * r)) ∧
          (Measure.map (Φ j t) μ).restrict (riemannianBallOf g o (2 * r)) =
            μ.restrict (riemannianBallOf g o (2 * r))) ∧
      ∃ G ⊆ riemannianBallOf g o (r / 4), MeasurableSet G ∧
        μ (riemannianBallOf g o (r / 4) \ G) ≤
          ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) ∧
        (∀ j, ∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
          ‖coordinateValue u (Φ j t x) - coordinateValue u x -
            t • PiLp.single 2 j 1‖ ≤ ζ * r) ∧
        (∀ j, ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 →
          |dist (Φ j t x) (Φ j t y) - dist x y| ≤ (3 * η + 2 * ε) * r) ∧
        ∀ j, ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
          |dist (Φ j t x) (Φ j s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
            (t - s) * (u j x - u j y) - (t - s) ^ 2 / 2| ≤
              (9 * ε + 19 * η) * r ^ 2 := by
  classical
  let b := β / ((k : ℝ) + 1)
  have hb : 0 < b := by positivity
  have heach (j : Fin k) := h.exists_uniform_cross_time_coordinateFlow_good_set
    hEnorm hn hq hscale hη hηhalf hε hb hζ hRic hsmall j
  choose X hX hrest using heach
  choose G hG hmeas hbad hcoord hmetric hcross using fun j => (hrest j).2.2.2.2
  let A := riemannianBallOf g o (r / 4)
  let μ := riemannianVolumeMeasure I M g
  let K := A ∩ ⋂ j, G j
  have hKA : K ⊆ A := inter_subset_left
  have hKG (j) : K ⊆ G j := fun _ hx => mem_iInter.mp hx.2 j
  have hKmeas : MeasurableSet K :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet.inter
      (MeasurableSet.iInter hmeas)
  have hKb : μ (A \ K) ≤ ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) := by
    have heq : A \ K = ⋃ j, A \ G j := by
      ext x
      simp only [K, Set.mem_sdiff, mem_inter_iff, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨hx, hn⟩
        have hn' : ¬ ∀ j, x ∈ G j := fun hall => hn ⟨hx, hall⟩
        obtain ⟨j, hj⟩ := not_forall.mp hn'
        exact ⟨j, hx, hj⟩
      · rintro ⟨j, hx, hj⟩
        exact ⟨hx, fun hall => hj (hall.2 j)⟩
    rw [heq]
    have hreal : (k : ℝ) * (3 * b) ≤ 3 * β := by
      dsimp only [b]
      rw [show (k : ℝ) * (3 * (β / ((k : ℝ) + 1))) =
        ((k : ℝ) * 3 * β) / ((k : ℝ) + 1) by ring]
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
      nlinarith only [hβ]
    calc
      _ ≤ ∑ j, μ (A \ G j) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal (3 * b) * μ (riemannianBallOf g o r) :=
        Finset.sum_le_sum fun j _ => hbad j
      _ = ENNReal.ofReal ((k : ℝ) * (3 * b)) * μ (riemannianBallOf g o r) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (show 0 ≤ (k : ℝ) by positivity), ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
  refine ⟨X, hX, ?_, K, hKA, hKmeas, hKb, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hrest j).1, (hrest j).2.1, (hrest j).2.2.1, (hrest j).2.2.2.1⟩
  · intro j x hx t ht
    exact hcoord j x (hKG j hx) t ht
  · intro j x hx y hy t ht
    exact hmetric j x (hKG j hx) y (hKG j hy) t ht
  · intro j x hx y hy t ht s hs
    exact hcross j x (hKG j hx) y (hKG j hy) t ht s hs
end CheegerJiangNaber
