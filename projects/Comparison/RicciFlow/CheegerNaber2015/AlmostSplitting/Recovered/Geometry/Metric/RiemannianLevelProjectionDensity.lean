/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianTwoSidedLevel
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! Actual nearby preimages for a scalar-coordinate and zero-level map. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private theorem transverse_distance_of_product_error
    {a t d δ ε : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hshort : d ≤ |a| + δ) (herror : |d - Real.sqrt (a ^ 2 + t ^ 2)| ≤ ε) :
    t ≤ Real.sqrt ((δ + ε) * (2 * |a| + δ + ε)) := by
  have hroot : Real.sqrt (a ^ 2 + t ^ 2) ≤ |a| + δ + ε := by
    have hh := (abs_le.mp herror).1
    linarith
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hroot
  rw [Real.sq_sqrt (by positivity)] at hsq
  have htsq : t ^ 2 ≤ (δ + ε) * (2 * |a| + δ + ε) := by
    nlinarith [sq_abs a]
  simpa only [Real.sqrt_sq ht] using Real.sqrt_le_sqrt htsq

/-- An actual approximate signed-distance coordinate and a zero-level map with
product-distance error have preimages near each target with enough radius
remaining. The scalar coordinate is attained exactly. The map's distance
error controls the remaining transverse error. -/
theorem exists_riemannian_level_preimage_of_product_distance_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o qMinus qPlus p : M) {R ν a cMinus cPlus ε : ℝ} (hν : 0 ≤ ν)
    (hfarMinus : R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : R ≤ (riemannianEDistOf g o qPlus).toReal)
    {f : M → ℝ} (hp : f p = 0)
    (hbudget : (riemannianEDistOf g o p).toReal + |a| + 2 * ν ≤ R)
    (hf : ContinuousOn f (riemannianClosedBallOf g o R))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g o R,
      |f y - ((riemannianEDistOf g qMinus y).toReal - cMinus)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g o R,
      |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν)
    (proj : riemannianClosedBallOf g o R → {y : M // f y = 0})
    (hfix : ∀ x : riemannianClosedBallOf g o R, f x = 0 → (proj x : M) = (x : M))
    (herror : ∀ x y : riemannianClosedBallOf g o R,
      |(riemannianEDistOf g (x : M) (y : M)).toReal -
        Real.sqrt ((f x - f y) ^ 2 +
          (riemannianEDistOf g (proj x : M) (proj y : M)).toReal ^ 2)| ≤ ε) :
    ∃ y : riemannianClosedBallOf g o R, f y = a ∧
      (riemannianEDistOf g p (y : M)).toReal ≤ |a| + 2 * ν ∧
      (riemannianEDistOf g (proj y : M) p).toReal ≤
        Real.sqrt ((2 * ν + ε) * (2 * |a| + 2 * ν + ε)) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := by
    change (edist x y).toReal = dist x y
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hclosed (x y : M) {s : ℝ} (hs : 0 ≤ s) :
      y ∈ riemannianClosedBallOf g x s ↔ dist x y ≤ s := by
    change edist x y ≤ ENNReal.ofReal s ↔ _
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hs]
  rw [hd] at hbudget
  have hR : 0 ≤ R := by linarith [dist_nonneg (x := o) (y := p), abs_nonneg a]
  have hpR : p ∈ riemannianClosedBallOf g o R :=
    (hclosed o p hR).mpr (by linarith [abs_nonneg a])
  let p₀ : riemannianClosedBallOf g o R := ⟨p, hpR⟩
  have hproj : (proj p₀ : M) = p := hfix p₀ hp
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herror p₀ p₀)
  let T := |a| + 2 * ν
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hbuffer : riemannianClosedBallOf g p T ⊆ riemannianClosedBallOf g o R := by
    intro y hy
    apply (hclosed o y hR).mpr
    have hpy := (hclosed p y hT).mp hy
    have ht := dist_triangle o p y
    dsimp only [T] at hpy
    linarith
  have hroom (q : M) (hq : R ≤ (riemannianEDistOf g o q).toReal) :
      |f p - a| + 2 * ν ≤ (riemannianEDistOf g p q).toReal := by
    rw [hp, zero_sub, abs_neg, hd]
    rw [hd] at hq
    have ht := dist_triangle o p q
    linarith
  have hT' : |f p - a| + 2 * ν = T := by rw [hp, zero_sub, abs_neg]
  obtain ⟨y, hy, hpy⟩ := exists_riemannian_level_point_of_two_distance_approximations
    g hg p qMinus qPlus hν (hroom qMinus hfarMinus) (hroom qPlus hfarPlus)
    (by simpa only [hT'] using hf.mono hbuffer)
    (by simpa only [hT'] using fun y hy => hcloseMinus y (hbuffer hy))
    (by simpa only [hT'] using fun y hy => hclosePlus y (hbuffer hy))
  have hpy' : dist p y ≤ T := by simpa only [hd, hT'] using hpy
  have hyR : y ∈ riemannianClosedBallOf g o R :=
    hbuffer ((hclosed p y hT).mpr hpy')
  let y₀ : riemannianClosedBallOf g o R := ⟨y, hyR⟩
  have herr := herror y₀ p₀
  simp only [hproj, hd] at herr
  change |dist y p - Real.sqrt ((f y - f p) ^ 2 + dist (proj y₀ : M) p ^ 2)| ≤ ε at herr
  rw [hy, hp, sub_zero] at herr
  have ht := transverse_distance_of_product_error
    (a := a) (t := dist (proj y₀ : M) p) dist_nonneg (by positivity : 0 ≤ 2 * ν) hε
    (by simpa only [dist_comm] using hpy') herr
  refine ⟨y₀, hy, ?_, ?_⟩
  · simpa only [hd] using hpy'
  · simpa only [hd] using ht
end DifferentialGeometry
