/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianTwoSidedLevel

/-! A level projection from actual approximate signed distance coordinates. -/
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

/-- Actual two-sided distance approximations produce a map to the actual zero
level in the triple ball. Its displacement is controlled and it fixes source
points already on that level. No continuity of this choice map is asserted. -/
theorem exists_riemannian_level_projection_of_two_distance_approximations
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o qMinus qPlus : M) {R ν : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hνR : 3 * ν ≤ R)
    (hfarMinus : 3 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 3 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {f : M → ℝ} (hf : ContinuousOn f (riemannianClosedBallOf g o (3 * R)))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |f y - ((riemannianEDistOf g qMinus y).toReal -
        (riemannianEDistOf g qMinus o).toReal)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |-f y - ((riemannianEDistOf g qPlus y).toReal -
        (riemannianEDistOf g qPlus o).toReal)| ≤ ν) :
    ∃ proj : riemannianClosedBallOf g o R →
        {y : M // y ∈ riemannianClosedBallOf g o (3 * R) ∧ f y = 0},
      (∀ x : riemannianClosedBallOf g o R,
        (riemannianEDistOf g (x : M) (proj x : M)).toReal ≤ |f x| + 2 * ν) ∧
      (∀ x : riemannianClosedBallOf g o R, f x = 0 → (proj x : M) = (x : M)) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hdist (a b : M) : (riemannianEDistOf g a b).toReal = dist a b := by
    change (edist a b).toReal = dist a b
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hclosed (a b : M) {s : ℝ} (hs : 0 ≤ s) :
      b ∈ riemannianClosedBallOf g a s ↔ dist a b ≤ s := by
    change edist a b ≤ ENNReal.ofReal s ↔ _
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hs]
  have hsub : riemannianClosedBallOf g o R ⊆ riemannianClosedBallOf g o (3 * R) := by
    intro y hy
    exact (show riemannianEDistOf g o y ≤ ENNReal.ofReal R from hy).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hchoose (x : riemannianClosedBallOf g o R) :
      ∃ y : {y : M // y ∈ riemannianClosedBallOf g o (3 * R) ∧ f y = 0},
        (riemannianEDistOf g (x : M) (y : M)).toReal ≤ |f x| + 2 * ν ∧
          (f x = 0 → (y : M) = (x : M)) := by
    by_cases hxzero : f x = 0
    · refine ⟨⟨x, hsub x.property, hxzero⟩, ?_, fun _ => rfl⟩
      rw [riemannianEDistOf_self, ENNReal.toReal_zero, hxzero, abs_zero, zero_add]
      positivity
    have hx : dist o (x : M) ≤ R := (hclosed o x hR.le).mp x.property
    have hxc := hcloseMinus x (hsub x.property)
    simp only [hdist] at hxc
    have hbx : |dist qMinus (x : M) - dist qMinus o| ≤ dist o (x : M) := by
      simpa only [dist_comm] using abs_dist_sub_le (x : M) o qMinus
    have hfx : |f x| ≤ dist o (x : M) + ν := by
      have hh := abs_add_le (f x - (dist qMinus x - dist qMinus o)) (dist qMinus x - dist qMinus o)
      rw [sub_add_cancel] at hh
      linarith
    let T := |f x| + 2 * ν
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hTR : T ≤ 2 * R := by dsimp only [T]; linarith
    have hbuffer : riemannianClosedBallOf g (x : M) T ⊆
        riemannianClosedBallOf g o (3 * R) := by
      intro y hy
      have hxy := (hclosed (x : M) y hT).mp hy
      apply (hclosed o y (by positivity)).mpr
      have ht := dist_triangle o (x : M) y
      dsimp only [T] at hxy
      linarith
    have hroom (q : M) (hq : 3 * R ≤ (riemannianEDistOf g o q).toReal) :
        T ≤ (riemannianEDistOf g (x : M) q).toReal := by
      rw [hdist] at hq ⊢
      have ht := dist_triangle o (x : M) q
      linarith
    have hf' : ContinuousOn f (riemannianClosedBallOf g (x : M) (|f x - 0| + 2 * ν)) := by
      simpa only [sub_zero] using hf.mono hbuffer
    have hcMinus : ∀ y ∈ riemannianClosedBallOf g (x : M) (|f x - 0| + 2 * ν),
        |f y - ((riemannianEDistOf g qMinus y).toReal -
          (riemannianEDistOf g qMinus o).toReal)| ≤ ν := by
      simpa only [sub_zero] using fun y hy => hcloseMinus y (hbuffer hy)
    have hcPlus : ∀ y ∈ riemannianClosedBallOf g (x : M) (|f x - 0| + 2 * ν),
        |-f y - ((riemannianEDistOf g qPlus y).toReal -
          (riemannianEDistOf g qPlus o).toReal)| ≤ ν := by
      simpa only [sub_zero] using fun y hy => hclosePlus y (hbuffer hy)
    obtain ⟨y, hy, hxy⟩ := exists_riemannian_level_point_of_two_distance_approximations
      g hg (x : M) qMinus qPlus (a := 0) hν
      (by simpa only [sub_zero] using hroom qMinus hfarMinus)
      (by simpa only [sub_zero] using hroom qPlus hfarPlus) hf' hcMinus hcPlus
    have hxy' : (riemannianEDistOf g (x : M) y).toReal ≤ T := by
      simpa only [sub_zero] using hxy
    have hymem : y ∈ riemannianClosedBallOf g o (3 * R) := by
      apply hbuffer
      apply (hclosed (x : M) y hT).mpr
      simpa only [hdist] using hxy'
    exact ⟨⟨y, hymem, hy⟩, hxy', fun h => False.elim (hxzero h)⟩
  choose proj hproj using hchoose
  exact ⟨proj, fun x => (hproj x).1, fun x => (hproj x).2⟩
end DifferentialGeometry
