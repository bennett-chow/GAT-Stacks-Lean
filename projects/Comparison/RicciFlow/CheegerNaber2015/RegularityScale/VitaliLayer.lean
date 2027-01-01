/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.CurvatureIntegral
import RicciFlow.CheegerNaber2015.Slicing.Covering.BadImage

/-!
# Local curvature charges on a fixed harmonic-radius scale

The cover is constructed here from the scale layer. The sixfold expansions
cover the layer and the smaller selected balls are disjoint. Their measure
is charged to the full tube in (7.16).
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry.RegularityScale
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A fixed-radius Vitali charge, for arbitrary nonnegative measures. -/
theorem measure_le_of_local_ball_charge (g : SmoothRiemannianMetric I M) (μ ν : Measure M)
    (S U : Set M) {a : ℝ} (ha : 0 < a) (K : ℝ≥0∞)
    (hinner : ∀ x ∈ S, riemannianBallOf g x a ⊆ U)
    (hlocal : ∀ x ∈ S, ν (riemannianBallOf g x (6 * a)) ≤ K * μ (riemannianBallOf g x a)) :
    ν S ≤ K * μ U := by
  have hx (x : M) : x ∈ riemannianBallOf g x a := by
    change riemannianEDistOf g x x < ENNReal.ofReal a
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr ha
  have hS : S ⊆ id '' (⋃ x ∈ S, riemannianBallOf g x a) := by
    intro x hs
    exact ⟨x, mem_iUnion₂.mpr ⟨x, hs, hx x⟩, rfl⟩
  apply (measure_mono hS).trans
  apply measure_image_bad_balls_le_of_sixfold_charge g S (fun _ => a)
    (fun _ _ => ha) (fun _ _ => le_rfl) id ν U hinner K μ
  simpa using hlocal

/-- Local mean density C r⁻²q and a sixfold doubling factor D give a
measure bound on any collection of centers using the enclosing small balls. -/
theorem measure_le_of_radius_local_energy (g : SmoothRiemannianMetric I M) (μ ν : Measure M)
    (U S V : Set M) {ρ : M → ℝ≥0∞} (hSU : S ⊆ U) {R q : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (C D : ℝ≥0∞) (hbig : ∀ x ∈ S, ENNReal.ofReal (R / 2) < ρ x)
    (hinner : ∀ x ∈ S, riemannianBallOf g x (R / 48) ⊆ V)
    (hdbl : ∀ x ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 / 48 →
      μ (riemannianBallOf g x (6 * a)) ≤ D * μ (riemannianBallOf g x a))
    (hlocal : ∀ x ∈ U, ∀ t : ℝ, 0 < t → t ≤ 1 / 8 → ENNReal.ofReal (2 * t) < ρ x →
      ν (riemannianBallOf g x t) ≤ C * ENNReal.ofReal (t ^ (-(2*q))) * μ (riemannianBallOf g x t)) :
    ν S ≤ C * D * ENNReal.ofReal ((R / 8) ^ (-(2*q))) * μ V := by
  have ha : 0 < R / 48 := by positivity
  apply measure_le_of_local_ball_charge g μ ν S V ha _ hinner
  intro x hx
  have hrad : 6 * (R / 48) = R / 8 := by ring
  have hρx : ENNReal.ofReal (2 * (6 * (R / 48))) < ρ x :=
    (ENNReal.ofReal_le_ofReal (by linarith : 2 * (6 * (R / 48)) ≤ R / 2)).trans_lt (hbig x hx)
  have he := hlocal x (hSU hx) (6 * (R / 48)) (by positivity) (by linarith) hρx
  have hd := hdbl x (hSU hx) (R / 48) ha (by linarith)
  calc
    _ ≤ _ := he
    _ ≤ C * ENNReal.ofReal ((6 * (R / 48)) ^ (-(2*q))) * (D * μ (riemannianBallOf g x (R / 48))) :=
      mul_le_mul' le_rfl hd
    _ = _ := by rw [hrad]; ring

end DifferentialGeometry.RegularityScale
