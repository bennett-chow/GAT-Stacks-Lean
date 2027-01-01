/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Slicing.BadRadius
import RicciFlow.CheegerNaber2015.Slicing.Covering.BadImage
import RicciFlow.CheegerNaber2015.Slicing.Covering.TotalCharge

/-!
# The total image of centers with positive singular scale

The disjoint sixfold cover is applied to the actual singular balls. Every
ball is charged to the same family of signed Laplacians on the reference
ball. This is the covering step from (1.37)–(1.40) in Theorem 1.23.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The bad set in (1.33), the union of the open balls at all positive singular radii. -/
def IsComponentSplittingOnBall.singularBallLocus
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 η) (hg : RiemannianMetricComplete g) : Set M :=
  {y | ∃ (x : M) (hx : x ∈ riemannianBallOf g p 1), 0 < hu.singularScale hg hx ∧
    y ∈ riemannianBallOf g x (hu.singularScale hg hx)}

omit [ConnectedSpace M] in
/-- Every center with positive singular scale belongs to the bad region. -/
theorem IsComponentSplittingOnBall.mem_singularBallLocus
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 η) (hg : RiemannianMetricComplete g)
    (hx : x ∈ riemannianBallOf g p 1) (hs : 0 < hu.singularScale hg hx) :
    x ∈ hu.singularBallLocus hg := by
  refine ⟨x, hx, hs, ?_⟩
  change riemannianEDistOf g x x < ENNReal.ofReal (hu.singularScale hg hx)
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hs

/-- The outer measure of the whole bad-ball image in (1.35)
is bounded by the normalized total variation estimate (1.28). -/
theorem IsComponentSplittingOnBall.measure_image_singularBallLocus_le
    {Y : Type*} [MeasurableSpace Y] {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {η C θ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 η)
    (hg : RiemannianMetricComplete g) (hη : η ≤ 1) (hC : 0 < C) (f : M → Y) (ν : Measure Y)
    (σ : Fin k → SignedMeasure M)
    (hσ : ∀ j, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ)
      (riemannianBallOf g p (3 / 2)) (σ j))
    (hv : ∀ j, (σ j).variation (riemannianBallOf g p (3 / 2)) ≤
      ENNReal.ofReal θ * riemannianVolumeMeasure I M g (riemannianBallOf g p (3 / 2)))
    (hw : ENNReal.ofReal (1 / 2) * riemannianVolumeMeasure I M g (riemannianBallOf g p (3 / 2)) ≤
      differentialWedgeMeasure g u (riemannianBallOf g p (3 / 2)))
    (hsmall : ∀ x (hx : x ∈ riemannianBallOf g p 1), hu.singularScale hg hx ≤ 1 / 32)
    (hd : ∀ x (hx : x ∈ riemannianBallOf g p 1) (r : ℝ), 0 < r → hu.singularScale hg hx ≤ r →
      r ≤ 1 / 4 → slicingMeasure g u p (riemannianBallOf g x (2 * r)) ≤
        ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r))
    (hi : ∀ x (hx : x ∈ riemannianBallOf g p 1) (r : ℝ), 0 < r → hu.singularScale hg hx ≤ r →
      r ≤ 1 / 2 → ENNReal.ofReal (r ^ 2) * ν (f '' riemannianBallOf g x r) ≤
        ENNReal.ofReal C * slicingMeasure g u p (riemannianBallOf g x r)) :
    ν (f '' hu.singularBallLocus hg) ≤
      ENNReal.ofReal (2 * C * C ^ 3 * η⁻¹ * 2 ^ k * (k : ℝ) * θ) := by
  classical
  let U := riemannianBallOf g p (3 / 2)
  let W := differentialWedgeMeasure g u U
  let K := ENNReal.ofReal C * (ENNReal.ofReal C) ^ 3 * W⁻¹ * (ENNReal.ofReal η)⁻¹ *
    (2 : ℝ≥0∞) ^ k
  let V := ∑ j, (σ j).variation
  let S := {x | ∃ hx : x ∈ riemannianBallOf g p 1, 0 < hu.singularScale hg hx}
  let s (x : M) := if hx : x ∈ riemannianBallOf g p 1 then hu.singularScale hg hx else 0
  have hS (x) (hx : x ∈ S) : ∃ h : x ∈ riemannianBallOf g p 1, 0 < s x := by
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, by simpa only [s, dite_eq_left h] using hh⟩
  have hpos (x) (hx : x ∈ S) : 0 < s x := (hS x hx).choose_spec
  have hb (x) (hx : x ∈ S) : s x ≤ 1 / 32 := by
    obtain ⟨h, _⟩ := hS x hx
    simpa only [s, dite_eq_left h] using hsmall x h
  have hsub (x) (hx : x ∈ S) : riemannianBallOf g x (s x) ⊆ U :=
    (riemannianBallOf_mono g x (by linarith [hb x hx] : s x ≤ 1 / 2)).trans
      (riemannianBall_half_subset_three_halves g (hS x hx).choose)
  have hcharge (x) (hx : x ∈ S) : ν (f '' riemannianBallOf g x (6 * s x)) ≤
      K * V (riemannianBallOf g x (s x)) := by
    obtain ⟨h, _⟩ := hS x hx
    have he : s x = hu.singularScale hg h := dite_eq_left h
    apply measure_image_sixfold_le_variation_charge g u p x f ν (hpos x hx) (hb x hx)
      hu.tolerance_pos (ENNReal.ofReal C) (ENNReal.ofReal C) ((2 : ℝ≥0∞) ^ k)
    · rw [he]
      exact hd x h
    · rw [he]
      exact hi x h
    · rw [he]
      simpa only [V, Measure.finsetSum_apply, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using hu.wedge_mass_le_prefix_variations_at_singularScale hg hη h σ hσ
          (he ▸ hpos x hx)
  have hcover : hu.singularBallLocus hg ⊆ ⋃ x ∈ S, riemannianBallOf g x (s x) := by
    rintro y ⟨x, hx, hs, hy⟩
    exact mem_iUnion₂.mpr ⟨x, ⟨hx, hs⟩, by simpa only [s, dite_eq_left hx] using hy⟩
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0 : ℝ) < 3 / 2)
  calc
    ν (f '' hu.singularBallLocus hg) ≤ ν (f '' (⋃ x ∈ S, riemannianBallOf g x (s x))) :=
      measure_mono (image_mono hcover)
    _ ≤ K * V U := measure_image_bad_balls_le_of_sixfold_charge g S s hpos hb f ν U hsub K V hcharge
    _ ≤ _ := normalized_prefix_variation_charge_le k (fun j => (σ j).variation) U _ W hm0 hmfin
      hw hC hu.tolerance_pos hv

end DifferentialGeometry
