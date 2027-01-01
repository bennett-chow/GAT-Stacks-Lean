/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Scale
import RicciFlow.CheegerNaber2015.FourManifold.Body.Vitali

/-! The original good-scale cover and the harmonic regularity of the intervening body. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Clauses (1) and (2) of Lemma 8.60. The selected quarter-balls are disjoint, their doubled
balls cover the unit observation ball, and the original harmonic radius is uniformly positive
outside the selected balls. Both constants precede the manifold. -/
theorem exists_good_body_cover {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (r₀ : ℝ) (N : ℕ), 0 < r₀ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∃ (S : Finset M) (i : M → ℕ), (S : Set M) ⊆ riemannianBallOf g p 1 ∧ S.card ≤ N ∧
        (∀ x ∈ S, r₀ < dyadicRadius (i x) ∧ annularVolumeDrop g δ x (dyadicRadius (i x)) < δ) ∧
        ((S : Set M).PairwiseDisjoint fun x => riemannianClosedBallOf g x (dyadicRadius (i x)/4)) ∧
        (∀ y ∈ riemannianBallOf g p 1, ∃ x ∈ S, y ∈ riemannianBallOf g x (2*dyadicRadius (i x))) ∧
        ∀ y ∈ riemannianBallOf g p 1, (∀ x ∈ S, y ∉ riemannianBallOf g x (dyadicRadius (i x))) →
          ENNReal.ofReal r₀ < harmonicRadius g y := by
  classical
  obtain ⟨J,c,hc,H⟩ := exists_good_body_scale hv hδ hδ₁
  let a := dyadicRadius J
  have ha : 0 < a := dyadicRadius_pos J
  have ha₁ : a ≤ 1 := dyadicRadius_antitone (Nat.zero_le J)
  let r₀ := min (a/2) (c*a/2)
  refine ⟨r₀, annularNetCount (a/8), lt_min (by positivity) (by positivity), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let A := riemannianBallOf g p 1
  let i (x : M) := if hx : x ∈ A then (H M g hg p hRic hvol x hx).choose else 0
  have hi (x : M) (hx : x ∈ A) := (H M g hg p hRic hvol x hx).choose_spec
  have ih (x : M) (hx : x ∈ A) : i x = (H M g hg p hRic hvol x hx).choose := dite_eq_left hx
  let r (x : M) := dyadicRadius (i x)
  have hr x (hx : x ∈ A) : a ≤ r x ∧ r x ≤ 1 := by
    refine ⟨dyadicRadius_antitone ?_, dyadicRadius_antitone (Nat.zero_le _)⟩
    rw [ih x hx]; exact (hi x hx).1
  have hR := ricciBoundedBelow_of_metricRicci_norm_le g 3 (fun z => (hRic z).trans (by linarith))
  obtain ⟨T,hcard,hmesh⟩ := exists_uniform_four_dimensional_mesh g hg (by simp) hR zero_lt_one
    le_rfl (show 0 < a/8 by positivity) (by linarith) p
  have hT (x : M) (hx : x ∈ A) : ∃ t ∈ T, dist x t ≤ a/8 := by
    have hx' : dist x p < 1 := by
      change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
      rw [riemannianEDistOf_comm] at hx
      exact (ENNReal.toReal_lt_of_lt_ofReal hx)
    obtain ⟨t,ht,hd⟩ := hmesh x (by change dist x p < 2 * 1; linarith)
    exact ⟨t,ht,hd.trans_eq (mul_one _)⟩
  obtain ⟨S,hS,hN,hd,hcov⟩ := exists_finite_body_centers A r T ha hr hT
  have hdiam (x : M) (hx : x ∈ S) : r₀ < r x :=
    ((min_le_left ..).trans_lt (half_lt_self ha)).trans_le (hr x (hS hx)).1
  have hmem (x y : M) {s : ℝ} (hs : 0 < s) : y ∈ riemannianBallOf g x s ↔ dist y x < s := by
    change riemannianEDistOf g x y < ENNReal.ofReal s ↔ _
    rw [riemannianEDistOf_comm, ← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le]
    rfl
  refine ⟨S,i,hS,hN.trans hcard,?_,?_,?_,?_⟩
  · intro x hx
    refine ⟨hdiam x hx, ?_⟩
    rw [ih x (hS hx)]
    exact (hi x (hS hx)).2.1
  · have he (x : M) : riemannianClosedBallOf g x (r x / 4) = closedBall x (r x / 4) := by
      ext y
      change riemannianEDistOf g x y ≤ ENNReal.ofReal _ ↔ dist y x ≤ _
      rw [riemannianEDistOf_comm, ← ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top _ _ _)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
          (div_nonneg (dyadicRadius_pos _).le (by norm_num))]
      rfl
    simpa only [← he] using hd
  · intro y hy
    obtain ⟨x,hx,hyx⟩ := hcov y hy
    exact ⟨x,hx,(hmem x y (mul_pos (by norm_num) (dyadicRadius_pos _))).mpr hyx⟩
  · intro y hy hout
    obtain ⟨x,hx,hyx⟩ := hcov y hy
    have hl : r x ≤ dist y x := le_of_not_gt fun h => hout x hx
      ((hmem x y (dyadicRadius_pos _)).mpr h)
    have hAnn := (hi x (hS hx)).2.2
    rw [← ih x (hS hx)] at hAnn
    have hh := hAnn y (show r x / 2 ≤ dist y x by linarith [dyadicRadius_pos (i x)]) hyx.le
    have hlt : r₀ < c * r x := (min_le_right ..).trans_lt ((half_lt_self
      (mul_pos hc ha)).trans_le (mul_le_mul_of_nonneg_left (hr x (hS hx)).1 hc.le))
    exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (dyadicRadius_pos _))).mpr hlt).trans_le
      (hh.trans (ellipticHarmonicRadius_le g (1/2) 2 y))

end DifferentialGeometry.FourManifold
