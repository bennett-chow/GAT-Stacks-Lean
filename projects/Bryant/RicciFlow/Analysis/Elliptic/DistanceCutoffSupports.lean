/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.LocalHarmonicCutoff
import RicciFlow.Analysis.Elliptic.CutoffSupportOperators
import RicciFlow.Geometry.Comparison.NormedLocalDistanceSupport

/-! # Smooth lower supports for the actual local distance cutoff -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Actual local distance-cutoff lower supports, including the cut locus.
Only the reference Ricci lower bound on the original twice-radius ball is used. -/
theorem localHarmonicCutoff_lower_support
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r Csq : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hCsq : 0 ≤ Csq) (hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ Csq * value z)
    (o x : M) (hx : x ∈ riemannianBallOf g o (2 * r))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ)) :
    ∃ ζ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ζ x ∧
      ζ x = localHarmonicCutoff g o r x ∧
      (∀ᶠ y in 𝓝 x, ζ y ≤ localHarmonicCutoff g o r y) ∧
      g.inner x (gradientFun g ζ x) (gradientFun g ζ x) ≤ (2 / r) ^ 2 * Csq * ζ x ∧
      -((2 / r) * derivBound *
          (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r +
            ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ) +
        (2 / r) ^ 2 * derivBound) ≤ laplacian (LeviCivita g) g ζ x := by
  let a := 2 / r
  let L := 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r +
    ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC := derivBound_nonneg
  have hopen (R : ℝ) : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const
  by_cases hi : x ∈ riemannianBallOf g o r
  · refine ⟨fun _ => 1, contMDiffAt_const,
      (localHarmonicCutoff_eq_one g o x hr hi.le).symm, ?_, ?_, ?_⟩
    · filter_upwards [(hopen r).mem_nhds hi] with y hy
      rw [localHarmonicCutoff_eq_one g o y hr hy.le]
    · rw [gradientFun_const]
      simp only [map_zero, mul_one]
      positivity
    · rw [laplacian_const]
      change -(a * derivBound * L + a ^ 2 * derivBound) ≤ 0
      exact neg_nonpos.mpr (add_nonneg (mul_nonneg (mul_nonneg ha hC) hL)
        (mul_nonneg (sq_nonneg a) hC))
  have hfin : riemannianEDistOf g o x ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hx le_top)
  have hd : r ≤ (riemannianEDistOf g o x).toReal := by
    have he : ENNReal.ofReal r ≤ riemannianEDistOf g o x := le_of_not_gt hi
    have hh := ENNReal.toReal_mono hfin he
    simpa only [ENNReal.toReal_ofReal hr.le] using hh
  have hox : o ≠ x := by
    intro heq
    apply hi
    change riemannianEDistOf g o x < ENNReal.ofReal r
    rw [← heq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨ρ, hρ, hρx, hupper, hgradρ, hlapρ⟩ :=
    RicciFlow.Geometry.Comparison.reference_local_distance_support_normed g hc hn hκ o x hox hx hRic
  have hlapL : laplacian (LeviCivita g) g ρ x ≤ L := by
    apply hlapρ.trans
    dsimp only [L]
    exact add_le_add_left (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) hr hd) _
  obtain ⟨hζ, hgradζ, hlapζ⟩ := cutoff_support_operator_bounds g hρ hgradρ hL ha (-1) hlapL hsq
  refine ⟨fun y => value (a * ρ y - 1), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using hζ
  · dsimp only
    rw [hρx, localHarmonicCutoff_eq_profile g o x r hx.le]
  · filter_upwards [hupper, (hopen (2 * r)).mem_nhds hx] with y hy hyball
    rw [localHarmonicCutoff_eq_profile g o y r hyball.le]
    apply antitone_value
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hy ha) 1
  · simpa only [sub_eq_add_neg, a] using hgradζ
  · simpa only [sub_eq_add_neg, a, L] using hlapζ

end RicciFlow.Analysis.Elliptic
