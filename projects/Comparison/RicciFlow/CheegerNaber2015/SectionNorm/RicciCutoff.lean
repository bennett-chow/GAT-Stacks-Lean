/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.SectionNorm.Cover
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciCutoffGap

/-! Smooth annular cutoffs for an arbitrary global lower Ricci bound. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Analysis

/-- A dimension, curvature and radius dependent upper bound for the absolute
Laplacian of a smooth cutoff between concentric balls. Here `q² = κ`. -/
def sectionNormCutoffBound (n : ℕ) (q a b : ℝ) : ℝ :=
  let r := (b - a) / (12 * (1 + q))
  let N := (hyperbolicRadialVolume q (n - 1) (3 * r) /
    hyperbolicRadialVolume q (n - 1) (r / 3)) ^ 2
  let T := ricciCutoffBound n / r ^ 2
  1 + CutoffProfile.derivBound * (N * T) + CutoffProfile.derivBound * (N ^ 2 * T)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- Lower Ricci curvature supplies a genuine smooth cutoff between any two
concentric radii `0 ≤ a < b ≤ 2`. Its bound applies at arbitrary curvature scale. -/
theorem exists_section_norm_ricci_cutoff
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b q : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let D := sectionNormCutoffBound (Module.finrank ℝ E) q a b
    0 < D ∧ ∃ η : C^∞⟮I, M; ℝ⟯, HasCompactSupport (η : M → ℝ) ∧
      tsupport (η : M → ℝ) ⊆ riemannianBallOf g o b ∧
      (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ EqOn (η : M → ℝ) (fun _ => 1) (riemannianBallOf g o a) ∧
      ∀ x, |ΔG g η x| ≤ D := by
  classical
  intro D
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let r := (b - a) / (12 * (1 + q))
  let N := (hyperbolicRadialVolume q (n - 1) (3 * r) /
    hyperbolicRadialVolume q (n - 1) (r / 3)) ^ 2
  let T := ricciCutoffBound n / r ^ 2
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
  have hT : 0 ≤ T := div_nonneg (ricci_cutoff_bound_pos (NeZero.pos n)).le (sq_nonneg r)
  have hN : 0 ≤ N := sq_nonneg _
  have hD : 0 < D := by
    change 0 < 1 + CutoffProfile.derivBound * (N * T) + CutoffProfile.derivBound * (N ^ 2 * T)
    have h := CutoffProfile.derivBound_nonneg
    positivity
  have hrepr : r * (12 * (1 + q)) = b - a := by
    dsimp only [r]
    exact div_mul_cancel₀ _ (by positivity)
  have hqr : q * r ≤ 1 := by nlinarith only [hrepr, hb, ha, hr.le]
  have hqr2 : q ^ 2 * r ^ 2 ≤ 1 := by
    simpa only [mul_pow, one_pow] using pow_le_pow_left₀ (mul_nonneg hq hr.le) hqr 2
  obtain ⟨s, hsK, hscover, hsoverlap⟩ := exists_global_ricci_cover_with_overlap g hg ha hr hq o hRic
  have hcut (z : M) (_ : z ∈ s) := exists_smooth_ricci_cutoff_at_radius g hg hn z hr (by
    intro y _ v
    have hd : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoef : -((n - 1 : ℕ) : ℝ) / r ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * (-(q ^ 2)) := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hqr2 hd]
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g y v)).trans (hRic y v))
  choose! f hf hfc hfs hfr hfi hfg hfl using hcut
  have hoverlap (x : M) : ((s.filter (fun z => x ∈ tsupport (f z))).card : ℝ) ≤ N := by
    have hcard : (s.filter (fun z => x ∈ tsupport (f z))).card ≤
        (s.filter (fun z => riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * r))).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr ⟨hzs, ?_⟩
      rw [riemannianEDistOf_comm g x z]
      exact (hfs z hzs hzx).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hV := (div_pos (hyperbolicRadialVolume_pos (d := n - 1) hq (by positivity : 0 < 3 * r))
      (hyperbolicRadialVolume_pos (d := n - 1) hq (by positivity : 0 < r / 3))).le
    have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) (hsoverlap x)
    rw [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hV] at hh
    exact (Nat.cast_le.mpr hcard).trans hh
  let K := riemannianClosedBallOf g o ((a + b) / 2)
  have hsupport (z : M) (hz : z ∈ s) : tsupport (f z) ⊆ K := by
    intro x hx
    apply (riemannianEDistOf_triangle g o z x).trans
    apply (add_le_add (hsK hz) (hfs z hz hx)).trans
    rw [← ENNReal.ofReal_add ha (by positivity)]
    have hqr0 := mul_nonneg hq hr.le
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hrepr, hr.le, hqr0])
  have hcover (x : M) (hx : x ∈ riemannianClosedBallOf g o a) : ∃ z ∈ s, 1 ≤ f z x := by
    obtain ⟨z, hz, hzx⟩ := hscover x hx
    refine ⟨z, hz, (hfi z hz ?_).ge⟩
    change riemannianEDistOf g z x ≤ ENNReal.ofReal r
    rwa [riemannianEDistOf_comm]
  obtain ⟨χ, hχ, hc, hs, h01, hone, _, hl⟩ := exists_smooth_cutoff_of_finite_pieces g s f hf
    (hg.closedEBall_isCompact o ((a + b) / 2)) hsupport (fun z hz x => (hfr z hz x).1)
    hcover hT hT hN hfg hfl hoverlap
  let η : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  have hinside : K ⊆ riemannianBallOf g o b := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal b
    change riemannianEDistOf g o x ≤ ENNReal.ofReal ((a + b) / 2) at hx
    apply hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hab)).mpr ?_)
    linarith
  refine ⟨hD, η, hc, hs.trans hinside, h01, fun x hx =>
    hone (show riemannianEDistOf g o x ≤ ENNReal.ofReal a from
      (show riemannianEDistOf g o x < ENNReal.ofReal a from hx).le), ?_⟩
  intro x
  have h := hl x
  rw [laplacian_levi_eq g hχ] at h
  apply h.trans
  change _ ≤ 1 + CutoffProfile.derivBound * (N * T) + CutoffProfile.derivBound * (N ^ 2 * T)
  linarith

end DifferentialGeometry
