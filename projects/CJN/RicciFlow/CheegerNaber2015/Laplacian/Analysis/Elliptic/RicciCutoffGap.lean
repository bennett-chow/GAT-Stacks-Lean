/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalRicciUniformOverlap
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.FiniteCutoffGluing
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ScaledRicciCutoff

/-! Smooth Ricci cutoffs with quantitative control by the transition width. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.Analysis
open Geometry.Riemannian.VolumeComparison

/-- The numerator in the inverse-square transition-width cutoff bound. -/
def ricciCutoffGapBound (n : ℕ) : ℝ :=
  let D := CutoffProfile.derivBound
  let N := localRicciUniformOverlap n
  let T := 144 * ricciCutoffBound n
  1 + D ^ 2 * (N ^ 2 * T) + D * (N * T) + D * (N ^ 2 * T)

/-- The transition-width cutoff constant is positive in positive dimension. -/
theorem ricci_cutoff_gap_bound_pos {n : ℕ} (hn : 0 < n) :
    0 < ricciCutoffGapBound n := by
  have hD := CutoffProfile.derivBound_nonneg
  have hC := (ricci_cutoff_bound_pos hn).le
  have hN := (local_ricci_uniform_overlap_pos n).le
  unfold ricciCutoffGapBound
  positivity
end DifferentialGeometry.Analysis
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

/-- Under Ricci control on B2, any two radii in [0,2] admit a genuine smooth
cutoff with derivative bound C(n)/(b-a)². The support lies strictly inside B_b. -/
theorem exists_smooth_ricci_cutoff_between_radii
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o ((a + b) / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o a) ∧
      (∀ x, normGradSqFun g χ x ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let r := (b - a) / 12
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 6 := by dsimp [r]; linarith
  have hbuffer : a + 6 * r < 2 := by dsimp [r]; linarith
  let T := ricciCutoffBound n / r ^ 2
  let N := localRicciUniformOverlap n
  have hC := (ricci_cutoff_bound_pos (NeZero.pos n)).le
  have hT : 0 ≤ T := div_nonneg hC (sq_nonneg r)
  have hN : 0 ≤ N := (local_ricci_uniform_overlap_pos n).le
  obtain ⟨s, hsK, hscover, hsoverlap⟩ := exists_buffered_ricci_cover_with_uniform_overlap
    g hg ha hr hr1 hbuffer o hRic
  have hcut (z : M) (hz : z ∈ s) := exists_smooth_ricci_cutoff_at_radius g hg hn z hr (by
    intro y hy v
    have hyo : y ∈ riemannianBallOf g o 2 := by
      have hh := (riemannianEDistOf_triangle g o z y).trans
        (add_le_add (hsK hz) hy.le)
      apply hh.trans_lt
      rw [← ENNReal.ofReal_add ha (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hbuffer
    have hcoef : -((n - 1 : ℕ) : ℝ) / r ^ 2 ≤ -((n - 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hs : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hs hm]
    exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g y v)).trans
      (hRic y hyo v))
  choose! f hf hfc hfs hfr hfi hfg hfl using hcut
  have hoverlap (x : M) : ((s.filter (fun z => x ∈ tsupport (f z))).card : ℝ) ≤ N := by
    have hcard : (s.filter (fun z => x ∈ tsupport (f z))).card ≤
        (s.filter (fun z => riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * r))).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr ⟨hzs, ?_⟩
      have hh := hfs z hzs hzx
      rw [riemannianEDistOf_comm g x z]
      exact hh.trans (ENNReal.ofReal_le_ofReal (by linarith))
    exact (Nat.cast_le.mpr hcard).trans (hsoverlap x)
  have hsupports (z : M) (hz : z ∈ s) :
      tsupport (f z) ⊆ riemannianClosedBallOf g o ((a + b) / 2) := by
    intro x hx
    have hh := (riemannianEDistOf_triangle g o z x).trans
      (add_le_add (hsK hz) (hfs z hz hx))
    apply hh.trans
    rw [← ENNReal.ofReal_add ha (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith)
  have hcover (x : M) (hx : x ∈ riemannianClosedBallOf g o a) :
      ∃ z ∈ s, 1 ≤ f z x := by
    obtain ⟨z, hz, hzx⟩ := hscover x hx
    refine ⟨z, hz, ?_⟩
    have hh : f z x = 1 := hfi z hz (by
      change riemannianEDistOf g z x ≤ ENNReal.ofReal r
      rwa [riemannianEDistOf_comm])
    exact hh.ge
  obtain ⟨χ, hχ, hχc, hχs, hχr, hχone, hχg, hχl⟩ :=
    exists_smooth_cutoff_of_finite_pieces g s f hf
      (hg.closedEBall_isCompact o ((a + b) / 2)) hsupports
      (fun z hz x => (hfr z hz x).1) hcover hT hT hN hfg hfl hoverlap
  let D := CutoffProfile.derivBound
  let T₀ := 144 * ricciCutoffBound n
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hT₀ : 0 ≤ T₀ := mul_nonneg (by norm_num) hC
  have hgap : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hTeq : T = T₀ / (b - a) ^ 2 := by
    dsimp only [T, T₀, r]
    rw [div_pow, div_div_eq_mul_div]
    ring
  have hgBound : D ^ 2 * (N ^ 2 * T₀) ≤ ricciCutoffGapBound n := by
    change _ ≤ 1 + D ^ 2 * (N ^ 2 * T₀) + D * (N * T₀) + D * (N ^ 2 * T₀)
    have h1 : 0 ≤ D * (N * T₀) := by positivity
    have h2 : 0 ≤ D * (N ^ 2 * T₀) := by positivity
    linarith
  have hlBound : D * (N * T₀) + D * (N ^ 2 * T₀) ≤ ricciCutoffGapBound n := by
    change _ ≤ 1 + D ^ 2 * (N ^ 2 * T₀) + D * (N * T₀) + D * (N ^ 2 * T₀)
    have hh : 0 ≤ D ^ 2 * (N ^ 2 * T₀) := by positivity
    linarith
  refine ⟨χ, hχ, hχc, hχs, hχr, hχone, ?_, ?_⟩
  · intro x
    apply (hχg x).trans
    change D ^ 2 * (N ^ 2 * T) ≤ _
    rw [hTeq]
    calc
      _ = (D ^ 2 * (N ^ 2 * T₀)) / (b - a) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hgBound hgap.le
  · intro x
    apply (hχl x).trans
    change D * (N * T) + D * (N ^ 2 * T) ≤ _
    rw [hTeq]
    calc
      _ = (D * (N * T₀) + D * (N ^ 2 * T₀)) / (b - a) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hlBound hgap.le
end DifferentialGeometry
