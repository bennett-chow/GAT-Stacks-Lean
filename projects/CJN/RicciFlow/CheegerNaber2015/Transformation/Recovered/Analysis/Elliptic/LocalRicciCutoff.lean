/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.LocalRicciCover
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.FiniteOverlapBounds
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.SmoothCompositionBounds
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ScaledRicciCutoff

/-! Actual smooth cutoffs under Ricci control only on the original double ball. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.Analysis
open Geometry.Riemannian.VolumeComparison

/-- A dimension-only upper bound for overlap of the selected radius-1/12 net. -/
def localRicciCutoffOverlap (n : ℕ) : ℝ :=
  (hyperbolicRadialVolume 1 (n - 1) (1 / 4) /
    hyperbolicRadialVolume 1 (n - 1) (1 / 36)) ^ 2

/-- The explicit dimension-only derivative bound after gluing the local cutoffs. -/
def localRicciCutoffBound (n : ℕ) : ℝ :=
  let D := CutoffProfile.derivBound
  let N := localRicciCutoffOverlap n
  let T := 144 * ricciCutoffBound n
  1 + D ^ 2 * (N ^ 2 * T) + D * (N * T) + D * (N ^ 2 * T)

/-- The local cutoff constant is positive in positive dimension. -/
theorem local_ricci_cutoff_bound_pos {n : ℕ} (hn : 0 < n) :
    0 < localRicciCutoffBound n := by
  have hD := CutoffProfile.derivBound_nonneg
  have hC := (ricci_cutoff_bound_pos hn).le
  have hN : 0 ≤ localRicciCutoffOverlap n := sq_nonneg _
  unfold localRicciCutoffBound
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

/-- Ricci control on B2 alone gives a genuine smooth compact cutoff equal to one
on closed B1 and supported in closed B(3/2), with dimension-only derivative bounds. -/
theorem exists_smooth_cutoff_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o 1) ∧
      (∀ x, normGradSqFun g χ x ≤ localRicciCutoffBound (Module.finrank ℝ E)) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        localRicciCutoffBound (Module.finrank ℝ E)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  classical
  let n := Module.finrank ℝ E
  let T := 144 * ricciCutoffBound n
  let N := localRicciCutoffOverlap n
  have hC := (ricci_cutoff_bound_pos (NeZero.pos n)).le
  have hT : 0 ≤ T := mul_nonneg (by norm_num) hC
  have hN : 0 ≤ N := sq_nonneg _
  obtain ⟨s, hsK, hscover, hsoverlap⟩ := exists_local_ricci_cover_with_overlap
    g hg (r := 1 / 12) (by norm_num) (by norm_num) o hRic
  have hcut (z : M) (hz : z ∈ s) := exists_smooth_ricci_cutoff_at_radius g hg hn z
    (R := 1 / 12) (by norm_num) (by
      intro y hy v
      have hyo : y ∈ riemannianBallOf g o 2 := by
        have hh := (riemannianEDistOf_triangle g o z y).trans
          (add_le_add (hsK hz) hy.le)
        apply hh.trans_lt
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
      have hcoef : -((n - 1 : ℕ) : ℝ) / (1 / 12 : ℝ) ^ 2 ≤ -((n - 1 : ℕ) : ℝ) := by
        have hm : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        norm_num
        linarith
      exact (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g y v)).trans
        (hRic y hyo v))
  choose! f hf hfc hfs hfr hfi hfg hfl using hcut
  have hfg' (z : M) (hz : z ∈ s) (x : M) : normGradSqFun g (f z) x ≤ T := by
    convert hfg z hz x using 1
    dsimp only [T]
    ring
  have hfl' (z : M) (hz : z ∈ s) (x : M) : |laplacian (LeviCivita g) g (f z) x| ≤ T := by
    convert hfl z hz x using 1
    dsimp only [T]
    ring
  have hoverlap (x : M) : ((s.filter (fun z => x ∈ tsupport (f z))).card : ℝ) ≤ N := by
    have hcard : (s.filter (fun z => x ∈ tsupport (f z))).card ≤
        (s.filter (fun z => riemannianEDistOf g x z ≤ ENNReal.ofReal (2 * (1 / 12)))).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr ⟨hzs, ?_⟩
      have hh := hfs z hzs hzx
      rw [riemannianEDistOf_comm g x z]
      exact hh.trans (by norm_num)
    have hratio : 0 ≤ hyperbolicRadialVolume 1 (n - 1) (1 / 4) /
        hyperbolicRadialVolume 1 (n - 1) (1 / 36) :=
      (div_pos (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
        (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))).le
    have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) (hsoverlap x)
    norm_num only [show (3 : ℝ) * (1 / 12) = 1 / 4 by norm_num,
      show (1 / 12 : ℝ) / 3 = 1 / 36 by norm_num,
      ENNReal.toReal_natCast, ENNReal.toReal_pow] at hh
    rw [ENNReal.toReal_ofReal hratio] at hh
    norm_num only [show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num] at hcard
    exact (Nat.cast_le.mpr hcard).trans hh
  let S := fun x => ∑ z ∈ s, f z x
  have hS : ContMDiff I 𝓘(ℝ) ∞ S := contMDiff_finsetSum hf
  have hSb := finite_smooth_sum_derivative_bounds_of_overlap g s f hf
    hT hT hN hfg' hfl' hoverlap
  obtain ⟨ψ, hψ, hψr, hψ0, hψ1, hψd, hψdd⟩ :=
    exists_smooth_plateau_with_derivative_bounds (by norm_num : (0 : ℝ) < 1)
  norm_num only [sub_zero, one_pow, div_one] at hψd hψdd
  let χ := fun x => ψ (S x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hψ.contMDiff.comp hS
  have hχs : tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) := by
    apply closure_minimal _ (hg.closedEBall_isCompact o (3 / 2)).isClosed
    intro x hx
    by_contra hnK
    have hz (z : M) (hzs : z ∈ s) : f z x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzx
      have hh := (riemannianEDistOf_triangle g o z x).trans
        (add_le_add (hsK hzs) (hfs z hzs hzx))
      apply hnK (hh.trans ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hS0 : S x = 0 := Finset.sum_eq_zero hz
    exact hx (by dsimp only [χ]; rw [hS0]; exact hψ0 0 le_rfl)
  have hχone : EqOn χ (fun _ => 1) (riemannianClosedBallOf g o 1) := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hscover x hx
    have hfx : f z x = 1 := hfi z hz (by
      change riemannianEDistOf g z x ≤ ENNReal.ofReal (1 / 12)
      rwa [riemannianEDistOf_comm])
    apply hψ1
    have hh := Finset.single_le_sum (fun i hi => (hfr i hi x).1) hz
    rw [hfx] at hh
    exact hh
  let D := CutoffProfile.derivBound
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hgBound : D ^ 2 * (N ^ 2 * T) ≤ localRicciCutoffBound n := by
    change _ ≤ 1 + D ^ 2 * (N ^ 2 * T) + D * (N * T) + D * (N ^ 2 * T)
    have h1 : 0 ≤ D * (N * T) := by positivity
    have h2 : 0 ≤ D * (N ^ 2 * T) := by positivity
    linarith
  have hlBound : D * (N * T) + D * (N ^ 2 * T) ≤ localRicciCutoffBound n := by
    change _ ≤ 1 + D ^ 2 * (N ^ 2 * T) + D * (N * T) + D * (N ^ 2 * T)
    have hh : 0 ≤ D ^ 2 * (N ^ 2 * T) := by positivity
    linarith
  have hcomp (x : M) := gradient_laplacian_comp_bounds g hS x hψ
    (hψd (S x)) (hψdd (S x)) (hSb x).1 (hSb x).2
  exact ⟨χ, hχ, (hg.closedEBall_isCompact o (3 / 2)).of_isClosed_subset
    (isClosed_tsupport χ) hχs, hχs, fun x => hψr (S x), hχone,
    fun x => (hcomp x).1.trans hgBound, fun x => (hcomp x).2.trans hlBound⟩
end DifferentialGeometry
