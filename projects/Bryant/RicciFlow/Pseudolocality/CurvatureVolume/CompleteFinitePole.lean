/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.FiniteScale
import RicciFlow.Pseudolocality.CurvatureVolume.InitialRescaling
import RicciFlow.Geometry.Flow.RicciFlow.CompleteInitialCapDissipation

/-!
# Exclusion of a finite selected curvature pole on a complete manifold

This is the analytic contradiction after point selection and the independent
isoperimetric theorem have bounded the time-curvature product. All cylinder
hypotheses are explicit intermediate data, not hypotheses of a new provider.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A selected pole cannot satisfy the finite cutoff majorant below one. The
same initial slice and included pole time are retained under rescaling. -/
theorem false_of_complete_selected_initial_curvature_cylinder
    {g : ℝ → SmoothRiemannianMetric I M} {T Q A ε w Csq : ℝ}
    (hT : 0 < T) (hg : IsRicciFlowOn g (Icc 0 T))
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t)) (p : M)
    (hQ : 0 < Q) (hε : 0 < ε) (hQε : 1 / ε ^ 2 ≤ Q) (hQT : Q * T ≤ 1)
    (hw : 1 ≤ w) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hbuffer : 2 * w ≤ Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * 4)) * A)
    (hsmall : Real.exp (rmTowerCost (Module.finrank ℝ E) 0 * 4) *
      (ε ^ 4 + 288 * curvatureCutoffError (Module.finrank ℝ E) 4 Csq w) < 1)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (g 0) p (A / Real.sqrt Q),
      curvatureNorm (g t) x ≤ 4 * Q)
    (hinit : ∀ x ∈ riemannianBallOf (g 0) p (A / Real.sqrt Q),
      curvatureNorm (g 0) x ≤ 1)
    (hpole : curvatureNorm (g T) p = Q) : False := by
  let ĝ := fun s => scaleMetric Q hQ (g (s / Q))
  have ht' : 0 < Q * T := mul_pos hQ hT
  have hg' : IsRicciFlowOn ĝ (Icc 0 (Q * T)) := by
    simpa only [zero_add] using
      (hg.parabolic Q hQ 0).mono (by
        simpa only [zero_add] using parabolic_closed_slab_subset (a := 0) (T := T) hQ)
  let D := Geometry.Curvature.RealTimeInterval.closed 0 (Q * T) ht'.le
  let S : SolutionOn (I := I) (M := M) D := { base.metric := ĝ }
  have hS : IsSolutionOn S := hg'.isSolutionOn (uniqueDiffOn_Icc ht')
  obtain ⟨hp, hi, hc⟩ := rescaled_initial_curvature_cylinder hQ p hcap hinit hpole
  have hA : 0 < A := by
    have hpos := lt_of_lt_of_le (by linarith : (0 : ℝ) < 2 * w) hbuffer
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
  have hbuf : 2 * w ≤ Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * 4 * (Q * T))) * A :=
    hbuffer.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left hQT
        (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * 4)
      nlinarith only [hh])) hA.le)
  have hi' : ∀ x ∈ riemannianBallOf (S.base.metric 0) p A,
      nablaKRm04NormSqIntrinsic S 0 0 x ≤ ε ^ 4 := by
    intro x hx
    rw [← curvatureNorm_sq_solution S]
    have hcurv : curvatureNorm (ĝ 0) x ≤ ε ^ 2 := by
      apply (hi x hx).trans
      have hh := one_div_le_one_div_of_le (by positivity : 0 < 1 / ε ^ 2) hQε
      simpa only [one_div, inv_inv] using hh
    change curvatureNorm (ĝ 0) x ^ 2 ≤ ε ^ 4
    calc
      _ ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcurv 2
      _ = ε ^ 4 := by ring
  have hcomplete' : ∀ s ∈ Icc 0 (Q * T), RiemannianMetricComplete (ĝ s) := by
    intro s hs
    apply (hcomplete (s / Q) ⟨div_nonneg hs.1 hQ.le, ?_⟩).scaleMetric Q hQ
    exact (div_le_iff₀ hQ).mpr (by simpa only [mul_comm T Q] using hs.2)
  have hh := curvatureNormSq_complete_bound_of_initial_ball_cap S hS ht' hw
    (by norm_num : (0 : ℝ) ≤ 4) (by positivity : 0 ≤ ε ^ 4) hCsq hsq hbuf
    (by intro t ht; exact ht) (by intro t ht; exact ht)
    hcomplete' p hi' hc (Q * T) ⟨ht'.le, le_rfl⟩ p
    (by simp [riemannianClosedBallOf, riemannianEDistOf_self])
  have hp' : nablaKRm04NormSqIntrinsic S 0 (Q * T) p = 1 := by
    rw [← curvatureNorm_sq_solution S]
    change curvatureNorm (ĝ (Q * T)) p ^ 2 = 1
    rw [hp, one_pow]
  rw [hp'] at hh
  have hd : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have herr := curvatureCutoffError_nonneg hd (by norm_num : (0 : ℝ) ≤ 4)
    hCsq (by linarith : 0 ≤ w)
  have hcoeff : 0 ≤ 18 * curvatureCutoffError (Module.finrank ℝ E) 4 Csq w * 4 ^ 2 := by
    positivity
  have hcost : 0 ≤ rmTowerCost (Module.finrank ℝ E) 0 * 4 := by
    exact mul_nonneg (rmTowerCost_nonneg _ _) (by norm_num)
  have hmajor := mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQT hcost))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQT hcoeff))
    (by positivity : 0 ≤ ε ^ 4 +
      (18 * curvatureCutoffError (Module.finrank ℝ E) 4 Csq w * 4 ^ 2) * (Q * T))
    (Real.exp_pos (rmTowerCost (Module.finrank ℝ E) 0 * 4 * 1)).le
  have hfinal : 1 ≤ Real.exp (rmTowerCost (Module.finrank ℝ E) 0 * 4) *
      (ε ^ 4 + 288 * curvatureCutoffError (Module.finrank ℝ E) 4 Csq w) := by
    convert hh.trans hmajor using 1
    ring_nf
  exact (not_lt_of_ge hfinal) hsmall

end RicciFlow.Pseudolocality
