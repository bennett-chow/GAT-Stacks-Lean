/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.PointPicking
import RicciFlow.Pseudolocality.CurvatureVolume.InitialRescaling
import RicciFlow.Pseudolocality.CurvatureVolume.FiniteScale

/-!
# Point selection retaining the original unit initial ball

The selected point stays in the original quarter ball. Its entire selected
initial cylinder stays in the original unit ball, so the initial curvature
bound is retained without shrinking the original radius with the duration.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bad pole in the original eighth ball has an earlier pole in the quarter
ball, with an initial-to-pole cap on the same initial metric ball. -/
theorem exists_buffered_initial_curvature_pole
    {g : ℝ → SmoothRiemannianMetric I M} {T t ε : ℝ}
    (hbound : UniformCurvatureBound g (Icc 0 T)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p x : M) (ht : t ∈ Ioc 0 T)
    (hx : x ∈ riemannianBallOf (g 0) p (1 / 8))
    (hbad : 1 / ε ^ 2 < curvatureNorm (g t) x)
    (hinit : ∀ y ∈ riemannianBallOf (g 0) p 1, curvatureNorm (g 0) y ≤ 1) :
    ∃ τ ∈ Ioc 0 t, ∃ q ∈ riemannianBallOf (g 0) p (1 / 4),
      let Q := curvatureNorm (g τ) q
      1 / ε ^ 2 < Q ∧
        (∀ y ∈ riemannianBallOf (g 0) q ((1 / (16 * ε)) / Real.sqrt Q),
          curvatureNorm (g 0) y ≤ 1) ∧
        ∀ s ∈ Icc 0 τ,
          ∀ y ∈ riemannianBallOf (g 0) q ((1 / (16 * ε)) / Real.sqrt Q),
            curvatureNorm (g s) y ≤ 4 * Q := by
  let A := 1 / (16 * ε)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAe : A * ε = 1 / 16 := by dsimp [A]; field_simp
  have hseed : 0 < curvatureNorm (g t) x :=
    (by positivity : 0 < 1 / ε ^ 2).trans hbad
  obtain ⟨τ, hτ, q, hQ, hfinite, hbudget, hcap⟩ :=
    exists_initial_metric_curvature_pole hbound hA.le p x ht hx hseed
  let Q := curvatureNorm (g τ) q
  have hbadQ : 1 / ε ^ 2 < Q := hbad.trans_le hQ
  have hQpos : 0 < Q := hseed.trans_le hQ
  have hrad : A / Real.sqrt Q ≤ 1 / 16 := by
    simpa only [hAe] using div_sqrt_le_scale_of_inverse_square_le hε hbadQ.le hA.le
  have hradseed : A / Real.sqrt (curvatureNorm (g t) x) ≤ 1 / 16 := by
    simpa only [hAe] using div_sqrt_le_scale_of_inverse_square_le hε hbad.le hA.le
  have hdx : (riemannianEDistOf (g 0) p x).toReal < 1 / 8 :=
    ENNReal.toReal_lt_of_lt_ofReal hx
  have hdq : (riemannianEDistOf (g 0) p q).toReal < 1 / 4 := by
    have hnn : 0 ≤ A / Real.sqrt Q := div_nonneg hA.le (Real.sqrt_nonneg _)
    dsimp only [Q] at hnn
    simp only [mul_div_assoc] at hbudget
    linarith only [hbudget, hradseed, hdx, hnn]
  have hq : q ∈ riemannianBallOf (g 0) p (1 / 4) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hdq
  have hsub : riemannianBallOf (g 0) q (A / Real.sqrt Q) ⊆
      riemannianBallOf (g 0) p 1 := by
    intro y hy
    have hy' : riemannianEDistOf (g 0) q y < ENNReal.ofReal (1 / 16) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal hrad)
    have hh := (riemannianEDistOf_triangle (g 0) p q y).trans_lt
      (ENNReal.add_lt_add hq hy')
    have hc : ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 16 : ℝ) <
        ENNReal.ofReal (1 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr (by norm_num)
    exact hh.trans hc
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  have hQone : 1 ≤ Q := by
    have hh : 1 ≤ 1 / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by nlinarith)
    exact hh.trans hbadQ.le
  refine ⟨τ, hτ, q, hq, hbadQ, fun y hy => hinit y (hsub hy), ?_⟩
  exact curvature_cap_Icc_of_initial_and_Ioc
    (fun y hy => (hinit y (hsub hy)).trans (by linarith)) hcap

end RicciFlow.Pseudolocality
