/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Consequences
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator

/-! # Scalar detection of high curvature

Hamilton's curvature operator in dimension three counts twice sectional curvature.
Its trace is the scalar curvature; the sum of the squares of its eigenvalues is
the squared covariant tensor norm. Hamilton--Ivey pinching converts arbitrarily
high full curvature into arbitrarily high scalar curvature on the same flow.
-/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.ScalarPinchingBlowup

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Tensor0SBundle Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- Least doubled sectional curvature at a point. -/
def leastDoubled (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  2 * leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x)

/-- Norm of the covariant (0,4) Riemann tensor. -/
def fullNorm (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 4 (metricRm04At g x))

private theorem three_squares {a b c X : ℝ} (hX : 0 ≤ X)
    (ha : 0 ≤ a + X) (hb : 0 ≤ b + X) (hc : 0 ≤ c + X) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ max (a + b + c) 0 + Real.sqrt 6 * X := by
  let R := a + b + c
  have hshift : a ^ 2 + b ^ 2 + c ^ 2 ≤ R ^ 2 + 4 * R * X + 6 * X ^ 2 := by
    dsimp [R]
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have hr : (Real.sqrt (6 : ℝ)) ^ 2 = 6 := Real.sq_sqrt (by positivity)
  have hroot : (2 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  change _ ≤ max R 0 + Real.sqrt 6 * X
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (le_max_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hX), hshift.trans ?_⟩
  by_cases hR : 0 ≤ R
  · rw [max_eq_left hR, add_sq R (Real.sqrt 6 * X), mul_pow, hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (mul_nonneg hR hX)]
  · rw [max_eq_right (le_of_not_ge hR), zero_add, mul_pow, hr]
    have hsum : 0 ≤ R + 4 * X := by dsimp [R]; linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hR) hsum]

/-- A pointwise inequality for the actual tensor norm, with no curvature sign assumption. -/
theorem fullNorm_le_scalar_and_negative_part
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3) :
    fullNorm g x ≤ max (metricScalarAt g x) 0 +
      Real.sqrt 6 * max (-(leastDoubled g x)) 0 := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt g x hdim
  let T := metricAlgebraicCurvatureTensorAt g x
  let k := orderedSectionalCurvaturesAt x e T
  have hmin : leastDoubled g x = 2 * k 2 := by
    unfold leastDoubled
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin g x e he T]
  have htrace : metricScalarAt g x = 2 * (k 0 + k 1 + k 2) := by
    have h := trace_traceNormalizedCurvatureOperatorMatrixAt g x e he
    rw [DifferentialGeometry.Geometry.Curvature.traceNormalizedCurvatureOperatorMatrixAt,
      Matrix.trace_smul,
      curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt, Fin.sum_univ_three] at h
    exact h.symm
  have hnorm := normSq0S_eq_four_mul_sum_sq_orderedSectionalCurvaturesAt g x e he T
  rw [Fin.sum_univ_three] at hnorm
  have hn : fullNorm g x = Real.sqrt ((2 * k 0) ^ 2 + (2 * k 1) ^ 2 + (2 * k 2) ^ 2) := by
    unfold fullNorm
    apply congrArg Real.sqrt
    change normSq0S g x 4 (T : Tensor04At (I := I) (M := M) x) = _
    rw [hnorm]
    dsimp only [k]
    ring
  let X := max (-(leastDoubled g x)) 0
  have hanti := orderedSectionalCurvaturesAt_antitone x e T
  have hpos (i : Fin 3) : 0 ≤ 2 * k i + X := by
    have hi : k 2 ≤ k i := hanti (show i ≤ 2 by omega)
    have hX : -(2 * k 2) ≤ X := by simpa only [X, hmin] using
      (le_max_left (-(2 * k 2)) 0)
    linarith
  rw [hn, htrace]
  convert three_squares (X := X) (le_max_right _ _) (hpos 0) (hpos 1) (hpos 2) using 1
  congr 2
  ring
-- End of fullNorm_le_scalar_and_negative_part

variable [CompactSpace M]

/-- Full curvature at a spacetime point is controlled by scalar curvature and a single
lower eigenvalue bound on the initial slice. -/
theorem fullNorm_le_of_hamilton_ivey
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {t₀ t K : ℝ} (hK : 0 < K) (ht : t₀ ≤ t)
    (hslab : Icc t₀ t ⊆ D.carrier) (hreg : Ioo t₀ t ⊆ D.regular)
    (hinit : ∀ x, -K ≤ leastDoubled (S.base.metric t₀) x) (x : M) :
    fullNorm (S.base.metric t) x ≤ (1 + Real.sqrt 6) *
      max (Real.exp 4 * K) (max (S.scalar t x) 0) := by
  let R := S.scalar t x
  let ν := leastDoubled (S.base.metric t) x
  let X := max (-ν) 0
  let B := max (Real.exp 4 * K) (max R 0)
  have hB : 0 ≤ B := (le_max_right R 0).trans (le_max_right _ _)
  have hX : X ≤ B := by
    refine max_le ?_ hB
    by_contra! h
    have hν : ν < 0 := by linarith
    have hthreshold : Real.exp 4 * K < -ν := (le_max_left _ _).trans_lt h
    have hage : K⁻¹ ≤ K⁻¹ + t - t₀ := by linarith
    have hscale : Real.exp 4 < (K⁻¹ + t - t₀) * (-ν) := by
      calc
        Real.exp 4 < (-ν) / K := (lt_div_iff₀ hK).2 hthreshold
        _ = K⁻¹ * (-ν) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hage (by linarith)
    have hlog : 4 < Real.log ((K⁻¹ + t - t₀) * (-ν)) :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hscale)).2 hscale
    have hpin := hamilton_ivey_pinching_scaled (I := I) S hS (T := t - t₀)
      (sub_nonneg.mpr ht) hK (by simpa only [add_sub_cancel] using hslab)
      (by simpa only [add_sub_cancel] using hreg) hdim hinit t ⟨ht, by simp⟩ x hν
    have hrow : (-ν) * (Real.log ((K⁻¹ + t - t₀) * (-ν)) - 3) ≤ R := hpin
    have hR : R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [mul_pos (show 0 < -ν by linarith) (sub_pos.mpr hlog)]
  have hk := fullNorm_le_scalar_and_negative_part (S.base.metric t) x hdim
  change fullNorm (S.base.metric t) x ≤ max R 0 + Real.sqrt 6 * X at hk
  calc
    fullNorm (S.base.metric t) x ≤ max R 0 + Real.sqrt 6 * X := hk
    _ ≤ B + Real.sqrt 6 * B :=
      add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _))
    _ = (1 + Real.sqrt 6) * B := by ring
-- End of fullNorm_le_of_hamilton_ivey

/-- Along any spacetime sequence on the same closed flow, divergence of the full
curvature norm forces divergence of scalar curvature at those very points. -/
theorem scalar_tendsto_top_of_fullNorm_tendsto_top
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {t₀ K : ℝ} (hK : 0 < K)
    (hinit : ∀ x, -K ≤ leastDoubled (S.base.metric t₀) x)
    {ι : Type*} {l : Filter ι} (time : ι → ℝ) (point : ι → M)
    (ht : ∀ i, t₀ ≤ time i) (hslab : ∀ i, Icc t₀ (time i) ⊆ D.carrier)
    (hreg : ∀ i, Ioo t₀ (time i) ⊆ D.regular)
    (hRm : Tendsto (fun i => fullNorm (S.base.metric (time i)) (point i)) l atTop) :
    Tendsto (fun i => S.scalar (time i) (point i)) l atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  let b := max (Real.exp 4 * K) (max a 0)
  have hlarge := (tendsto_atTop.1 hRm) ((1 + Real.sqrt 6) * b + 1)
  filter_upwards [hlarge] with i hi
  by_contra! hn
  have hcap := fullNorm_le_of_hamilton_ivey S hS hdim hK (ht i)
    (hslab i) (hreg i) hinit (point i)
  have hmax : max (Real.exp 4 * K) (max (S.scalar (time i) (point i)) 0) ≤ b :=
    max_le_max_left _ (max_le_max_right _ hn.le)
  have := hcap.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
  linarith
-- End of scalar_tendsto_top_of_fullNorm_tendsto_top

end RicciFlow.ScalarPinchingBlowup
