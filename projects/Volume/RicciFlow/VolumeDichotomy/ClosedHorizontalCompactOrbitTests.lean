/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompleteFlowCutoff
import DifferentialGeometry.Analysis.ODE.GradientFlow
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Compact approximations to every bounded continuous transverse observable -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.ODE
open scoped Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- Smooth the observable on the regular slice, then evaluate that approximation at the
zero-height representative of its orbit. Orbital averaging cutoffs make the resulting
tests compact and control their full signed directional derivative uniformly. -/
theorem closedLine_compact_smooth_tests_for_invariant_observable
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (w : M → ℝ) (sw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w)
    (φ : ℝ → M → M) (sφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry φ))
    (zero : ∀ x, φ 0 x = x) (add : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (traj : ∀ x, IsMIntegralCurve (fun t => φ t x) (gradientFun g w))
    (hw : ∀ t x, w (φ t x) = w x + t) (a : M →ᵇ ℝ) (ha : ∀ t x, a (φ t x) = a x) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      (∀ n x, |f n x| ≤ ‖a‖+1) ∧ (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (a x))) ∧
      ∀ n x, |g.inner x (gradientFun g w x) (gradientFun g (f n) x)| ≤ (‖a‖+1)/(n+1) := by
  classical
  let T (n : ℕ) := (n : ℝ)+1
  have pos n : 0 < T n := by dsimp [T]; positivity
  choose χ smooth compact unit one derivative using fun n =>
    closedLine_compact_cutoff_for_complete_flow φ sφ zero add
      (isCompact_compactCovering M n) (pos n)
  choose A approx _ using fun n => a.continuous.exists_contMDiff_approx 𝓘(ℝ, E) ⊤
    (continuous_const (y := 1/T n)) (fun _ => one_div_pos.mpr (pos n))
  let r (x : M) := φ (-w x) x
  have sr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r := sφ.comp (sw.neg.prodMk contMDiff_id)
  have same (t : ℝ) (x : M) : r (φ t x) = r x := by
    simp only [r,hw,add,neg_add_rev]
    congr 1
    ring
  let f (n : ℕ) (x : M) := χ n x * A n (r x)
  have sf n : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f n) := (smooth n).mul ((A n).contMDiff.comp sr)
  have clos n x : dist (A n (r x)) (a x) ≤ 1/T n := by
    simpa only [r,ha] using (approx n (r x)).le
  have cap n x : |A n (r x)| ≤ ‖a‖+1 := by
    have h := norm_le_norm_add_const_of_dist_le (clos n x)
    have le : 1/T n ≤ 1 :=
      (div_le_one₀ (pos n)).mpr (by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n])
    exact h.trans (add_le_add (a.norm_coe_le_norm x) le)
  refine ⟨f,fun n => ⟨sf n,(compact n).mul_right⟩,?_,?_,?_⟩
  · intro n x
    exact (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (unit n x).1]; exact (unit n x).2)).trans (cap n x))
  · intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    obtain ⟨j,hj⟩ := exists_mem_compactCovering x
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop j] with n hn
    simpa only [f,one n x (compactCovering_subset M hn hj),one_mul,T] using clos n x
  · intro n x
    obtain ⟨d,hd,bnd⟩ := derivative n x
    have deriv := hasDerivAt_df_comp_integralCurve (f n) (sf n) (gradientFun g w) (traj x) 0
    change HasDerivAt (fun t => f n (φ t x)) (mvfderiv 𝓘(ℝ, E) (f n) (φ 0 x)
      (gradientFun g w (φ 0 x))) 0 at deriv
    rw [zero,← inner_gradientFun g (f n),g.symm x (gradientFun g (f n) x)] at deriv
    have actual : HasDerivAt (fun t => f n (φ t x)) (d*A n (r x)) 0 := by
      simpa only [f,same] using hd.mul_const (A n (r x))
    rw [deriv.unique actual,abs_mul,div_eq_mul_inv, mul_comm (‖a‖+1)]
    exact mul_le_mul (by simpa only [one_div,T] using bnd) (cap n x) (abs_nonneg _)
      (inv_nonneg.mpr (pos n).le)

end RicciFlow.VolumeDichotomy
