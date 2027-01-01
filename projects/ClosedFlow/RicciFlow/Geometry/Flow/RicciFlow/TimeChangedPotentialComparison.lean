/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedTimeChangedComparison

/-! # Bounded-potential comparison in either time orientation -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- A lower-bounded potential is absorbed by exponential damping. The actual
potential inequality is required only at positive values, and the full closed
slab is retained. No regularity of the potential itself is needed here. -/
theorem bounded_potential_subsolution_nonpos_time_change
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) (hτc : Continuous τ)
    {T K Q : ℝ} (hT : 0 ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hcarrier : MapsTo τ (Icc 0 T) D.carrier)
    (hregular : MapsTo τ (Ioo 0 T) D.regular)
    (hτ : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ τ t)
    (hspeed : ∀ t ∈ Ioo 0 T, |deriv τ t| ≤ 1)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hRic : ∀ t ∈ Ioo 0 T, ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hut : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (q : ℝ → M → ℝ) (hq : ∀ t ∈ Ioo 0 T, ∀ x, -Q ≤ q t x)
    (hPu : ∀ t ∈ Ioo 0 T, ∀ x, 0 < u t x →
      deriv (fun s => u s x) t ≤
        laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (u t) x -
          q t x * u t x)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B) (hinit : ∀ x, u 0 x ≤ 0)
    : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  let v := fun t x => Real.exp (-Q * t) * u t x
  have hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hu
  have hvt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => v s x) t := by
    intro t ht x
    exact (((hasDerivAt_id t).const_mul (-Q)).exp.mul (hut t ht x).hasDerivAt).differentiableAt
  have hvs : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    fun t ht => contMDiff_const.mul (hus t ht)
  have hPv : ∀ t ∈ Ioo 0 T, ∀ x, 0 < v t x →
      deriv (fun s => v s x) t ≤
        laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (v t) x := by
    intro t ht x hx
    have hup : 0 < u t x := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hx
    have hder := (((hasDerivAt_id t).const_mul (-Q)).exp.mul (hut t ht x).hasDerivAt).deriv
    simp only [id_eq, mul_one] at hder
    change deriv (fun s => v s x) t =
      Real.exp (-Q * t) * -Q * u t x + Real.exp (-Q * t) * deriv (fun s => u s x) t
      at hder
    have hlap := laplacian_smul_at (LeviCivita (S.base.metric (τ t)))
      (S.base.metric (τ t)) (Real.exp (-Q * t)) (x := x)
      (Eventually.of_forall ((hus t ht).mdifferentiable (by norm_num)))
      ((gradientFun_contMDiffAt_one (S.base.metric (τ t))
        (hus t ht).contMDiffAt).mdifferentiableAt (by norm_num))
    change laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (v t) x =
      Real.exp (-Q * t) * laplacian (LeviCivita (S.base.metric (τ t)))
        (S.base.metric (τ t)) (u t) x at hlap
    rw [hder, hlap]
    have h1 := mul_le_mul_of_nonneg_left (hPu t ht x hup) (Real.exp_pos (-Q * t)).le
    have h2 := mul_nonneg (show 0 ≤ Q + q t x by linarith only [hq t ht x])
      (mul_nonneg (Real.exp_pos (-Q * t)).le hup.le)
    nlinarith only [h1, h2]
  obtain ⟨B, hB⟩ := hbounded
  have hvbound : ∃ B' : ℝ, ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ B' := by
    refine ⟨max B 0, ?_⟩
    intro t ht x
    have he : Real.exp (-Q * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact (mul_le_mul_of_nonneg_left ((hB t ht x).trans (le_max_left B 0))
      (Real.exp_pos _).le).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right he (le_max_right B 0))
  have hi : ∀ x, v 0 x ≤ 0 := by
    intro x
    simpa only [v, mul_zero, Real.exp_zero, one_mul] using hinit x
  have hresult := bounded_subsolution_nonpos_time_change S hS τ hτc hT hn hK hcarrier
    hregular hτ hspeed hcomplete hRic v hv hvt hvs hPv hvbound hi
  intro t ht x
  have hh := hresult t ht x
  dsimp only [v] at hh
  nlinarith only [hh, Real.exp_pos (-Q * t)]

end RicciFlow.Geometry.Flow
