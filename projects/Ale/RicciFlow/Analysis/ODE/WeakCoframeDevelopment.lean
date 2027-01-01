/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.CoframeApproximation
import RicciFlow.Analysis.Convolution.WeakBilinearApproximation
import RicciFlow.Analysis.Calculus.LocalInverseFrame

/-! # Actual local C1 development of a continuous weak equation

The target is a genuine local Maurer–Cartan coframe, with no group structure.
Compact extension and convolution construct the smooth approximations; actual
radial ODEs and their estimates construct the developing map and derivative.
-/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private local instance : CompleteSpace Q := FiniteDimensional.complete ℝ Q

/-- A continuous one-form satisfying the antisymmetric weak bilinear identity
has a normalized local C1 development into every actual local Maurer–Cartan
coframe for the same bracket. Neither an integrating Lie group nor individual
weak derivatives nor smooth approximations are inputs. -/
theorem exists_C1_development_of_weak_equation
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (B : E →L[ℝ] E →L[ℝ] E) (hskew : ∀ a b, B a b = -B b a)
    (z₀ : Q) (hp : (theta z₀).IsInvertible)
    {V : Set Q} (hV : IsOpen V) (hzV : z₀ ∈ V)
    (hMC : ∀ z ∈ V, ∀ u v : Q,
      fderiv ℝ theta z u v - fderiv ℝ theta z v u + B (theta z u) (theta z v) = 0)
    {omega : P → P →L[ℝ] E} {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (homega : ContinuousOn omega U)
    (hweak : ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
        ∫ y, φ y • B (omega y u) (omega y v) ∂μ) :
    ∃ r > 0, ball (0 : P) r ⊆ U ∧ ∃ f : P → Q,
      ContDiffOn ℝ 1 f (ball (0 : P) r) ∧ f 0 = z₀ ∧
      MapsTo f (ball (0 : P) r) V ∧
      ∀ x ∈ ball (0 : P) r, (theta (f x)).comp (fderiv ℝ f x) = omega x := by
  obtain ⟨ρ₀, hρ₀, A, hA, _, hi⟩ :=
    ContinuousLinearMap.exists_contDiff_local_inverse_frame theta htheta z₀ hp
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let ρ := min ρ₀ (s / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (half_pos hs)
  have hρ₀le : ρ ≤ ρ₀ := min_le_left _ _
  have hρs : ρ ≤ s / 2 := min_le_right _ _
  have hballV : closedBall z₀ ρ ⊆ V := by
    intro z hz
    exact hsV ((mem_closedBall.mp hz).trans_lt (hρs.trans_lt (half_lt_self hs)))
  obtain ⟨a, ha, haU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  let R := a / 8
  have hR : 0 < R := by dsimp [R]; positivity
  have hKU : closedBall (0 : P) (4 * R) ⊆ U := by
    intro x hx
    apply haU
    rw [mem_ball]
    have hx' : dist x 0 ≤ 4 * R := hx
    dsimp [R] at hx'
    linarith
  obtain ⟨eta, heta, hetac, heq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      (n := 0) (isCompact_closedBall (0 : P) (4 * R)) hU hKU (contDiffOn_zero.mpr homega)
  have hsmall : ball (0 : P) (2 * R) ⊆ closedBall (0 : P) (4 * R) := by
    intro x hx
    rw [mem_closedBall]
    have hx' : dist x 0 < 2 * R := hx
    linarith
  have hweaketa : ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : P) (2 * R) →
      (∫ y, (fderiv ℝ φ y u) • eta y v - (fderiv ℝ φ y v) • eta y u ∂μ) =
        ∫ y, φ y • B (eta y u) (eta y v) ∂μ := by
    intro u v φ hφ hc hs
    have hd (y : P) : (fderiv ℝ φ y u) • eta y v - (fderiv ℝ φ y v) • eta y u =
        (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u := by
      by_cases hy : y ∈ tsupport φ
      · rw [heq.self_of_nhdsSet (hsmall (hs hy))]
      · rw [fderiv_of_notMem_tsupport ℝ hy]
        simp
    have hb (y : P) : φ y • B (omega y u) (omega y v) = φ y • B (eta y u) (eta y v) := by
      by_cases hy : y ∈ tsupport φ
      · rw [heq.self_of_nhdsSet (hsmall (hs hy))]
      · rw [image_eq_zero_of_notMem_tsupport hy]
        simp
    exact (integral_congr_ae (Eventually.of_forall hd)).trans
      ((hweak u v φ hφ hc (hs.trans (hsmall.trans hKU))).trans
        (integral_congr_ae (Eventually.of_forall hb)))
  obtain ⟨M, hM, b, hb, hbM, hbconv, hbdef⟩ :=
    exists_smooth_approximation_of_weak_bilinear_equation B
      (contDiff_zero.mp heta) hetac hR hweaketa
  obtain ⟨r, hr, hrR, hdev⟩ := exists_uniform_radius_development_of_approximation
    (P := P) theta htheta A hA B hskew z₀ hρ
    (fun z hz => hi z (closedBall_subset_closedBall hρ₀le hz))
    (fun z hz => hMC z (hballV hz)) hR hM
  obtain ⟨f, hf, hfzero, hfstay, hfderiv⟩ := hdev eta b
    (fun n => 1 / ((n : ℝ) + 1)) hb (fun n x _ => hbM n x)
    hbconv.tendstoUniformlyOn (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat hbdef
  have hrK : ball (0 : P) r ⊆ closedBall (0 : P) (4 * R) := by
    intro x hx
    rw [mem_closedBall]
    have hx' : dist x 0 < r := hx
    linarith
  exact ⟨r, hr, hrK.trans hKU, f, hf, hfzero, fun x hx => hballV (hfstay hx),
    fun x hx => (hfderiv x hx).trans (heq.self_of_nhdsSet (hrK hx))⟩

end LocalCoframe
