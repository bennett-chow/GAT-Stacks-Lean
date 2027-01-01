/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalAverageRestriction
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Centered harmonic test data derived from the original controlled B8 hypotheses. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B8 harmonic Gram errors yield the local asymptotic Ricci hypothesis,
centered smooth harmonic coordinates, and normalized B1 squared cross errors.
No smaller-ball error bound or absolute volume lower bound is assumed. -/
theorem original_harmonic_gram_interior_test_inputs
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i j x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i j) x = 0) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    (∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) ∧
    (∀ i α, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => u i α x - u i α (o i))
      (riemannianBallOf (g i) (o i) 2)) ∧
    (∀ i α x, x ∈ riemannianBallOf (g i) (o i) 1 →
      laplacian (LeviCivita (g i)) (g i) (fun y => u i α y - u i α (o i)) x = 0) ∧
    ∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 1,
      ((g i).inner x (gradFun (g i) (fun y => u i α y - u i α (o i)) x)
        (gradFun (g i) (fun y => u i β y - u i β (o i)) x) -
        (if α = β then 1 else 0)) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  intro hGi hG
  have hRic8 (q : ℝ) (hq : 0 < q) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    filter_upwards [hκzero.eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < 16 * q ^ 2))] with i hi
    intro x hx v
    have hc : -(q ^ 2) ≤ -κ i / 16 := by linarith
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Module.finrank ℝ E - 1)))
      (metric_inner_self_nonneg (g i) x v)
    apply hh.trans
    convert hRic i x hx v using 1
    ring
  have hsub (i : ℕ) {r : ℝ} (hr : r ≤ 8) :
      riemannianBallOf (g i) (o i) r ⊆ riemannianBallOf (g i) (o i) 8 := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal r from hx).trans_le
      (ENNReal.ofReal_le_ofReal hr)
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 8) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hgrad (i : ℕ) (α : Fin k) (x : M i)
      (hx : x ∈ riemannianBallOf (g i) (o i) 8) :
      gradFun (g i) (fun y => u i α y - u i α (o i)) x = gradFun (g i) (u i α) x := by
    have hh := gradientFun_sub (g i)
      (((hu i α).contMDiffAt ((hU i).mem_nhds hx)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c := u i α (o i)))
    rw [gradientFun_const, sub_zero] at hh
    simpa only [gradient_eq_gradFun] using hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    filter_upwards [hRic8 q hq] with i hi
    exact fun x hx v => hi x (hsub i (by norm_num) hx) v
  · intro i α
    exact ((hu i α).sub contMDiffOn_const).mono (hsub i (by norm_num))
  · intro i α x hx
    have hx8 := hsub i (by norm_num : (1 : ℝ) ≤ 8) hx
    rw [laplacian_sub_at_of_contMDiffAt (LeviCivita (g i)) (g i)
      ((hu i α).contMDiffAt ((hU i).mem_nhds hx8)) contMDiffAt_const,
      laplacian_const, hharm i α x hx8, sub_zero]
  · intro α β
    let f (i : ℕ) (x : M i) :=
      ((g i).inner x (gradFun (g i) (u i α) x) (gradFun (g i) (u i β) x) -
        (if α = β then 1 else 0)) ^ 2
    have hlarge : Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 8,
        f i x ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 8))
        atTop (𝓝 0) := by
      apply squeeze_zero (fun i => div_nonneg (integral_nonneg (fun x => sq_nonneg _))
        measureReal_nonneg) ?_ (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hκzero.pow 2)
      intro i
      have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
        (by norm_num : (0 : ℝ) < 8)
      exact (div_le_iff₀ (ENNReal.toReal_pos hv.1 hv.2)).mpr (hG i α β)
    have hsmall := tendsto_normalized_ball_integral_zero_of_larger_ball
      M g hg o (by norm_num : (0 : ℝ) ≤ 1) zero_lt_one (by norm_num : (1 : ℝ) ≤ 8)
      (hRic8 1 zero_lt_one) f (fun i => hGi i α β) (fun i x => sq_nonneg _) hlarge
    apply hsmall.congr'
    apply Eventually.of_forall
    intro i
    dsimp only
    congr 1
    apply setIntegral_congr_fun (isOpen_lt
      (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
    intro x hx
    dsimp only [f]
    rw [hgrad i α x (hsub i (by norm_num) hx), hgrad i β x (hsub i (by norm_num) hx)]
end DifferentialGeometry
