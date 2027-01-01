/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Divergence
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanSquare

/-!
# Average cost of the horizontal lift

The two original splitting averages control loss of the initial weight and
the total transport cost, with no assumed estimate on flows or images.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Finset ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrated first Hessian lengths are small under the original squared
splitting averages on B₂. The estimate uses extended integrals throughout. -/
theorem lintegral_hessianSum_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ) :
    (∫⁻ x, ENNReal.ofReal (hessianSum g u x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤ k * ENNReal.ofReal δ := by
  let U := riemannianBallOf g p 2
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|U]
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hu.mass_ne_zero hu.mass_ne_top
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  let h := fun a x => Real.sqrt (normSq0S g x 2 (hessTensorAt g (u a) x))
  have hm (a : Fin k) : AEMeasurable (fun x => ENNReal.ofReal (h a x)) ν := by
    have hc : ContinuousOn (h a) U := fun x hx =>
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU (hu.smooth a) hx).sqrt
        |>.continuousWithinAt
    exact ((hc.aestronglyMeasurable hU.measurableSet).smul_measure _).aemeasurable.ennreal_ofReal
  have hbound (a : Fin k) : (∫⁻ x, ENNReal.ofReal (h a x) ∂ν) ≤ ENNReal.ofReal δ := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow hu.tolerance_pos.le]
    apply (sq_lintegral_le_lintegral_sq (hm a)).trans
    have he x : (ENNReal.ofReal (h a x)) ^ 2 = ENNReal.ofReal
        (normSq0S g x 2 (hessTensorAt g (u a) x)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (normSq0S_nonneg g x 2 _)]
    simp_rw [he]
    apply le_trans _ (hu.hessian a).le
    calc
      _ = 1 * ∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x)) ∂ν := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)) le_rfl
  calc
    _ = ∫⁻ x, ∑ a, ENNReal.ofReal (h a x) ∂ν := lintegral_congr fun x =>
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
    _ = ∑ a, ∫⁻ x, ENNReal.ofReal (h a x) ∂ν := lintegral_finsetSum' _ fun a _ => hm a
    _ ≤ ∑ _ : Fin k, ENNReal.ofReal δ := sum_le_sum fun a _ => hbound a
    _ = _ := by simp [nsmul_eq_mul]

/-- The dimensional constant for the loss of the initial good-set weight. -/
def deficitConstant (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : ℝ :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose

theorem deficitConstant_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < deficitConstant k hθ :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose_spec.1

/-- A splitting map has small mean loss of good-set weight. -/
theorem lintegral_goodWeight_deficit_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hu : IsComponentSplittingOnBall g u p 2 δ) :
    (∫⁻ x, ENNReal.ofReal (1 - goodWeight g u hθ x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤
        ENNReal.ofReal (deficitConstant k hθ) * (k ^ 2 * ENNReal.ofReal (δ ^ 2)) := by
  let U := riemannianBallOf g p 2
  let ν := (riemannianVolumeMeasure I M g)[|U]
  let F := fun (a b : Fin k) x => (gram g u x a b - identity k a b) ^ 2
  let C := deficitConstant k hθ
  have hC : 0 ≤ C := (deficitConstant_pos k hθ).le
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hm a b : AEMeasurable (fun x => ENNReal.ofReal (F a b x)) ν := by
    have hc := (contMDiffOn_inner_gradFun g hU (hu.smooth a) (hu.smooth b)).continuousOn
    have he : ContinuousOn (F a b) U := (hc.sub (continuousOn_const (c := identity k a b))).pow 2
    exact ((he.aestronglyMeasurable hU.measurableSet).smul_measure _).aemeasurable.ennreal_ofReal
  have he a b : (∫⁻ x, ENNReal.ofReal (F a b x) ∂ν) ≤ ENNReal.ofReal (δ ^ 2) := by
    simpa only [F, gram, gradientGram, Matrix.of_apply, identity, Matrix.one_apply] using!
      (hu.gram a b).le
  have hs x : ENNReal.ofReal (∑ a, ∑ b, F a b x) = ∑ a, ∑ b, ENNReal.ofReal (F a b x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
    exact sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ∑ a, ∑ b, ENNReal.ofReal (F a b x) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← hs, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal ((exists_one_sub_weight_le_sq_errors k hθ).choose_spec.2 _)
    _ = ENNReal.ofReal C * ∑ a, ∑ b, ∫⁻ x, ENNReal.ofReal (F a b x) ∂ν := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum' _ (fun a _ => Finset.aemeasurable_fun_sum _ (fun b _ => hm a b))]
      congr 1
      exact sum_congr rfl fun a _ => lintegral_finsetSum' _ fun b _ => hm a b
    _ ≤ ENNReal.ofReal C * ∑ _ : Fin k, ∑ _ : Fin k, ENNReal.ofReal (δ ^ 2) :=
      mul_le_mul' le_rfl (sum_le_sum fun a _ => sum_le_sum fun b _ => he a b)
    _ = _ := by simp [C, nsmul_eq_mul, sq, mul_assoc]

/-- The expected cost per unit time, including the divergence and motion of the
inner weight, follows directly from the original radius-two splitting data. -/
theorem lintegral_transport_cost_le {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hδ : δ ≤ 1) (v : Target k) (hv : ‖v‖ ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (|mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
      |divergence (LeviCivita g) (field g u hθ v) x|)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤
        ENNReal.ofReal (transportConstant k hθ hθh) * (k * ENNReal.ofReal δ) := by
  let U := riemannianBallOf g p 2
  let ν := (riemannianVolumeMeasure I M g)[|U]
  let C := transportConstant k hθ hθh
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (hessianSum g u x) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_cond_mem (μ := riemannianVolumeMeasure I M g) hU.measurableSet] with x hx
      rw [← ENNReal.ofReal_mul (transportConstant_pos k hθ hθh).le]
      exact ENNReal.ofReal_le_ofReal (transport_cost_le hθ hθh g u hU hu.smooth hx
        (fun a => hu.harmonic a x hx) (fun a => (hu.gradient a x hx).trans (by linarith)) v hv)
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (hessianSum g u x) ∂ν :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_hessianSum_le hu)

end DifferentialGeometry.HorizontalLift
