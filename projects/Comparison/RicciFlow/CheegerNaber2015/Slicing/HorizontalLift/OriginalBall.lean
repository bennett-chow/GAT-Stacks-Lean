/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Averages
import RicciFlow.CheegerNaber2015.Slicing.ImageVolume

/-! Euclidean-valued velocity and unnormalized reference-ball transport budgets. -/

noncomputable section

open Bundle Manifold Set MeasureTheory ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Smooth scalar coordinates assemble to a smooth map into the Euclidean target. -/
theorem contMDiffOn_euclideanTuple {k : ℕ} {u : Fin k → M → ℝ} {U : Set M}
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, Target k) ∞ (euclideanTuple u) U :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.contDiff
    |>.contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.mpr hu)

/-- The full Euclidean-valued differential translates by the prescribed
vector wherever the good weight is nonzero. -/
theorem mvfderiv_euclideanTuple_field_of_weight_ne_zero (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (v : Target k) {x : M} (hx : x ∈ U) (hq : goodWeight g u hθ x ≠ 0) :
    mvfderiv I (euclideanTuple u) x (field g u hθ v x) = v := by
  have hd := ((contMDiffOn_euclideanTuple hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  apply PiLp.ext
  intro a
  let L := (EuclideanSpace.proj a : Target k →L[ℝ] ℝ)
  have he := DFunLike.congr_fun (L.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv (field g u hθ v x)
  exact he.symm.trans (mfderiv_field_coord_of_weight_ne_zero g u hθ hθ1 v hq a)

theorem goodWeight_mem_Icc (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : goodWeight g u hθ x ∈ Icc 0 1 :=
  ⟨(weight k hθ).nonneg, (weight k hθ).le_one⟩

theorem one_sub_goodWeight_le (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : M) : 1 - goodWeight g u hθ x ≤
      deficitConstant k hθ * ∑ a, ∑ b, (gram g u x a b - identity k a b) ^ 2 :=
  (exists_one_sub_weight_le_sq_errors k hθ).choose_spec.2 _

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem setLIntegral_le_of_cond_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : Set X} (hU : μ U ≠ 0) (hU' : μ U ≠ ⊤) {f : X → ℝ≥0∞} {A : ℝ≥0∞}
    (h : (∫⁻ x, f x ∂μ[|U]) ≤ A) : (∫⁻ x in U, f x ∂μ) ≤ A * μ U := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure] at h
  calc
    _ = ((μ U)⁻¹ * ∫⁻ x in U, f x ∂μ) * μ U := by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hU hU', one_mul]
    _ ≤ _ := mul_le_mul' h le_rfl

/-- The original ball bounds the unnormalized losses for each target direction.
The constants are fixed before choosing the manifold, metric, ball and map. -/
theorem reference_ball_transport_budgets {g : SmoothRiemannianMetric I M} {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ : ℝ} (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hδ : δ ≤ 1) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g p 2
    (∫⁻ x in U, ENNReal.ofReal (1 - goodWeight g u hθ x) ∂μ) ≤
      ENNReal.ofReal (deficitConstant k hθ) * (k ^ 2 * ENNReal.ofReal (δ ^ 2)) * μ U ∧
    ∀ v : Target k, ‖v‖ ≤ 1 →
      (∫⁻ x in U, ENNReal.ofReal (|mvfderiv I (goodWeight g u hθ) x (field g u hθ v x)| +
        |divergence (LeviCivita g) (field g u hθ v) x|) ∂μ) ≤
        ENNReal.ofReal (transportConstant k hθ hθh) * (k * ENNReal.ofReal δ) * μ U := by
  exact ⟨setLIntegral_le_of_cond_le _ hu.mass_ne_zero hu.mass_ne_top
    (lintegral_goodWeight_deficit_le hθ hu), fun v hv =>
    setLIntegral_le_of_cond_le _ hu.mass_ne_zero hu.mass_ne_top
      (lintegral_transport_cost_le hθ hθh hu hδ v hv)⟩

end DifferentialGeometry.HorizontalLift
