/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import RicciFlow.MeasureTheory.Integral.AbsoluteFromSquare
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Smooth harmonic splitting in the CJN convention

Definition 4.10 uses absolute Gram error and the sum of all coordinate Hessian
energies. The joint gradient norm is interpreted as the operator norm of the
differential, expressed without choosing a tangent-space norm. This convention
admits the Euclidean identity in every rank; a Hilbert–Schmidt gradient norm
would not. Maps are represented by ambient functions, with every condition
restricted to the original ball. The limit-space definition is separate.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Operator Geometry.Connection
  Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth part of Definition 4.10, with operator norm for the joint
differential and Hilbert–Schmidt norm for the full Hessian. -/
structure IsHarmonicSplittingOnBall (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (p : M) (r ε : ℝ) : Prop where
  radius_pos : 0 < r
  tolerance_pos : 0 < ε
  mass_ne_zero : riemannianVolumeMeasure I M g (riemannianBallOf g p r) ≠ 0
  mass_ne_top : riemannianVolumeMeasure I M g (riemannianBallOf g p r) ≠ ⊤
  smooth : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g p r)
  harmonic : ∀ a x, x ∈ riemannianBallOf g p r → laplacian (LeviCivita g) g (u a) x = 0
  gram : ∀ a b, (∫⁻ x, ENNReal.ofReal |g.inner x (gradFun g (u a) x)
      (gradFun g (u b) x) - if a = b then 1 else 0|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) < ENNReal.ofReal ε
  differential : ∀ x ∈ riemannianBallOf g p r, ∀ w : TangentSpace I x,
    ‖toLp 2 (fun a => mvfderiv I (u a) x w)‖ ≤ (1 + ε) * Real.sqrt (g.inner x w w)
  hessian : ENNReal.ofReal (r ^ 2) *
    (∫⁻ x, ∑ a, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x))
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) < ENNReal.ofReal (ε ^ 2)

/-- Increasing the tolerance preserves the same map and ball. -/
theorem IsHarmonicSplittingOnBall.mono
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p r δ) (hδε : δ ≤ ε) :
    IsHarmonicSplittingOnBall g u p r ε := by
  have hε := h.tolerance_pos.trans_le hδε
  refine ⟨h.radius_pos, hε, h.mass_ne_zero, h.mass_ne_top, h.smooth, h.harmonic,
    fun a b => (h.gram a b).trans_le (ENNReal.ofReal_le_ofReal hδε), ?_, ?_⟩
  · intro x hx w
    exact (h.differential x hx w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · exact h.hessian.trans_le
      (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ h.tolerance_pos.le hε.le).2 hδε))

/-- Component squared errors, a joint operator estimate, and a total energy
budget imply the CJN splitting conditions. The rank dependence is explicit. -/
theorem harmonicSplitting_of_component [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r η ε : ℝ}
    (h : IsComponentSplittingOnBall g u p r η) (hηε : η ≤ ε)
    (henergy : (k : ℝ) * η ^ 2 < ε ^ 2)
    (hop : ∀ x ∈ riemannianBallOf g p r, ∀ w : TangentSpace I x,
      ‖toLp 2 (fun a => mvfderiv I (u a) x w)‖ ≤ (1 + ε) * Real.sqrt (g.inner x w w)) :
    IsHarmonicSplittingOnBall g u p r ε := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    h.mass_ne_zero h.mass_ne_top
  refine ⟨h.radius_pos, h.tolerance_pos.trans_le hηε, h.mass_ne_zero, h.mass_ne_top,
    h.smooth, h.harmonic, ?_, hop, ?_⟩
  · intro a b
    exact (lintegral_ofReal_abs_lt_of_sq_lt ν _ h.tolerance_pos (h.gram a b)).trans_le
      (ENNReal.ofReal_le_ofReal hηε)
  · have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
    have hm (a : Fin k) : AEMeasurable
        (fun x => ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x))) ν := by
      have hc : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) U := by
        intro x hx
        exact (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU
          (h.smooth a) hx).continuousWithinAt
      exact (hc.aemeasurable hU.measurableSet).ennreal_ofReal.smul_measure _
    change ENNReal.ofReal (r ^ 2) * (∫⁻ x, ∑ a : Fin k,
      ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x)) ∂ν) < _
    rw [lintegral_finsetSum' _ (fun a _ => hm a), Finset.mul_sum]
    calc
      _ ≤ ∑ _a : Fin k, ENNReal.ofReal (η ^ 2) :=
        Finset.sum_le_sum (fun a _ => (h.hessian a).le)
      _ = ENNReal.ofReal ((k : ℝ) * η ^ 2) := by simp [ENNReal.ofReal_mul]
      _ < ENNReal.ofReal (ε ^ 2) := (ENNReal.ofReal_lt_ofReal_iff
        (sq_pos_of_pos (h.tolerance_pos.trans_le hηε))).mpr henergy

end CheegerJiangNaber
