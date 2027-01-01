/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportDensity

/-! # Uniform support powers for smooth tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


/-- The homogeneous estimate is only needed for small positive masses. -/
def nativeSupportSmall (g : SmoothRiemannianMetric II M) (γ a C : ℝ) : Prop :=
  let ν := riemannianVolumeMeasure II M g
  ∀ (V : Set M) (z : M → ℝ), IsOpen V → ContMDiff II 𝓘(ℝ, ℝ) ∞ z →
    HasCompactSupport z → tsupport z ⊆ V → ν.real V ∈ Ioc (0 : ℝ) a →
    (∫ x, z x ^ 2 ∂ν) ≤ C * ν.real V ^ γ * ∫ x, normGradSqFun g z x ∂ν

/-- The inhomogeneous estimate includes null and large sets. -/
def nativeSupportAll (g : SmoothRiemannianMetric II M) (σ D : ℝ) : Prop :=
  let ν := riemannianVolumeMeasure II M g
  ∀ (V : Set M) (z : M → ℝ), IsOpen V → ContMDiff II 𝓘(ℝ, ℝ) ∞ z →
    HasCompactSupport z → tsupport z ⊆ V → ν V ≠ ⊤ →
    (∫ x, z x ^ 2 ∂ν) ≤ D * ν.real V ^ σ *
      ((∫ x, normGradSqFun g z x ∂ν) + ∫ x, z x ^ 2 ∂ν)

/-- Uniform loss for every metric, before choosing the tests. -/
def nativeSupportAllContract (g : SmoothRiemannianMetric II M) : Prop :=
  ∀ γ a C σ : ℝ, 0 < a → 0 < C → 0 < σ → σ ≤ γ →
    nativeSupportSmall g γ a C → nativeSupportAll g σ (max C ((min 1 a) ^ (-σ)))

/-- Enlarge the support estimate to finite mass by adding the zeroth
order energy. Null open sets cause no division by their mass. -/
theorem native_support_all (g : SmoothRiemannianMetric II M) :
    nativeSupportAllContract g := by
  intro γ a C σ ha hC hσ hσγ hsmall
  unfold nativeSupportAll
  intro ν V z hV hz hc hs hfin
  have hb : 0 ≤ ν.real V := measureReal_nonneg
  have hE : 0 ≤ ∫ x, normGradSqFun g z x ∂ν :=
    integral_nonneg (normGradSqFun_nonneg g z)
  have hX : 0 ≤ ∫ x, z x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  rcases hb.eq_or_lt with h | h
  · have hv := (measureReal_eq_zero_iff hfin).mp h.symm
    have hzero : (∫ x, z x ^ 2 ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_iff.mpr (show ν {x | ¬ x ∉ V} = 0 by simpa using hv)] with x hx
      simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
    rw [hzero]
    positivity
  let d := min 1 a
  let D := max C (d ^ (-σ))
  have hd : 0 < d := lt_min zero_lt_one ha
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  rcases le_total (ν.real V) d with hle | hle
  · apply (hsmall V z hV hz hc hs ⟨h, hle.trans (min_le_right _ _)⟩).trans
    exact mul_le_mul (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge h (hle.trans (min_le_left _ _)) hσγ)
      (by positivity) hD.le) (le_add_of_nonneg_right hX) hE (by positivity)
  · have he : 1 ≤ D * ν.real V ^ σ := by
      have he' : d ^ (-σ) * d ^ σ = 1 := by
        rw [← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero]
      exact he'.symm.le.trans (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow hd.le hle hσ.le) (by positivity) hD.le)
    exact (le_add_of_nonneg_left hE).trans (le_mul_of_one_le_left (add_nonneg hE hX) he)

end DifferentialGeometry.PDE.RicciFlow
end
