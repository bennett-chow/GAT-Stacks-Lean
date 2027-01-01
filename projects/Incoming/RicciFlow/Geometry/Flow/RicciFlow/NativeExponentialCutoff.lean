/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialMass

/-! # One square for the exponential weight and the cutoff -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- No global gradient estimate for the exponent is required. -/
def nativeExponentialCutoffContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ h w χ : C^∞⟮I, M; ℝ⟯, (∀ x, w x = Real.exp (h x)) → ∀ x, χ x ∈ Icc 0 1 →
    χ x ^ 2 * w x * ΔG g h x - 2 * w x * (normGradSqFun g χ x + |ΔG g χ x|) ≤
      ΔG g ((χ * χ) * w) x

open DifferentialGeometry.Geometry.Connection
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation
local notation "Sc" => C^∞⟮I, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma cutoff_product (g : SmoothRiemannianMetric I M) (u v : Sc) (x : M) :
    ΔG g (u * v) x = u x * ΔG g v x + v x * ΔG g u x +
      2 * g.inner x (gradFun g u x) (gradFun g v x) := by
  have hd (f : Sc) := f.contMDiff.mdifferentiable (by simp)
  have hp := laplacian_mul_at (LeviCivita g) g (x := x) (Eventually.of_forall (hd u))
    (Eventually.of_forall (hd v)) ((gradientFun_smooth g u.contMDiff).mdifferentiable (by simp) x)
    ((gradientFun_smooth g v.contMDiff).mdifferentiable (by simp) x)
  change laplacian (LeviCivita g) g (u * v : Sc) x = _ at hp
  rw [laplacian_levi_eq g (u * v).contMDiff, laplacian_levi_eq g u.contMDiff,
    laplacian_levi_eq g v.contMDiff] at hp
  exact hp

omit [T2Space M] [SigmaCompactSpace M] in
private lemma cutoff_exp (g : SmoothRiemannianMetric I M) (h w : Sc)
    (hw : ∀ x, w x = Real.exp (h x)) (x : M) :
    ΔG g w x = w x * ΔG g h x + w x * g.inner x (gradFun g h x) (gradFun g h x) ∧
    gradFun g w x = w x • gradFun g h x := by
  have he : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  have hw' : w = ⟨fun y => Real.exp (h y), he.contMDiff.comp h.contMDiff⟩ := by
    ext y
    exact hw y
  have hl := Δ_g_comp_smooth g h Real.exp he x
  have hd := gradFun_comp g (f := h) (x := x) Real.differentiableAt_exp
    (h.contMDiff.mdifferentiable (by simp) x)
  rw [Real.deriv_exp, Real.deriv_exp] at hl
  rw [Real.deriv_exp] at hd
  rw [hw x, hw']
  exact ⟨hl, hd⟩

open DifferentialGeometry.Analysis

omit [SigmaCompactSpace M] in
/-- Absorb the derivative of the exponent without estimating its norm. -/
theorem native_exponential_cutoff (g : SmoothRiemannianMetric I M) :
    nativeExponentialCutoffContract g := by
  intro h w χ hw x hx
  obtain ⟨hl, hd⟩ := cutoff_exp g h w hw x
  have hχ : gradFun g (χ * χ : Sc) x = (2 * χ x) • gradFun g χ x := by
    have he := χ.contMDiff.mdifferentiable (by simp) x
    change gradFun g (fun y => χ y * χ y) x = _
    rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g he he, two_mul, add_smul]
  have he : 0 < w x := (hw x).symm ▸ Real.exp_pos (h x)
  have hs := pointwise_quadratic g x (gradFun g h x) ((2 : ℝ) • gradFun g χ x)
    (w x) (χ x) he
  have hc : -|ΔG g χ x| ≤ χ x * ΔG g χ x := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  rw [cutoff_product, scalar_square, hl, hd, hχ, normGradSqFun_def,
    show (χ * χ : Sc) x = χ x * χ x from rfl]
  simp only [map_smul, smul_apply, smul_eq_mul,
    g.symm x (gradFun g χ x) (gradFun g h x)] at hs ⊢
  linear_combination hs + 2 * w x * hc

end DifferentialGeometry.PDE.RicciFlow
end
