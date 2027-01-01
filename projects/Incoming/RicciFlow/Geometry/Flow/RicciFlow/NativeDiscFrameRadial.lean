/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRadialProfile

/-! # Tangential trace of a radial function on a complex piece -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Scalar Green identity in an ambient chart with the
induced Euclidean trace. The test g has ambient support in
the interior. The frame need only be measurably selected. -/
def nativeDiscFrameGreen {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (c : ℝ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧ 0 < c ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (2 * j) ≤ μ.real (Metric.ball y t)) ∧
    let T := fun (f : N → ℝ) z => ∑ i, 2 * nativeDiscLevi f z (v z i)
    ∀ w g : N → ℝ, (∀ z ∈ K, ContDiffAt ℝ ∞ w z) →
      ContDiff ℝ ∞ g → tsupport g ⊆ interior K →
      (∫ z, w z * T g z ∂μ) = ∫ z, g z * T w z ∂μ

/-- The trace uses twice the native Levi form per complex
unit vector. The projected gradient bound is independent
of the chosen tangent plane. -/
def nativeDiscFrameRadialContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    {j : ℕ} (v : Fin j → N) (y z : N), Orthonormal ℂ v →
    let q := fun b => dist b y ^ 2
    let p := 4 * ∑ i, ‖inner ℂ (v i) (z - y)‖ ^ 2
    p ∈ Icc 0 (4 * q z) ∧
    ∀ F : ℝ → ℝ, ContDiffAt ℝ ∞ F (q z) →
      ContDiffAt ℝ ∞ (F ∘ q) z ∧
      (∑ i, 2 * nativeDiscLevi (F ∘ q) z (v i)) =
        4 * j * deriv F (q z) + p * deriv (deriv F) (q z)

private lemma radius_square_first {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (y z v : N) :
    fderiv ℝ (fun b => dist b y ^ 2) z v = 2 * (inner ℂ (z - y) v).re := by
  let : InnerProductSpace ℝ N := InnerProductSpace.rclikeToReal ℂ N
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).norm_sq.fderiv
  simp only [dist_eq_norm]
  simpa [real_inner_eq_re_inner ℂ, two_mul] using! congrArg (fun l => l v) hd

private lemma radius_diagonal {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (F : ℝ → ℝ) (y z v : N) (hf : ContDiffAt ℝ ∞ F (dist z y ^ 2)) :
    let q := fun b => dist b y ^ 2
    fderiv ℝ (fderiv ℝ (F ∘ q)) z v v =
      deriv (deriv F) (q z) * (2 * (inner ℂ (z - y) v).re) ^ 2 +
        deriv F (q z) * (2 * ‖v‖ ^ 2) := by
  intro q
  let : InnerProductSpace ℝ N := InnerProductSpace.rclikeToReal ℂ N
  have hq : ContDiff ℝ ∞ q := by
    simp only [q, dist_eq_norm]
    exact (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hs : ContDiffAt ℝ ∞ (F ∘ q) z := hf.comp z hq.contDiffAt
  have he : (fun b => fderiv ℝ (F ∘ q) b v) =ᶠ[𝓝 z]
      fun b => deriv F (q b) * (2 * inner ℝ (b - y) v) := by
    have hloc : ∀ᶠ b in 𝓝 (q z), ContDiffAt ℝ 1 F b :=
      (hf.of_le (m := 1) (by simp)).eventually (by simp)
    filter_upwards [(hq.continuous.tendsto z).eventually hloc] with b hb
    rw [(hb.differentiableAt_one.hasDerivAt.comp_hasFDerivAt b
      (hq.differentiable (by simp) b).hasFDerivAt).fderiv]
    change deriv F (q b) * fderiv ℝ q b v = _
    rw [show fderiv ℝ q b v = _ from radius_square_first y b v]
    rfl
  have hv := hasFDerivAt_const (𝕜 := ℝ) v z
  have h₁ := (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₂ : ContDiffAt ℝ 1 (deriv F) (q z) := hf.derivWithin (by simp)
  have ha := h₂.differentiableAt_one.hasDerivAt.comp_hasFDerivAt z
    (hq.differentiable (by simp) z).hasFDerivAt
  have hb := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).inner ℝ hv).const_mul (2 : ℝ)
  have hx := congrArg (fun l => l v)
    ((h₁.hasFDerivAt.clm_apply hv).fderiv.symm.trans (he.fderiv_eq.trans (ha.mul hb).fderiv))
  have hqv : fderiv ℝ q z v = 2 * (inner ℂ (z - y) v).re := radius_square_first y z v
  simp [fderivInnerCLM_apply, hqv, Function.comp_def] at hx
  refine hx.trans ?_
  have hi : inner ℝ (z - y) v = (inner ℂ (z - y) v).re := rfl
  rw [hi]
  simp only [inner_sub_left, Complex.sub_re]
  ring

private lemma unit_pair {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (F : ℝ → ℝ) (y z v : N) (hv : ‖v‖ = 1) (hf : ContDiffAt ℝ ∞ F (dist z y ^ 2)) :
    let q := fun b => dist b y ^ 2
    2 * nativeDiscLevi (F ∘ q) z v = 4 * deriv F (q z) +
      4 * ‖inner ℂ v (z - y)‖ ^ 2 * deriv (deriv F) (q z) := by
  intro q
  unfold nativeDiscLevi
  dsimp only
  rw [radius_diagonal F y z v hf, radius_diagonal F y z (Complex.I • v) hf,
    norm_smul, Complex.norm_I, hv, inner_smul_right, Complex.I_mul_re,
    ← inner_conj_symm (z - y) v, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  unfold q
  ring

/-- The tangential Hessian uses the real and rotated
directions. Their first derivative squares recover exactly
four times the Hermitian projection square. -/
theorem native_disc_frame_radial : nativeDiscFrameRadialContract := by
  intro N _ _ j v y z hv q p
  refine ⟨⟨by unfold p; positivity, ?_⟩, ?_⟩
  · unfold p q
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hv.sum_inner_products_le (z - y)) (by norm_num)
  intro F hF
  refine ⟨hF.comp z ?_, ?_⟩
  · let : InnerProductSpace ℝ N := InnerProductSpace.rclikeToReal ℂ N
    simp only [q, dist_eq_norm]
    exact (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have he (i) : 2 * nativeDiscLevi (F ∘ q) z (v i) =
      4 * deriv F (q z) + 4 * ‖inner ℂ (v i) (z - y)‖ ^ 2 * deriv (deriv F) (q z) :=
    unit_pair F y z (v i) (hv.norm_eq_one i) hF
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
