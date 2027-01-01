/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanProjection
import RicciFlow.Geometry.Hodge.FrameCoercivity
/-!
# Torsion bounds for the actual finite-mode projection

The ordinary d/delta energy of a D-parallel form is controlled by the actual
torsion. Green's identity and orthogonal projection then bound Pi d by a
zeroth-order multiple of the L2 norm, on smooth forms and on the actual H1
completion. This supplies the projected-energy coercivity perturbation.
The sharper bound by the nonparallel torsion fluctuation is a separate result.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

variable [I.Boundaryless]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

include hframe horth hD ht hT
/-- The actual ordinary differential of a parallel smooth form is controlled by torsion. -/
theorem ordinaryEnergy_le_of_parallel {k : ℕ} (α : DifferentialForm I M (k + 1))
    (hα : ∀ x, D.alternating (k + 1) α x = 0) :
    l2Pairing g (k + 2) (exteriorDerivative α) (exteriorDerivative α) +
      l2Pairing g k (codifferential g α) (codifferential g α) ≤
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * l2Pairing g (k + 1) α α := by
  have hz : formDerivativeEnergy g X α = 0 := by
    rw [formDerivativeEnergy_eq_integral g D X hframe horth hD]
    simp only [hα, _root_.zero_apply, map_zero, Finset.sum_const_zero,
      MeasureTheory.integral_zero]
  simpa only [hz, mul_zero, zero_add] using
    ordinaryEnergy_le_formDerivativeEnergy g D X hframe horth hD ht hT α

/-- Projection of an actual exterior derivative is a zeroth-order torsion-small operator. -/
theorem frameMeanProjectionL2_exteriorDerivative_norm_sq_le {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖frameMeanProjectionL2 g X hframe horth (k + 1)
      (toFormL2 g (k + 1) (exteriorDerivative α))‖^2 ≤
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * ‖toFormL2 g k α‖^2 := by
  let K := constantFrameFormsL2 g X hframe horth (k + 1)
  let z := frameMeanProjection g X hframe horth (k + 1)
    (toFormL2 g (k + 1) (exteriorDerivative α))
  let q : ℝ := 9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
    (Fintype.card ι : ℝ)^6)
  have hz : toFormL2 g (k + 1) z = K.starProjection
      (toFormL2 g (k + 1) (exteriorDerivative α)) := toFormL2_frameMeanProjection ..
  have hp := ordinaryEnergy_le_of_parallel g X hframe horth D hD ht hT z
    (alternating_frameMeanProjection_eq_zero g X hframe horth D hD _)
  have hdelta : ‖toFormL2 g k (codifferential g z)‖^2 ≤
      q * t^2 * ‖toFormL2 g (k + 1) z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      toFormL2_inner, toFormL2_inner]
    have hn := l2Pairing_self_nonneg g (exteriorDerivative z)
    dsimp only [q]
    linarith
  have hzz : K.starProjection (toFormL2 g (k + 1) z) = toFormL2 g (k + 1) z :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hz]; exact K.starProjection_apply_mem _)
  have he : ‖toFormL2 g (k + 1) z‖^2 =
      ⟪toFormL2 g k α, toFormL2 g k (codifferential g z)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hz,
      Submodule.inner_starProjection_left_eq_right]
    rw [← hz, hzz, toFormL2_inner, toFormL2_inner]
    exact l2Pairing_adjoint_pair g k α z
  have hab : ‖toFormL2 g (k + 1) z‖^2 ≤
      ‖toFormL2 g k α‖ * ‖toFormL2 g k (codifferential g z)‖ := by
    rw [he]
    exact real_inner_le_norm _ _
  have hs := mul_self_le_mul_self (by positivity) hab
  have hd := mul_le_mul_of_nonneg_left hdelta (sq_nonneg ‖toFormL2 g k α‖)
  have hmain : (‖toFormL2 g (k + 1) z‖^2)^2 ≤
      (q * t^2 * ‖toFormL2 g k α‖^2) * ‖toFormL2 g (k + 1) z‖^2 := by
    nlinarith
  have hresult : ‖toFormL2 g (k + 1) z‖^2 ≤ q * t^2 * ‖toFormL2 g k α‖^2 := by
    by_cases hz0 : ‖toFormL2 g (k + 1) z‖ = 0
    · rw [hz0, zero_pow (by decide)]
      dsimp only [q]
      positivity
    · have hpos : 0 < ‖toFormL2 g (k + 1) z‖^2 := sq_pos_of_ne_zero hz0
      exact (mul_le_mul_iff_of_pos_right hpos).mp (by nlinarith [hmain])
  simpa only [hz, K, q, frameMeanProjectionL2] using hresult

/-- The projection bound passes to the actual completed exterior derivative. -/
theorem FrameH1.meanProjection_d_norm_sq_le {k : ℕ} (u : FrameH1 g X k) :
    ‖frameMeanProjectionL2 g X hframe horth (k + 1)
      (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u))‖^2 ≤
      (9 * (k + 1 : ℝ)^2 * ((2 * k + 3) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * ‖value g X k u‖^2 := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, value_toFrameH1]
  exact frameMeanProjectionL2_exteriorDerivative_norm_sq_le g X hframe horth D hD ht hT α

end DifferentialGeometry.Geometry.Hodge.Frame
