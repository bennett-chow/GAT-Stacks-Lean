/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoercivity
import RicciFlow.Geometry.Hodge.FrameMeanZeroDensity
import RicciFlow.Geometry.Hodge.CodifferentialComplex
/-!
# Coercivity for the actual two-form/scalar residual pair

The proved mean-zero Gaffney estimate applies separately to an actual two-form
and an actual scalar. Exact/coexact orthogonality identifies the sum of the
codifferential and scalar-gradient energies with their actual combined forcing.
This gives a joint covariant H1 estimate from dR and delta R + ds. Mean zero is
membership in the actual coefficient kernel; no unrelated graph domain or
coercivity estimate is supplied as an assumption.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

include D hD ht hT in
/-- Actual mixed degree-two/scalar residual coercivity; exact and coexact terms are orthogonal. -/
theorem residual_norm_sq_le
    (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f ^ 2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f) ^ 2)
    (hsmall : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 +
      (Fintype.card ι : ℝ) ^ 6) * t ^ 2 * P ≤ 1 / 2)
    (R : smoothMeanZeroFrameForms g X hframe horth 2)
    (s : smoothMeanZeroFrameForms g X hframe horth 0) :
    ‖toFrameH1 g X 2 R.val‖ ^ 2 + ‖toFrameH1 g X 0 s.val‖ ^ 2 ≤
      8 * (P + 1) * (l2Pairing g 3 (exteriorDerivative R.val) (exteriorDerivative R.val) +
        l2Pairing g 1 (codifferential g R.val + exteriorDerivative s.val)
          (codifferential g R.val + exteriorDerivative s.val)) := by
  have hR := meanZeroFrameH1_norm_sq_le_ordinary g D X hframe horth hD ht hT
    P b hP0 hP (k := 2) (by convert hsmall using 1; norm_num)
    (toMeanZeroFrameH1 g X hframe horth 2 R)
  have hs := meanZeroFrameH1_norm_sq_le_ordinary g D X hframe horth hD ht hT
    P b hP0 hP (k := 0) (by norm_num)
    (toMeanZeroFrameH1 g X hframe horth 0 s)
  change ‖toFrameH1 g X 2 R.val‖ ^ 2 ≤ _ at hR
  change ‖toFrameH1 g X 0 s.val‖ ^ 2 ≤ _ at hs
  rw [toMeanZeroFrameH1_coe, FrameH1.hodgeDifferential_smooth_norm_sq] at hR hs
  simp only [codifferentialInDegree, LinearMap.zero_apply, map_zero, add_zero] at hs
  have he := l2Pairing_add_exteriorDerivative_codifferential_self g s.val R.val
  rw [add_comm (exteriorDerivative s.val)] at he
  change l2Pairing g 1 (codifferential g R.val + exteriorDerivative s.val)
      (codifferential g R.val + exteriorDerivative s.val) = _ at he
  rw [he]
  change ‖toFrameH1 g X 2 R.val‖ ^ 2 ≤ 8 * (P + 1) *
    (l2Pairing g 3 (exteriorDerivative R.val) (exteriorDerivative R.val) +
      l2Pairing g 1 (codifferential g R.val) (codifferential g R.val)) at hR
  linarith
end DifferentialGeometry.Geometry.Hodge.Frame
