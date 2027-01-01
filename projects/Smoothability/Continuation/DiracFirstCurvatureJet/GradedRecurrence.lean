import Continuation.DiracFirstCurvatureJet.QuadraticRecurrence
import Continuation.DiracQuadraticJet.GradedJet

/-! The first Euler recurrence with the actual chirality-weighted quadratic source. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "EndS" => S →L[ℂ] S
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A matrix Euler recurrence with a vanishing connection one-form and its full
quadratic graded source determines the graded lower and mixed second jets. -/
theorem chirality_trace_first_euler_recurrence_jet
    {ι : Type*} [Fintype ι] {A : V → W →L[ℝ] EndS} {Z : ι → V → W}
    {C T : V → EndS} (hA : ContDiffAt ℝ 2 A 0)
    (hZ : ∀ i, ContDiffAt ℝ 2 (Z i) 0) (hC : ContDiffAt ℝ 3 C 0) (hzero : A 0 = 0)
    (hrec : (fun x => fderiv ℝ C x x + C x) =ᶠ[𝓝 0] T)
    (hsource : ∀ᶠ x in 𝓝 0,
      Matrix.trace (chirality * LinearMap.toMatrix' (T x).toLinearMap) =
        ∑ i : ι, Matrix.trace (chirality * LinearMap.toMatrix'
          ((A x (Z i x)).comp (A x (Z i x))).toLinearMap)) :
    let φ := fun x => Matrix.trace (chirality * LinearMap.toMatrix' (C x).toLinearMap)
    let τ := fun L : EndS => Matrix.trace (chirality * LinearMap.toMatrix' L.toLinearMap)
    φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fderiv ℝ φ) 0 Y X = (1 / 3 : ℝ) •
        ∑ i : ι, (τ ((fderiv ℝ A 0 X (Z i 0)).comp (fderiv ℝ A 0 Y (Z i 0))) +
          τ ((fderiv ℝ A 0 Y (Z i 0)).comp (fderiv ℝ A 0 X (Z i 0)))) := by
  let Γ : EndS := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ₀ : EndS →L[ℂ] ℂ :=
    (TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)
  let ℓ : EndS →L[ℝ] ℂ := ℓ₀.restrictScalars ℝ
  let K : EndS →L[ℂ] EndS →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ EndS EndS ℂ ℓ₀).comp (ContinuousLinearMap.compL ℂ S S S)
  let B : EndS →L[ℝ] EndS →L[ℝ] ℂ :=
    ((ContinuousLinearMap.restrictScalarsL ℂ EndS ℂ ℝ ℂ).comp K).restrictScalars ℝ
  have hℓ (L : EndS) :
      ℓ L = Matrix.trace (chirality * LinearMap.toMatrix' L.toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp L.toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' L.toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  have hB (L N : EndS) : B L N = ℓ (L.comp N) := rfl
  have hφ : ContDiffAt ℝ 3 (fun x => ℓ (C x)) 0 := ℓ.contDiff.contDiffAt.comp 0 hC
  have heq : (fun x => fderiv ℝ (fun y => ℓ (C y)) x x + ℓ (C x)) =ᶠ[𝓝 0]
      fun x => ∑ i : ι, B (A x (Z i x)) (A x (Z i x)) := by
    filter_upwards [hrec, hsource,
      (hC.of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)).eventually (by norm_num)] with x hr hs hc
    have hd : fderiv ℝ (fun y => ℓ (C y)) x = ℓ.comp (fderiv ℝ C x) :=
      (ℓ.hasFDerivAt.comp x (hc.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [hd]
    change ℓ (fderiv ℝ C x x) + ℓ (C x) = _
    rw [← map_add, hr]
    simpa only [hB, hℓ] using hs
  simpa only [hB, hℓ] using
    B.first_euler_recurrence_quadratic_oneForm_jet hA hZ hφ hzero heq

end Smoothability.PositiveCliffordQuaternionic
