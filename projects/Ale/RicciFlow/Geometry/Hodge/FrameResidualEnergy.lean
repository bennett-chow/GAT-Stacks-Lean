/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionEstimate
import RicciFlow.Geometry.Hodge.FrameProjectedResidual
/-!
# Actual projected residual energy and its parallel multiplier

Stationarity against the correction itself lowers the actual projected Hodge
energy. Applied to the genuine metric coframe and summed over its outputs,
this bounds the residual pair by torsion fluctuation alone. The exact Euler
multiplier is an actual parallel one-form; Green's identity, Hilbert
Cauchy--Schwarz and the proved ordinary energy estimate for parallel forms
bound its squared L2 norm by dimensional torsion squared times residual energy.
No scalar gap, coercivity, or regularity estimate is assumed here. This is an
L2 estimate; higher-integrability and pointwise bounds remain separate.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

variable [I.Boundaryless]
/-- Orthogonality to the actual correction lowers the projected coframe energy. -/
theorem projectedEnergy_le_of_stationary_difference
    (omega α : DifferentialForm I M 1)
    (hα : l2Pairing g 2
      (frameMeanComplement g X hframe horth 2 (exteriorDerivative (omega + α)))
      (frameMeanComplement g X hframe horth 2 (exteriorDerivative α)) +
      l2Pairing g 0 (codifferential g (omega + α)) (codifferential g α) = 0) :
    l2Pairing g 2
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative (omega + α)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative (omega + α))) +
      l2Pairing g 0 (codifferential g (omega + α)) (codifferential g (omega + α)) ≤
    l2Pairing g 2
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative omega))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative omega)) +
      l2Pairing g 0 (codifferential g omega) (codifferential g omega) := by
  let r := frameMeanComplement g X hframe horth 2 (exteriorDerivative omega)
  let a := frameMeanComplement g X hframe horth 2 (exteriorDerivative α)
  let s := codifferential g omega
  let b := codifferential g α
  have hd : frameMeanComplement g X hframe horth 2
      (exteriorDerivative (omega + α)) = r + a := by
    rw [exteriorDerivative_add, map_add]
  have hc : codifferential g (omega + α) = s + b :=
    (codifferentialLinear g 0).map_add omega α
  rw [hd, hc] at hα ⊢
  simp only [map_add, LinearMap.add_apply] at hα ⊢
  have hs₁ := l2Pairing_symm g r a
  have hs₂ := l2Pairing_symm g s b
  have hn₁ := l2Pairing_self_nonneg g a
  have hn₂ := l2Pairing_self_nonneg g b
  change _ ≤ l2Pairing g 2 r r + l2Pairing g 0 s s
  linarith

/-- The actual finite residual family has preliminary energy controlled only by fluctuation. -/
theorem sum_coframeResidual_energy_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0) :
    ∑ a, (l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))) ≤
      (1 + 2 * (Fintype.card ι : ℝ) ^ 2) * frameTorsionFluctuationEnergy g X hframe horth := by
  have h (a : ι) := projectedEnergy_le_of_stationary_difference g X hframe horth
    (coefficientRepresenter g X 1 (fun _ => a)) (α a).val (hα a (α a))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  simp only [Finset.sum_add_distrib] at hs ⊢
  have ht := sum_codifferential_coframe_l2_le_fluctuation g X hframe horth
  refine hs.trans ?_
  change frameTorsionFluctuationEnergy g X hframe horth + _ ≤ _
  have hsum := add_le_add (le_refl (frameTorsionFluctuationEnergy g X hframe horth)) ht
  refine hsum.trans_eq ?_
  dsimp only [frameTorsionFluctuationEnergy]
  ring

/-- The actual parallel Euler multiplier is torsion-small relative to residual L2 energy. -/
theorem projectedHodge_l2_le_torsion
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (η : DifferentialForm I M 1)
    (hη : ∀ β : smoothMeanZeroFrameForms g X hframe horth 1,
      l2Pairing g 2 (frameMeanComplement g X hframe horth 2 (exteriorDerivative η))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0 (codifferential g η) (codifferential g β.val) = 0) :
    let R := frameMeanComplement g X hframe horth 2 (exteriorDerivative η)
    let s := codifferential g η
    let p := codifferential g R + exteriorDerivative s
    l2Pairing g 1 p p ≤ 9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
      (l2Pairing g 2 R R + l2Pairing g 0 s s) := by
  intro R s p
  let u : WithLp 2 (FormL2 g 2 × FormL2 g 0) :=
    WithLp.toLp 2 (toFormL2 g 2 R, toFormL2 g 0 s)
  let v : WithLp 2 (FormL2 g 2 × FormL2 g 0) :=
    WithLp.toLp 2 (toFormL2 g 2 (exteriorDerivative p), toFormL2 g 0 (codifferential g p))
  have hpair : ⟪u, v⟫_ℝ = l2Pairing g 1 p p := by
    rw [WithLp.prod_inner_apply]
    change ⟪toFormL2 g 2 R, toFormL2 g 2 (exteriorDerivative p)⟫_ℝ +
      ⟪toFormL2 g 0 s, toFormL2 g 0 (codifferential g p)⟫_ℝ = _
    rw [toFormL2_inner, toFormL2_inner]
    have hd := l2Pairing_adjoint_pair g 1 p R
    change l2Pairing g 2 (exteriorDerivative p) R = l2Pairing g 1 p (codifferential g R) at hd
    have hs := l2Pairing_adjoint_pair g 0 s p
    change l2Pairing g 1 (exteriorDerivative s) p = l2Pairing g 0 s (codifferential g p) at hs
    rw [l2Pairing_symm g R, hd, l2Pairing_symm g p (codifferential g R), ← hs,
      ← LinearMap.add_apply, ← map_add]
  have hu : ⟪u, u⟫_ℝ = l2Pairing g 2 R R + l2Pairing g 0 s s := by
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (toFormL2_inner g R R) (toFormL2_inner g s s)
  have hp : ∀ x, D.alternating 1 p x = 0 := by
    have he := projectedHodge_eq_meanProjection g X hframe horth η hη
    change p = frameMeanProjection g X hframe horth 1 (toFormL2 g 1 p) at he
    intro x
    rw [he]
    exact alternating_frameMeanProjection_eq_zero g X hframe horth D hD _ x
  have hv : ⟪v, v⟫_ℝ ≤
      9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) *
        t ^ 2 * l2Pairing g 1 p p := by
    rw [WithLp.prod_inner_apply]
    change ⟪toFormL2 g 2 (exteriorDerivative p), toFormL2 g 2 (exteriorDerivative p)⟫_ℝ +
      ⟪toFormL2 g 0 (codifferential g p), toFormL2 g 0 (codifferential g p)⟫_ℝ ≤ _
    rw [toFormL2_inner, toFormL2_inner]
    have h := ordinaryEnergy_le_of_parallel g X hframe horth D hD ht hT p hp
    convert h using 1
    ring
  have he : 0 ≤ l2Pairing g 2 R R + l2Pairing g 0 s s :=
    add_nonneg (l2Pairing_self_nonneg g R) (l2Pairing_self_nonneg g s)
  have hc := real_inner_mul_inner_self_le u v
  rw [hpair, hu] at hc
  have hmul := mul_le_mul_of_nonneg_left hv he
  have hmain : (l2Pairing g 1 p p) ^ 2 ≤
      (9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
        (l2Pairing g 2 R R + l2Pairing g 0 s s)) * l2Pairing g 1 p p := by
    calc
      _ ≤ (l2Pairing g 2 R R + l2Pairing g 0 s s) * ⟪v, v⟫_ℝ := by
        simpa only [pow_two] using hc
      _ ≤ _ := hmul.trans_eq (by ring)
  by_cases hz : l2Pairing g 1 p p = 0
  · rw [hz]
    positivity
  · have hp0 : 0 < l2Pairing g 1 p p :=
      lt_of_le_of_ne (l2Pairing_self_nonneg g p) (Ne.symm hz)
    exact (mul_le_mul_iff_of_pos_right hp0).mp (by
      simpa only [pow_two] using hmain)

end DifferentialGeometry.Geometry.Hodge.Frame
