/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionForms
/-!
# Actual smooth projected residual equations

A smooth projected stationary one-form has genuine forcing equal to its
actual finite-mode projection: delta Q2 d eta + d delta eta = Pi1 of that
same form. The parallel multiplier is retained. This follows directly from
Green's identity and testing by the actual smooth mean-zero complement;
no elliptic regularity, scalar-gap or coercivity assumption is needed.

The actual projected residual and scalar codifferential have coefficient mean
zero. For coframe correction the ordinary identity dR=dB-dc follows from d²=0,
where c is the actual Pi2 d alpha. These are the smooth producers needed by
the subsequent residual energy and coercivity estimates.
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

/-- The actual smooth complement has coefficient mean zero. -/
theorem frameMeanComplement_mem_smoothMeanZero {k : ℕ} (α : DifferentialForm I M k) :
    frameMeanComplement g X hframe horth k α ∈ smoothMeanZeroFrameForms g X hframe horth k := by
  change coefficientIntegralsL2 g X hframe horth k
    (FrameH1.value g X k (toFrameH1 g X k (frameMeanComplement g X hframe horth k α))) = 0
  rw [FrameH1.value_toFrameH1, toFormL2_frameMeanComplement]
  change coefficientIntegralsL2 g X hframe horth k
    (toFormL2 g k α - frameMeanProjectionL2 g X hframe horth k (toFormL2 g k α)) = 0
  rw [map_sub, coefficientIntegralsL2_frameMeanProjectionL2, sub_self]

private theorem pairing_complement {k : ℕ} (α β : DifferentialForm I M k) :
    l2Pairing g k (frameMeanComplement g X hframe horth k α) β =
      l2Pairing g k (frameMeanComplement g X hframe horth k α)
        (frameMeanComplement g X hframe horth k β) := by
  rw [← toFormL2_inner, ← toFormL2_inner, toFormL2_frameMeanComplement,
    toFormL2_frameMeanComplement]
  let K := constantFrameFormsL2 g X hframe horth k
  let a := toFormL2 g k α
  let b := toFormL2 g k β
  change ⟪a - K.starProjection a, b⟫_ℝ = ⟪a - K.starProjection a, b - K.starProjection b⟫_ℝ
  have hz : ⟪a - K.starProjection a, K.starProjection b⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (K.sub_starProjection_mem_orthogonal a)
      (K.starProjection b) (K.starProjection_apply_mem b)
  rw [inner_sub_right, hz, sub_zero]


variable [I.Boundaryless]
/-- Smooth projected stationarity produces the actual finite parallel forcing term. -/
theorem projectedHodge_eq_meanProjection (η : DifferentialForm I M 1)
    (hη : ∀ β : smoothMeanZeroFrameForms g X hframe horth 1,
      l2Pairing g 2 (frameMeanComplement g X hframe horth 2 (exteriorDerivative η))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0 (codifferential g η) (codifferential g β.val) = 0) :
    codifferential g (frameMeanComplement g X hframe horth 2 (exteriorDerivative η)) +
        exteriorDerivative (codifferential g η) =
      frameMeanProjection g X hframe horth 1 (toFormL2 g 1
        (codifferential g (frameMeanComplement g X hframe horth 2 (exteriorDerivative η)) +
          exteriorDerivative (codifferential g η))) := by
  let R := frameMeanComplement g X hframe horth 2 (exteriorDerivative η)
  let s := codifferential g η
  let F := codifferential g R + exteriorDerivative s
  have hw (β : smoothMeanZeroFrameForms g X hframe horth 1) : l2Pairing g 1 F β.val = 0 := by
    have hd := l2Pairing_adjoint_pair g 1 β.val R
    change l2Pairing g 2 (exteriorDerivative β.val) R =
      l2Pairing g 1 β.val (codifferential g R) at hd
    have hs := l2Pairing_adjoint_pair g 0 s β.val
    change l2Pairing g 1 (exteriorDerivative s) β.val =
      l2Pairing g 0 s (codifferential g β.val) at hs
    change l2Pairing g 1 (codifferential g R + exteriorDerivative s) β.val = 0
    rw [map_add, LinearMap.add_apply, l2Pairing_symm g (codifferential g R), ← hd,
      l2Pairing_symm g (exteriorDerivative β.val), hs]
    rw [pairing_complement g X hframe horth]
    with_reducible exact hη β
  have hz : frameMeanComplement g X hframe horth 1 F = 0 := by
    apply (l2Pairing_self_eq_zero_iff g _).mp
    rw [← pairing_complement g X hframe horth, l2Pairing_symm]
    exact hw ⟨_, frameMeanComplement_mem_smoothMeanZero g X hframe horth F⟩
  change F = frameMeanProjection g X hframe horth 1 (toFormL2 g 1 F)
  exact sub_eq_zero.mp hz

/-- The actual scalar codifferential of a smooth one-form has coefficient mean zero. -/
theorem codifferential_one_mem_smoothMeanZero (η : DifferentialForm I M 1) :
    codifferential g η ∈ smoothMeanZeroFrameForms g X hframe horth 0 := by
  let one : DifferentialForm I M 0 := zeroFormLinearEquiv.symm (ContMDiffMap.const 1)
  have hd : exteriorDerivative one = 0 := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = fun _ : Fin 1 => v 0 := by ext j; fin_cases j; rfl
    change exteriorDerivative (ofFunction (IM := I) (fun _ : M => (1 : ℝ)) contMDiff_const) x v = 0
    have h := exteriorDerivative_ofFunction_apply (IM := I)
      (fun _ : M => (1 : ℝ)) contMDiff_const x (v 0)
    rw [mvfderiv_const] at h
    rw [hv]
    exact h
  have h := l2Pairing_adjoint_pair g 0 one η
  change l2Pairing g 1 (exteriorDerivative one) η = l2Pairing g 0 one (codifferential g η) at h
  rw [hd, map_zero, LinearMap.zero_apply] at h
  apply (mem_smoothMeanZeroFrameForms_iff g X hframe horth _).mpr
  intro v
  calc
    integralSmooth g (formCoefficient X (codifferential g η) v) =
        l2Pairing g 0 one (codifferential g η) := by
      rw [l2Pairing_apply]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [normalizedMetric_inner_zero]
        change codifferential g η x (fun j => X (v j) x) = 1 * codifferential g η x 0
        rw [one_mul]
        congr 1
        exact Subsingleton.elim _ _
    _ = 0 := h.symm

/-- The actual ordinary residual derivative contains d of fluctuation and the finite correction. -/
theorem coframeResidual_exteriorDerivative (a : ι) (α : DifferentialForm I M 1) :
    exteriorDerivative (frameMeanComplement g X hframe horth 2
      (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α))) =
      exteriorDerivative (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) -
        exteriorDerivative (frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (exteriorDerivative α))) := by
  have he : frameMeanComplement g X hframe horth 2
      (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α)) =
      frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) + exteriorDerivative α -
        frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α)) := by
    rw [exteriorDerivative_add, map_add]
    change frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) +
      (exteriorDerivative α - frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (exteriorDerivative α))) = _
    abel
  rw [he]
  change (exteriorDerivativeLinearMap (IM := I) 2) (_ + _ - _) = _
  rw [map_sub, map_add]
  change exteriorDerivative (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) +
    exteriorDerivative (exteriorDerivative α) - _ = _
  rw [exteriorDerivative_sq, add_zero]
  rfl

end DifferentialGeometry.Geometry.Hodge.Frame
