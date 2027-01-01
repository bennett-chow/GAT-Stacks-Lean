/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletAction
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Drift
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm

/-! # Polarized Dirichlet transfer by contracted Bianchi -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Only the first of the two functions must vanish on the boundary.
No convexity of that boundary is needed for the identity. -/
def nativeDirichletBianchiContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g →
  ∀ (ρ ψ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ),
    IsCompact (domain ρ a) → RegularLevel (E := E) ρ a →
    (∀ x, ρ x = a → ψ x = 0) →
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ a)
    let Rc := ricciBilinear g
    let R := metricScalarAt g
    let W := fun x => 2 * ricciTensor g x (gradFun g v x) (gradFun g ψ x) -
      R x * g.inner x (gradFun g v x) (gradFun g ψ x)
    let F := fun x => ψ x * (R x * ΔG g v x - 2 * tensorPair g Rc (hessFun g v) x)
    Integrable W μ ∧ Integrable F μ ∧ (∫ x, W x ∂μ) = ∫ x, F x ∂μ

open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Tensor.RicciIdentity
open private frame_orthonormal integral_divergence_boundary divergence_eq_sum from
  RicciFlow.Geometry.Operator.KahlerDirichletHessian

private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
private lemma heat_contraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    inner02 g x (metricRicciAt g x)
      (hessianSec (metricCov g) (metricCov_smooth g) v v.contMDiff x) =
      tensorPair g (ricciBilinear g) (hessFun g v) x := by
  let e := smoothOrthoFrameBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  rw [inner02_eq_coord_direct g x e _ hinv]
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ hk
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hk])]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro l _ hl
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hl])]
  simp only [identityInvMetric, diagonalInvMetric, ite_true, one_mul,
    metricRicciAt_apply_eq_ricciTensor, hessianSec_metricCov_eq_hessFun]
  rfl

omit [SigmaCompactSpace M] in
private lemma drift_action (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    tangentSectionAction (ricDriftVec g v.contMDiff) ψ x =
      ricciTensor g x (gradFun g v x) (gradFun g ψ x) -
        (1 / 2 : ℝ) * metricScalarAt g x * g.inner x (gradFun g v x) (gradFun g ψ x) := by
  rw [tangentSectionAction_eq_inner_grad_g g ψ]
  simp only [ricDriftVec_apply, map_sub, map_smul, sub_apply, smul_apply,
    ricGradVec_apply, cotangentSharp_inner_eval, ricGradForm_apply,
    tensor0S_curry_one_apply, smul_eq_mul]
  rw [← metricRicciAt_apply_eq_ricciTensor]
  rfl

private lemma zero_drift_flux (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : IsKahler g)
    (ρ ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (hc : IsCompact (domain ρ a))
    (hr : RegularLevel (E := E) ρ a) (hz : ∀ x, ρ x = a → ψ x = 0)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
    let Y := smoothSmul (ψ : M → ℝ) ψ.contMDiff X
    (∫ x in domain ρ a, divergenceG g Y x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) = 0 := by
  intro Y
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h | h
  · have hh (x : M) : divergenceG g Y x = 0 := by
      rw [← divergence_levi_eq, divergence_eq_sum]
      exact Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim
    simp only [hh, integral_zero]
  obtain ⟨B, _⟩ := boundaryContract g hg ρ a hc hr h
  rw [integral_divergence_boundary g ρ a B hc hr h Y]
  have hzero (y : Level ρ a) : Y y.val = 0 := by
    change ψ y.val • X y.val = 0
    rw [hz y.val y.property, zero_smul]
  simp only [hzero, map_zero, zero_apply, integral_zero]

/-- Integrate the contracted Bianchi drift against a distinct zero-trace field.
This is the original metric and the original regular sublevel. -/
theorem native_dirichlet_bianchi (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeDirichletBianchiContract g := by
  intro hg ρ ψ v a hc hr hz μ Rc R W F
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let X := ricDriftVec g v.contMDiff
  let P := fun x => tangentSectionAction X ψ x
  let Q := fun x => ψ x * divergenceG g X x
  have hp : Integrable P μ :=
    (tangentSectionAction_contMDiff X ψ.contMDiff).continuous.continuousOn.integrableOn_compact
      (μ := ν) hc
  have hq : Integrable Q μ :=
    (ψ.contMDiff.continuous.mul (divergence_g_contMDiff g X).continuous).continuousOn
      |>.integrableOn_compact (μ := ν) hc
  have hw : W = fun x => 2 * P x := by
    funext x
    dsimp only [P, X, W, R]
    rw [drift_action]
    ring
  have hf : F = fun x => -2 * Q x := by
    funext x
    dsimp only [Q, X, F, R, Rc]
    rw [ricDriftDiv, heat_contraction g v]
    change ψ x * (metricScalarAt g x * ΔG g v x -
      2 * tensorPair g (ricciBilinear g) (hessFun g v) x) =
        -2 * (ψ x * (tensorPair g (ricciBilinear g) (hessFun g v) x -
          1 / 2 * metricScalarAt g x * ΔG g v x))
    ring
  have hi : (∫ x, Q x + P x ∂μ) = 0 := by
    refine Eq.trans ?_ (zero_drift_flux g hg ρ ψ a hc hr hz X)
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (divergence_g_smoothSmul g ψ ψ.contMDiff X x).symm)
  rw [integral_add hq hp] at hi
  rw [hw, hf]
  refine ⟨hp.const_mul _, hq.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul]
  linarith only [hi]

end DifferentialGeometry.PDE.RicciFlow
end
