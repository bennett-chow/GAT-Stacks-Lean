import Continuation.DiracNormalPhase.Gradient
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! The same normal-phase gradient differentiates a pullback in its radial direction. -/

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Smoothability

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For any continuous linear parameterization of the original tangent space, the
directional derivative along the original phase gradient is the radial derivative of
the pullback. The target may be any real normed vector space. -/
theorem mvfderiv_mgradient_normalPhase_eq_fderiv
    {x : M} {U : Set (TangentSpace I x)} (hn : IsNormalDomain I M x U)
    (L : P →L[ℝ] TangentSpace I x) {v : P} (hv : L v ∈ U)
    {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (riemannianExp I M x (L v))) :
    mvfderiv I f (riemannianExp I M x (L v))
        (mgradient I (normalPhase x U) (riemannianExp I M x (L v))) =
      fderiv ℝ (fun w => f (riemannianExp I M x (L w))) v v := by
  have hL : HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, TangentSpace I x)
      (L : P → TangentSpace I x) v L :=
    (hasMFDerivAt_iff_hasFDerivAt (E := P) (E' := TangentSpace I x)).2 L.hasFDerivAt
  have hExp : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I
      (riemannianExp I M x) (L v) :=
    (contMDiffAt_riemannianExp (hn.subset_expDomain hv)).mdifferentiableAt (by simp)
  have hPhi := hExp.hasMFDerivAt.comp v hL
  have hc := mvfderiv_comp_apply v hf hPhi.mdifferentiableAt
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm v)
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hPhi.mfderiv] at hc
  rw [mgradient_normalPhase_riemannianExp hn hv]
  exact hc.symm

end Smoothability
