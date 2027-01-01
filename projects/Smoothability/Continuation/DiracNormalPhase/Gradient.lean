import Continuation.DiracNormalPhase.Phase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The genuine Gauss lemma identifies the gradient and eikonal equation of the same phase. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Smoothability
open TauCeti.Manifold

private theorem halfNormSq_hasFDerivAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v : F) :
    HasFDerivAt (fun z : F => (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ v) v := by
  convert (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  ext w
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- The differential of the actual logarithmic phase, evaluated at an exponential point. -/
theorem mvfderiv_normalPhase_riemannianExp {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U)
    (w : TangentSpace I (riemannianExp I M p v)) :
    mvfderiv I (normalPhase p U) (riemannianExp I M p v) w =
      inner ℝ v (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
        (riemannianExp I M p v) w) := by
  change mvfderiv I ((fun z : TangentSpace I p => (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘
    riemannianLog I M p U) _ w = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (halfNormSq_hasFDerivAt _).differentiableAt
    (h.mdifferentiableAt_riemannianLog (mem_image_of_mem _ hv)),
    (halfNormSq_hasFDerivAt _).fderiv]
  simp only [mvfderiv_apply_eq_mfderiv_apply,
    h.riemannianLog_riemannianExp hv]
  rfl

/-- The phase gradient is the radial differential of the same original exponential. -/
theorem mgradient_normalPhase_riemannianExp {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U) :
    mgradient I (normalPhase p U) (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v := by
  symm
  apply eq_mgradient_iff.mpr
  intro w
  rw [mvfderiv_normalPhase_riemannianExp h hv]
  have hright := congrArg (fun L : TangentSpace I (riemannianExp I M p v) →L[ℝ]
      TangentSpace I (riemannianExp I M p v) => L w)
    (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv)
  simp only [ContinuousLinearMap.id_apply] at hright
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
    (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) w) = w at hright
  have hgauss := inner_mfderiv_riemannianExp_radial (I := I) (M := M) (p := p) (v := v)
    (h.subset_expDomain hv)
    (w := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) w)
  rwa [hright] at hgauss

/-- The half-square normalization gives the exact eikonal factor two on the normal neighborhood. -/
theorem norm_mgradient_normalPhase_sq {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    ‖mgradient I (normalPhase p U) q‖ ^ 2 = 2 * normalPhase p U q := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [mgradient_normalPhase_riemannianExp h hv,
    norm_mfderiv_riemannianExp_radial (h.subset_expDomain hv),
    normalPhase_riemannianExp h hv]
  ring

end Smoothability
