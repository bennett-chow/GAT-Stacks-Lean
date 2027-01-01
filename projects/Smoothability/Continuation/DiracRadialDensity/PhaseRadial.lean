import Continuation.DiracNormalPhase.Gradient
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! The original phase gradient is radial in the same exponential parameterization. -/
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

/-- Exponential coordinates carry the same phase gradient to the radial parameter vector. -/
theorem mgradient_normalPhase_eq_mfderiv {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (Φ : OpenPartialHomeomorph E M)
    (L : E ≃L[ℝ] TangentSpace I p)
    (hU : ∀ v ∈ Φ.source, L v ∈ U)
    (hΦ : ∀ v ∈ Φ.source, Φ v = riemannianExp I M p (L v))
    {v : E} (hv : v ∈ Φ.source) :
    mgradient I (normalPhase p U) (Φ v) = mfderiv 𝓘(ℝ, E) I Φ v v := by
  have heq : (Φ : E → M) =ᶠ[𝓝 v] riemannianExp I M p ∘ (L : E → TangentSpace I p) :=
    Filter.eventually_of_mem (Φ.open_source.mem_nhds hv) fun w hw => hΦ w hw
  have hL : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p)
      (L : E → TangentSpace I p) v L.toContinuousLinearMap :=
    (hasMFDerivAt_iff_hasFDerivAt (E := E) (E' := TangentSpace I p)).2
      L.toContinuousLinearMap.hasFDerivAt
  have hExp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p) (L v) :=
    (contMDiffAt_riemannianExp (h.subset_expDomain (hU v hv))).mdifferentiableAt
      (by simp)
  have hD := (hExp.hasMFDerivAt.comp v hL).congr_of_eventuallyEq_abuse heq
  rw [hD.mfderiv]
  change mgradient I (normalPhase p U) (Φ v) =
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (L v) (L v)
  rw [hΦ v hv, mgradient_normalPhase_riemannianExp h (hU v hv)]

end Smoothability
