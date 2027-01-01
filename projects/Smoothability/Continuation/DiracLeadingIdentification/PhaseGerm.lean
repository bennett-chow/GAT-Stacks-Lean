import Continuation.DiracLeadingIdentification.LocalLaplacian
import Continuation.DiracNormalPhase.Gradient

/-! The original normal-phase germ and its transport weight. -/
noncomputable section
open Bundle Filter Set TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- Different original normal domains at the same center define the same phase germ. -/
theorem normalPhase_eventuallyEq {p : M} {U V : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (hV : IsNormalDomain I M p V) :
    normalPhase (I := I) p U =ᶠ[𝓝 p] normalPhase (I := I) p V := by
  have hlog : Tendsto (riemannianLog I M p U) (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt, hU.riemannianLog_self] using
      (hU.mdifferentiableAt_riemannianLog hU.self_mem_image).continuousAt
  filter_upwards [hU.isOpen_image.mem_nhds hU.self_mem_image,
    hlog.eventually (hV.isOpen.mem_nhds hV.zero_mem)] with q hq hqV
  have hv := hV.riemannianLog_riemannianExp hqV
  rw [hU.riemannianExp_riemannianLog hq] at hv
  simp only [normalPhase, hv]

/-- The actual normal-phase gradient vanishes at its center. -/
theorem mgradient_normalPhase_self {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) : mgradient I (normalPhase p U) p = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_mgradient_normalPhase_sq hU hU.self_mem_image, normalPhase_self hU, mul_zero]

omit [I.Boundaryless] in
/-- The scalar weight in the original Gaussian transport equation is smooth on the
same genuine normal neighborhood, for any constant dimension parameter. -/
theorem contMDiffOn_normalPhase_transport_weight {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (d : ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun q => (laplaceBeltrami I (normalPhase p U) q - d) / 2)
      (riemannianExp I M p '' U) :=
  ((contMDiffOn_laplaceBeltrami hU.isOpen_image (contMDiffOn_normalPhase hU)).sub
    contMDiffOn_const).div_const 2

/-- The original phase gradient and Laplacian have the same germs for different
normal domains at one center. -/
theorem normalPhase_derivatives_eventuallyEq {p : M} {U V : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (hV : IsNormalDomain I M p V) :
    (∀ᶠ q in 𝓝 p, mgradient I (normalPhase p U) q = mgradient I (normalPhase p V) q) ∧
      laplaceBeltrami I (normalPhase p U) =ᶠ[𝓝 p] laplaceBeltrami I (normalPhase p V) := by
  have hphase := normalPhase_eventuallyEq hU hV
  have hsm := contMDiffOn_mgradient hU.isOpen_image (contMDiffOn_normalPhase hU)
  constructor
  · filter_upwards [hphase.eventuallyEq_nhds] with q hq
    exact mgradient_congr_of_eventuallyEq hq
  · filter_upwards [hphase.eventuallyEq_nhds, hU.isOpen_image.mem_nhds hU.self_mem_image]
      with q hq hqU
    exact laplaceBeltrami_congr_of_eventuallyEq
      ((hsm.contMDiffAt (hU.isOpen_image.mem_nhds hqU)).mdifferentiableAt (by simp)) hq

end Smoothability
