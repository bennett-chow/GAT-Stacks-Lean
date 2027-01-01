import Continuation.DiracNormalPhase.Gradient

/-! Unrestricted radial derivatives and velocities for the same normal-domain phase. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Smoothability
open TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The phase's radial derivative is unrestricted at every parameter inside the original domain. -/
theorem hasDerivAt_normalPhase_radial {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (v : TangentSpace I p) {t : ℝ} (ht : t • v ∈ U) :
    HasDerivAt (fun r : ℝ => normalPhase p U (riemannianExp I M p (r • v)))
      (t * ‖v‖ ^ 2) t := by
  have hc : ContinuousAt (fun r : ℝ => r • v) t := continuousAt_id.smul continuousAt_const
  have heq : (fun r : ℝ => (1 / 2 : ℝ) * r ^ 2 * ‖v‖ ^ 2) =ᶠ[𝓝 t]
      (fun r : ℝ => normalPhase p U (riemannianExp I M p (r • v))) := by
    filter_upwards [hc.preimage_mem_nhds (h.isOpen.mem_nhds ht)] with r hr
    rw [normalPhase_riemannianExp h hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd := ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ) |>.mul_const (‖v‖ ^ 2)
  convert hd.congr_of_eventuallyEq heq.symm using 1
  simp only [id_eq]
  ring

variable [I.Boundaryless] [T2Space M]

/-- The gradient equals the radial velocity scaled by the same parameter, including at zero. -/
theorem mgradient_normalPhase_radial {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (v : TangentSpace I p) {t : ℝ} (ht : t • v ∈ U) :
    mgradient I (normalPhase p U) (riemannianExp I M p (t • v)) =
      t • curveVelocity I (fun r : ℝ => riemannianExp I M p (r • v)) t := by
  rw [mgradient_normalPhase_riemannianExp h ht,
    curveVelocity_riemannianExp_smul (h.subset_expDomain ht)]
  exact (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)).map_smul t v

end Smoothability
