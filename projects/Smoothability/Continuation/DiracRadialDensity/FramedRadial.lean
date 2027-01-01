import Continuation.DiracRadialDensity.NormalizedDivergence
import Continuation.DiracRadialDensity.PhaseRadial
import Continuation.DiracNormalDensity.ActualDensity

/-! The actual framed density satisfies the radial equation of the same original phase. -/
noncomputable section
open Bundle Set IndexTheory.Index DifferentialGeometry.Integral.Measure TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The fixed original coframe, exponential, phase and normalized density obey one radial law,
including the center. The supplied joint chart is the one used to derive its slice inverse. -/
theorem fderiv_framedExponentialDensity_radial :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      x ∈ c.cover a →
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
      ∀ v ∈ Metric.ball 0 (8 * ρ),
        fderiv ℝ (fun w => framedExponentialDensity c a (x, w)) v v =
          (laplaceBeltrami I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (riemannianExp I M x
              (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) - 4) *
            framedExponentialDensity c a (x, v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x ρ χ hx hs hf hsm hinv hn v hv
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  let q := (metricCoframe c a x).toContinuousLinearEquiv s.metric
  have hsource : ψ.source = Metric.ball 0 (8 * ρ) := by
    ext w
    change (x, w) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have hformula : (ψ : E4 → M) = fun w => riemannianExp I M x (q.symm w) := by
    funext w
    exact congrArg Prod.snd (hf (x, w))
  have hU : ∀ w ∈ ψ.source, q.symm w ∈ Metric.ball 0 (8 * ρ) := by
    intro w hw
    rw [hsource, Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_metricCoframe_symm c a x w).trans_lt hw
  have hY (w : E4) (hw : w ∈ ψ.source) :
      mgradient I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (ψ w) =
        mfderiv 𝓘(ℝ, E4) I ψ w w :=
    mgradient_normalPhase_eq_mfderiv hn ψ q.symm hU
      (fun z _ => congrFun hformula z) hw
  have hh := s.fderiv_normalizedParamDensity_radial ψ
    ((χ.contMDiffOn_slice hb hsm x).of_le (by simp))
    ((χ.contMDiffOn_slice_symm hb hinv x).of_le (by simp))
    (mgradient I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))) hY
    (hsource.symm ▸ hv)
  change fderiv ℝ (normalizedParamDensity s.metric ψ) v v =
    (divergence I (mgradient I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))) (ψ v) -
      (Module.finrank ℝ E4 : ℝ)) * normalizedParamDensity s.metric ψ v at hh
  rw [← laplaceBeltrami_def, hformula] at hh
  simpa only [s.modelRank, Nat.cast_ofNat, framedExponentialDensity, q] using hh

end Smoothability.SpinSpinCCompatibility
