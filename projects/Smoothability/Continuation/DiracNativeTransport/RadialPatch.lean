import Continuation.DiracNativeTransport.ParameterPatch
import Continuation.DiracNativeTransport.FramedRadial

/-! # Original endpoint patches for the retained radial family

A prescribed open set of normed parameters yields an open patch in the original
pair of endpoints. Its parameter map is smooth, and its curves are literally the
original logarithmic radial curves on the same normal domain.
-/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The same normal chart turns a prescribed local parameter neighborhood into an
open neighborhood of the diagonal point with smooth inverse parameters. The resulting
curve agrees with the intrinsic logarithmic radial curve at every real time. -/
theorem exists_framed_radial_parameter_patch :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (a x₀ : M), x₀ ∈ c.cover a →
    ∀ χ : OpenPartialHomeomorph (M × E4) (M × M),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      (∀ p ∈ χ.target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ))) →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      let κ := extChartAt I x₀
      ∀ {Ω : Set (E4 × E4)}, IsOpen Ω → (κ x₀, 0) ∈ Ω →
      let ξ : M × M → E4 × E4 := fun q => (κ q.1, (χ.symm q).2)
      let γ : (E4 × E4) → ℝ → M := fun p t =>
        TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
          (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
      ∃ N : Set (M × M), IsOpen N ∧ (x₀, x₀) ∈ N ∧ N ⊆ χ.target ∧
        (∀ q ∈ N, q.1 ∈ κ.source ∧ ξ q ∈ Ω) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, E4 × E4) ∞ ξ N ∧
        ∀ q ∈ N, γ (ξ q) = fun t : ℝ =>
          TauCeti.Manifold.riemannianExp I M q.1
            (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ a x₀ hx₀ χ hs hf hb hn hχ Ω hΩ hxΩ
  let κ := extChartAt I x₀
  have hx : (x₀, (0 : E4)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  have hcenter : χ (x₀, 0) = (x₀, x₀) := by
    rw [hf, map_zero, TauCeti.Manifold.riemannianExp_zero]
  obtain ⟨N, hN, hxN, hNs, hparam, hsm⟩ :=
    χ.exists_extChart_parameter_patch hχ x₀ hx hΩ hxΩ
  have hparam' (q : M × M) (hq : q ∈ N) :
      q.1 ∈ κ.source ∧ (κ q.1, (χ.symm q).2) ∈ Ω := by
    have h := hparam q hq
    rw [hb q (hNs hq)] at h
    exact h
  refine ⟨N, hN, hcenter ▸ hxN, hNs, hparam', ?_, ?_⟩
  · apply hsm.congr
    intro q hq
    rw [hb q (hNs hq)]
  · intro q hq
    change (fun t : ℝ => TauCeti.Manifold.riemannianExp I M (κ.symm (κ q.1))
      (((metricCoframe c a (κ.symm (κ q.1))).toContinuousLinearEquiv s.metric).symm
        (t • (χ.symm q).2))) = _
    rw [κ.left_inv (hparam' q hq).1]
    exact framed_radial_eq_log_radial c a ρ χ hs hf hb q (hNs hq) (hn q (hNs hq))

end Smoothability.SpinSpinCCompatibility
