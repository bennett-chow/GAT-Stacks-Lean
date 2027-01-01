import Continuation.DiracNormalDensity.ActualDensity
import Continuation.DiracNormalGeometry.ProductSlice
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The same framed exponential charts give normal balls for the original metric. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- An actual framed chart supplies all six normal-domain properties on its same tangent ball. -/
theorem isNormalDomain_ball_of_framed_chart :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a x : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      0 < ρ → x ∈ c.cover a →
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      (∀ p ∈ χ.source,
        ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2 ∈
          TauCeti.Manifold.expDomain I M p.1) →
      TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a x ρ χ hρ hx hs hf hsm hsmInv hdom
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  let q := (metricCoframe c a x).toContinuousLinearEquiv s.metric
  let Φ : PartialDiffeomorph 𝓘(ℝ, E4) I E4 M ∞ := {
    ψ with
    contMDiffOn_toFun := χ.contMDiffOn_slice hb hsm x
    contMDiffOn_invFun := χ.contMDiffOn_slice_symm hb hsmInv x }
  have hqsource {v : TangentSpace I x} (hv : v ∈ Metric.ball 0 (8 * ρ)) :
      q v ∈ ψ.source := by
    change (x, q v) ∈ χ.source
    rw [hs]
    refine ⟨hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖metricCoframe c a x v‖ < 8 * ρ
    rw [(metricCoframe c a x).norm_map]
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hformula (v : TangentSpace I x) : ψ (q v) =
      TauCeti.Manifold.riemannianExp I M x v := by
    have h := congrArg Prod.snd (hf (x, q v))
    change ψ (q v) = TauCeti.Manifold.riemannianExp I M x (q.symm (q v)) at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self (mul_pos (by norm_num) hρ),
    (convex_ball _ _).starConvex (Metric.mem_ball_self (mul_pos (by norm_num) hρ)),
    ?_, ?_, ?_⟩
  · intro v hv
    have hd := hdom (x, q v) (hqsource hv)
    change q.symm (q v) ∈ TauCeti.Manifold.expDomain I M x at hd
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd
  · intro v hv w hw heq
    apply q.injective
    apply ψ.injOn (hqsource hv) (hqsource hw)
    simpa only [hformula] using heq
  · intro v
    have hd := (q.toDiffeomorph.isLocalDiffeomorph v.1).comp I M
      (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E4) I ∞ (hqsource v.2))
    have heq : (Φ ∘ q) = TauCeti.Manifold.riemannianExp I M x := funext hformula
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph, heq] using hd

end Smoothability.SpinSpinCCompatibility
