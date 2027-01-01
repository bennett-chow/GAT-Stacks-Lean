import Continuation.DiracNormalGeometry.FramedExponential
import Continuation.DiracNormalGeometry.ProductSlice

/-! Genuine fixed-base normal-coordinate maps for the original metric and original coframes. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Actual framed exponential slices have one common positive radius and neighborhood,
with smooth inverses, exact domains, center normalization and a closed-ball margin. -/
theorem exists_framed_exponential_slices :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      (∀ x, (x, x) ∈ U) ∧ ∀ a x : M, x ∈ c.cover a →
      ∃ ψ : OpenPartialHomeomorph E4 M,
        ψ.source = Metric.ball 0 (8 * ρ) ∧
        ψ.target = {y | (x, y) ∈ U} ∧
        (∀ v, ψ v = TauCeti.Manifold.riemannianExp I M x
          (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v)) ∧
        ContMDiffOn 𝓘(ℝ, E4) I ∞ ψ ψ.source ∧
        ContMDiffOn I 𝓘(ℝ, E4) ∞ ψ.symm ψ.target ∧
        ψ 0 = x ∧ ψ.symm x = 0 ∧
        Metric.closedBall 0 (4 * ρ) ⊆ ψ.source ∧
        ∀ v ∈ ψ.source,
          ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v ∈
            TauCeti.Manifold.expDomain I M x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, hdiag, hcharts⟩ := exists_framed_diagonalExponential_charts c
  refine ⟨ρ, hρ, U, hdiag, ?_⟩
  intro a x hx
  obtain ⟨χ, hs, ht, hf, hsm, hsmInv, hmargin, -, hzero, hdom⟩ := hcharts a
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 := fun p _ => congrArg Prod.fst (hf p)
  let ψ := χ.slice hb x
  have hsource : ψ.source = Metric.ball 0 (8 * ρ) := by
    ext v
    change (x, v) ∈ χ.source ↔ _
    rw [hs]
    exact and_iff_right hx
  have htarget : ψ.target = {y | (x, y) ∈ U} := by
    ext y
    change (x, y) ∈ χ.target ↔ _
    rw [ht]
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    exact and_iff_left hx
  have hformula (v : E4) : ψ v = TauCeti.Manifold.riemannianExp I M x
      (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v) :=
    congrArg Prod.snd (hf (x, v))
  refine ⟨ψ, hsource, htarget, hformula, χ.contMDiffOn_slice hb hsm x,
    χ.contMDiffOn_slice_symm hb hsmInv x, ?_, ?_, ?_, ?_⟩
  · rw [hformula, map_zero, TauCeti.Manifold.riemannianExp_zero]
  · exact congrArg Prod.snd (hzero x hx).2
  · intro v hv
    exact hmargin ⟨hx, hv⟩
  · intro v hv
    exact hdom (x, v) hv

end Smoothability.SpinSpinCCompatibility
