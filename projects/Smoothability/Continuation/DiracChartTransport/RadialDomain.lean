import Continuation.DiracChartTransport.ScalingChartDomain
import Continuation.DiracNormalGeometry.FramedExponential
import Smoothability.Topology.TangentSpinConnectionChart

/-! # A chart-contained restriction of the same original radial family

The chosen normal chart, radius and moving coframe are supplied unchanged. A local
parameter restriction makes the actual radial curve stay in an original spinor chart.
-/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The same framed exponential has a smooth local radial family in genuine coordinate
parameters, contained in an original spinor chart for a closed interval surrounding 0 and 1.
No new exponential map, radius, coframe or normal chart is selected. -/
theorem exists_framed_radial_spinor_chart_domain :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (a x₀ : M), x₀ ∈ c.cover a →
    ∀ χ : OpenPartialHomeomorph (M × E4) (M × M),
    χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
    (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
    let κ := extChartAt I x₀
    let γ : (E4 × E4) → ℝ → M := fun p t =>
      TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
        (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
    ∃ Ω : Set (E4 × E4), IsOpen Ω ∧ (κ x₀, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ c.cover a ∧
        p.2 ∈ Metric.ball 0 (8 * ρ)) ∧
      (∀ p, γ p 0 = κ.symm p.1) ∧
      ContMDiffOn 𝓘(ℝ, (E4 × E4) × ℝ) I ∞ (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
      ∀ p ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 2,
        (κ.symm p.1, t • p.2) ∈ χ.source ∧
        γ p t ∈ s.smoothFrameLiftCover.cover x₀ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ a x₀ hx₀ χ hs hf hχ
  let κ := extChartAt I x₀
  let γ : (E4 × E4) → ℝ → M := fun p t =>
    TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
      (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
  have hx : (x₀, (0 : E4)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx₀, Metric.mem_ball_self (by positivity)⟩
  have hcenter : χ (x₀, 0) = (x₀, x₀) := by
    rw [hf, map_zero, TauCeti.Manifold.riemannianExp_zero]
  have hC : χ (x₀, 0) ∈ (univ : Set M) ×ˢ (s.smoothFrameLiftCover.cover x₀ : Set M) := by
    rw [hcenter]
    exact ⟨mem_univ _, s.smoothFrameLiftCover.mem_cover x₀⟩
  obtain ⟨Ω, hΩ, hxΩ, hbase, hfamily, hrange⟩ :=
    χ.exists_contMDiffOn_scaling_chart_domain hχ x₀ hx
      (isOpen_univ.prod (s.smoothFrameLiftCover.cover x₀).isOpen) hC (-1) 2
  have hformula (p : E4 × E4) (t : ℝ) :
      (χ (κ.symm p.1, t • p.2)).2 = γ p t :=
    congrArg Prod.snd (hf (κ.symm p.1, t • p.2))
  refine ⟨Ω, hΩ, hxΩ, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := (hbase p hp).2
    rw [hs] at h
    exact ⟨(hbase p hp).1, h.1, h.2⟩
  · intro p
    simp only [zero_smul, map_zero, TauCeti.Manifold.riemannianExp_zero]
  · have hg : ContMDiffOn 𝓘(ℝ, (E4 × E4) × ℝ) I ∞
        (fun q => (χ (κ.symm q.1.1, q.2 • q.1.2)).2) (Ω ×ˢ Ioo (-1 : ℝ) 2) :=
      fun q hq => (hfamily q hq).snd
    exact hg.congr (fun q _ => (hformula q.1 q.2).symm)
  · intro p hp t ht
    have h := hrange p hp t ht
    refine ⟨h.1, ?_⟩
    change γ p t ∈ s.smoothFrameLiftCover.cover x₀
    rw [← hformula p t]
    exact h.2.2

end Smoothability.SpinSpinCCompatibility
