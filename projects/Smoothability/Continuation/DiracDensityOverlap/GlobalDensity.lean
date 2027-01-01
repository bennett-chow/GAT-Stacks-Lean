import Continuation.DiracDensityOverlap.FramedOverlap

/-! One positive smooth normalized density for the retained original normal charts. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The same supplied normal charts define a positive jointly smooth scalar density on
their common diagonal neighborhood. It equals the original normalized density in every
retained frame chart, and its diagonal value is one. -/
theorem exists_normalized_normal_density :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ →
    ∀ (U : TopologicalSpace.Opens (M × M))
      (χ : M → OpenPartialHomeomorph (M × E4) (M × M)),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) →
      (∀ a p, χ a p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      (∀ q ∈ U, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∃ J : M × M → ℝ,
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J U ∧
        (∀ q ∈ U, 0 < J q) ∧
        (∀ x, (x, x) ∈ U ∧ J (x, x) = 1) ∧
        ∀ a q, q ∈ (χ a).target → J q = framedExponentialDensity c a ((χ a).symm q) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ U χ hs ht hf hχ hχi hn
  let J : M × M → ℝ := fun q => framedExponentialDensity c q.1 ((χ q.1).symm q)
  have hindex (q : M × M) (hq : q ∈ U) : q ∈ (χ q.1).target := by
    rw [ht]
    exact ⟨hq, c.mem_cover q.1, mem_univ q.2⟩
  have hU (a : M) : (χ a).target ⊆ U := by
    rw [ht]
    exact inter_subset_left
  have hlocal (a : M) (q : M × M) (hq : q ∈ (χ a).target) :
      J q = framedExponentialDensity c a ((χ a).symm q) :=
    framedExponentialDensity_eq_on_overlap c c q.1 a ρ (χ q.1) (χ a)
      (hs q.1) (hs a) (hf q.1) (hf a) (hχ q.1) (hχi q.1) (hχ a) (hχi a)
      q ⟨hindex q (hU a hq), hq⟩ (hn q (hU a hq))
  have hlocalSmooth (a : M) : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q => framedExponentialDensity c a ((χ a).symm q)) (χ a).target :=
    (contMDiffOn_framedExponentialDensity c a hρ (χ a) (hs a) (hf a) (hχ a) (hχi a)).comp
      (hχi a) (fun _ hq => (χ a).symm.map_source hq)
  refine ⟨J, ?_, ?_, ?_, hlocal⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    intro q hq
    refine ⟨(χ q.1).target, (χ q.1).open_target, hindex q hq, ?_⟩
    exact ((hlocalSmooth q.1).mono inter_subset_right).congr
      (fun r hr => hlocal q.1 r hr.2)
  · intro q hq
    exact framedExponentialDensity_pos c q.1 hρ (χ q.1) (hs q.1) (hf q.1)
      (hχ q.1) (hχi q.1) ((χ q.1).symm.map_source (hindex q hq))
  · intro x
    have hsource : (x, (0 : E4)) ∈ (χ x).source := by
      rw [hs]
      exact ⟨c.mem_cover x, Metric.mem_ball_self (by positivity)⟩
    have hcenter : χ x (x, 0) = (x, x) := by
      rw [hf, map_zero, riemannianExp_zero]
    have htarget : (x, x) ∈ (χ x).target := hcenter ▸ (χ x).map_source hsource
    have hinverse : (χ x).symm (x, x) = (x, 0) := by
      rw [← hcenter]
      exact (χ x).left_inv hsource
    refine ⟨hU x htarget, ?_⟩
    change framedExponentialDensity c x ((χ x).symm (x, x)) = 1
    rw [hinverse]
    exact framedExponentialDensity_center c x hρ (χ x) (hs x) (hf x)
      (hχ x) (hχi x) (c.mem_cover x)

end Smoothability.SpinSpinCCompatibility
