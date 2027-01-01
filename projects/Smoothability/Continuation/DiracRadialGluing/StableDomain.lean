import Continuation.DiracRadialGluing.ScalingInvariant
import Continuation.DiracNormalPhase.FramedLog

/-! # Radially stable restrictions of the same original normal chart family -/

noncomputable section

open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Every open diagonal neighborhood has a radially stable open restriction for the
same supplied original normal charts and logarithm. The radius and charts are unchanged;
the actual radial curves also satisfy the scaling identity at every real time. -/
theorem exists_radial_stable_neighborhood :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ →
    ∀ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a p, χ a p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a q, q ∈ (χ a).target → ((χ a).symm q).1 = q.1) →
      (∀ a q, q ∈ (χ a).target →
        TauCeti.Manifold.IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ {W : Set (M × M)}, IsOpen W → (∀ x : M, (x, x) ∈ W) →
      let γ : (M × M) → ℝ → M := fun q t =>
        TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
      ∃ V : Set (M × M), IsOpen V ∧ (∀ x : M, (x, x) ∈ V) ∧ V ⊆ W ∧
        ∀ q ∈ V, ∀ r ∈ Icc (0 : ℝ) 1,
          (q.1, γ q r) ∈ V ∧ ∀ t : ℝ, γ (q.1, γ q r) t = γ q (r * t) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ χ hs hf hb hn W hW hdiag
  let γ : (M × M) → ℝ → M := fun q t =>
    TauCeti.Manifold.riemannianExp I M q.1
      (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  have hcenter (a : M) : χ a (a, 0) = (a, a) := by
    rw [hf a, map_zero, TauCeti.Manifold.riemannianExp_zero]
  have hlocal (a : M) :
      ∃ Q : Set (M × E4), IsOpen Q ∧ (a, 0) ∈ Q ∧ Q ⊆ (χ a).source ∧
        MapsTo (χ a) Q W ∧ ∀ p ∈ Q, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r • p.2) ∈ Q := by
    have ha : (a, (0 : E4)) ∈ (χ a).source := by
      rw [hs a]
      exact ⟨c.mem_cover a, Metric.mem_ball_self (by positivity)⟩
    exact OpenPartialHomeomorph.exists_scaling_invariant_neighborhood
      (fun r : ℝ => smul_zero r) (χ a) a ha hW ((hcenter a).symm ▸ hdiag a)
  choose Q hQopen hQcenter hQsource hQimage hQstable using hlocal
  let V : Set (M × M) := ⋃ a, (χ a) '' Q a
  have hVopen : IsOpen V := isOpen_iUnion fun a =>
    (χ a).isOpen_image_of_subset_source (hQopen a) (hQsource a)
  have hfirst (a : M) (p : M × E4) : (χ a p).1 = p.1 :=
    congrArg Prod.fst (hf a p)
  have hchart (a : M) (p : M × E4) (hp : p ∈ (χ a).source) (t : ℝ) :
      (p.1, γ (χ a p) t) = χ a (p.1, t • p.2) := by
    have hq : χ a p ∈ (χ a).target := (χ a).map_source hp
    have hlog := riemannianLog_eq_framed_inverse c a ρ (χ a) (hs a) (hf a) (hb a)
      (χ a p) hq (hn a (χ a p) hq)
    rw [(χ a).left_inv hp, hfirst a p] at hlog
    dsimp only [γ]
    rw [hfirst a p, hlog, hf a (p.1, t • p.2), map_smul]
  refine ⟨V, hVopen, ?_, ?_, ?_⟩
  · intro x
    exact mem_iUnion_of_mem x ⟨(x, 0), hQcenter x, hcenter x⟩
  · intro q hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    obtain ⟨p, hp, rfl⟩ := ha
    exact hQimage a hp
  · intro q hq r hr
    obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    obtain ⟨p, hp, rfl⟩ := ha
    have hpr : (p.1, r • p.2) ∈ Q a := hQstable a p hp r hr
    have hrad : ((χ a p).1, γ (χ a p) r) = χ a (p.1, r • p.2) := by
      rw [hfirst a p]
      exact hchart a p (hQsource a hp) r
    refine ⟨?_, ?_⟩
    · rw [hrad]
      exact mem_iUnion_of_mem a ⟨(p.1, r • p.2), hpr, rfl⟩
    · intro t
      change γ ((χ a p).1, γ (χ a p) r) t = γ (χ a p) (r * t)
      rw [hrad]
      calc
        γ (χ a (p.1, r • p.2)) t = (χ a (p.1, t • (r • p.2))).2 :=
          congrArg Prod.snd (hchart a (p.1, r • p.2) (hQsource a hpr) t)
        _ = (χ a (p.1, (r * t) • p.2)).2 := by rw [smul_smul, mul_comm t r]
        _ = γ (χ a p) (r * t) :=
          (congrArg Prod.snd (hchart a p (hQsource a hp) (r * t))).symm

end Smoothability.SpinSpinCCompatibility
