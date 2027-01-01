/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalNeighborhood

/-! # One small original metric radius inside a prescribed open core -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- A compact family of centers in an open smooth complete metric family has
one positive metric radius whose balls stay inside the prescribed open spatial
set. The proof uses genuine exponential graphs; it assumes no joint smoothness
of distance outside their normal domains. -/
theorem exists_uniform_ball_subset_open_of_compact_centers
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ)
    {U : Set M} (hU : IsOpen U) (hCU : ∀ p ∈ C, p.2 ∈ U) :
    ∃ r > 0, ∀ p ∈ C, riemannianBallOf (g p.1) p.2 r ⊆ U := by
  obtain ⟨V, _, hCV, _, r, hr, Φ, hsrc, _, _, _, _, _, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg hC hCJ
      isOpen_univ (fun _ _ => mem_univ _)
  let W : Set (ℝ × (M × M)) := {q | q.2.2 ∈ U}
  have hW : IsOpen W := hU.preimage continuous_snd.snd
  let D := Φ.source ∩ Φ ⁻¹' W
  have hD : IsOpen D := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hW
  have hCD : ∀ p ∈ C, (p.1, (⟨p.2, (0 : E)⟩ : TangentBundle I M)) ∈ D := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hsrc]
      refine ⟨hCV hp, ?_⟩
      change Real.sqrt ((g p.1).inner p.2 0 0) < r
      simpa only [map_zero, Real.sqrt_zero] using hr
    · change (Φ.toFun (p.1, (⟨p.2, (0 : E)⟩ : TangentBundle I M))).2.2 ∈ U
      rw [hF]
      change expMap (g p.1) p.2 (0 : TangentSpace I p.2) ∈ U
      rw [expMap_zero]
      exact hCU p hp
  obtain ⟨V', _, hCV', _, r', hr', Ψ, _, htgt', hD', _, _, _, hF'⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg hC hCJ hD hCD
  refine ⟨r', hr', ?_⟩
  intro p hp y hy
  have htarget : (p.1, p.2, y) ∈ Ψ.target := by
    rw [htgt']
    exact ⟨hCV' hp, hy⟩
  have hz := hD' (Ψ.map_target htarget)
  have hsame : Φ.toFun (Ψ.invFun (p.1, p.2, y)) = Ψ.toFun (Ψ.invFun (p.1, p.2, y)) := by
    rw [hF, hF']
  have hmem := hz.2
  change (Φ.toFun (Ψ.invFun (p.1, p.2, y))).2.2 ∈ U at hmem
  rw [hsame] at hmem
  have he : (Ψ.toFun (Ψ.invFun (p.1, p.2, y))).2.2 = y :=
    congrArg (fun q : ℝ × (M × M) => q.2.2) (Ψ.right_inv htarget)
  exact he ▸ hmem

end RicciFlow.Geometry.Metric.Family
