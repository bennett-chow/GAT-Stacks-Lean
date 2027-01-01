/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalFrameInverse
import RicciFlow.Topology.PartialHomeomorph.ClosedFiberTube

/-!
# Smaller actual normal tubes have a zero collar at the outer boundary

The proof constructs a smooth orthonormal frame near the base point, retains
the actual exponential-graph inverse, and applies compactness to a smaller
closed fiber disk. It never differentiates distance outside the normal image.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)]

/-- A point outside the actual common normal domain has a neighborhood whose
points inside that domain all have distance larger than any smaller radius.
The time and both points vary in this neighborhood. -/
theorem eventually_lt_normal_distance_of_notMem_target
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {V : Set (ℝ × M)} (hV : IsOpen V)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) V)
    {r c : ℝ} (hr : 0 < r) (hcr : c < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    {q : ℝ × (M × M)} (hq : q ∉ Φ.target) (hqV : (q.1, q.2.1) ∈ V) :
    ∀ᶠ z in 𝓝 q, z ∈ Φ.target → c < (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨A, hA, hqA, hAV, e, he, horth⟩ :=
    exists_contMDiffOn_metric_family_orthonormal_frame
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯)
      (fun p => g p.1) hV hg (q.1, q.2.1) hqV
  obtain ⟨Ψ, hS, hT, _, _, hinv, _⟩ :=
    exists_joint_normal_frame_diffeomorph_with_distance
      b g hA hAV (hg.mono hAV) e he horth r hr Φ hsrc hF htgt hd
  have hsub : Ψ.target ⊆ Φ.target := by
    rw [hT, htgt]
    exact fun _ h => ⟨hAV h.1, h.2⟩
  let baseMap : ℝ × (M × M) → ℝ × M := fun z => (z.1, z.2.1)
  have hπ : Continuous baseMap := continuous_fst.prodMk continuous_snd.fst
  have havoid := Ψ.toOpenPartialHomeomorph.eventually_lt_norm_symm_of_notMem_target
    baseMap hπ hA hS (fun z hz => (hinv z hz).1) hcr (fun h => hq (hsub h)) hqA
  have hbase : ∀ᶠ z in 𝓝 q, baseMap z ∈ A := hπ.continuousAt.eventually (hA.mem_nhds hqA)
  filter_upwards [havoid, hbase] with z hz hzA
  intro hzT
  have hz' : z ∈ Ψ.target := by
    rw [hT]
    rw [htgt] at hzT
    exact ⟨hzA, hzT.2⟩
  have h := hz hz'
  change c < ‖(Ψ.invFun z).2‖ at h
  rwa [(hinv z hz').2] at h

end DifferentialGeometry.Geometry.Riemannian.Exponential
