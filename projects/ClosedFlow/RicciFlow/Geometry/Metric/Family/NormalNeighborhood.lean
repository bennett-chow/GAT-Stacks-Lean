/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ExponentialTube
import RicciFlow.Geometry.Exponential.MetricBall

/-!
# Uniform normal neighborhoods for a smooth metric family

A compact set of centers in an open smooth complete metric family admits one
positive normal radius and an open base collar. The actual exponential graph is
a smooth partial diffeomorphism from the full metric disk to the exact distance
ball family. Its source lies in any prescribed open zero-section neighborhood
and the true exponential domain. Radial distance equals the actual tangent norm;
the actual squared distance is jointly smooth, including along the diagonal.

All metric quantities remain explicit. The fixed background topology is shared
by the family, and no common time-dependent norm instance is assumed. Empty
compact sets and empty manifolds are permitted under the stated ambient model.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
/-- Smooth squared distance follows by evaluating the actual metric on the
smooth inverse vector. No differentiability of the distance function is assumed. -/
private theorem contMDiffOn_distance_sq_of_normal_neighborhood
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hJ : ∀ q ∈ Φ.source, q.1 ∈ J)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
      Φ.target := by
  let Q := fun q : ℝ × TangentBundle I M => (g q.1).inner q.2.proj q.2.snd q.2.snd
  have hbase : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × TangentBundle I M => (q.1, q.2.proj)) :=
    contMDiff_fst.prodMk ((contMDiff_proj (TangentSpace I)).comp contMDiff_snd)
  have hmetric := hg.comp hbase.contMDiffOn (fun q hq => ⟨hJ q hq, mem_univ _⟩)
  have hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞ Q Φ.source := by
    have htotal : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × TangentBundle I M => TotalSpace.mk' ℝ
          (E := Bundle.Trivial M ℝ) q.2.proj (Q q)) Φ.source :=
      ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
        (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
        (b := fun q : ℝ × TangentBundle I M => q.2.proj)
        (ψ := fun q => (g q.1).inner q.2.proj)
        (v := fun q => q.2.snd) (w := fun q => q.2.snd)
        hmetric contMDiff_snd.contMDiffOn contMDiff_snd.contMDiffOn
    intro q hq
    have h := htotal q hq
    rw [contMDiffWithinAt_totalSpace] at h
    exact h.2
  have hcomp := hQ.comp Φ.contMDiffOn_invFun (fun q hq => Φ.map_target hq)
  apply hcomp.congr
  intro q hq
  let z := Φ.invFun q
  have hz : z ∈ Φ.source := Φ.map_target hq
  have hright : Φ.toFun z = q := Φ.right_inv hq
  have hval : (riemannianEDistOf (g (Φ.toFun z).1) (Φ.toFun z).2.1
      (Φ.toFun z).2.2).toReal ^ 2 = Q z := by
    rw [hF]
    change (riemannianEDistOf (g z.1) z.2.proj
      (expMap (g z.1) z.2.proj z.2.snd)).toReal ^ 2 = Q z
    have hnonneg : 0 ≤ (g z.1).inner z.2.proj z.2.snd z.2.snd := by
      by_cases hv : z.2.snd = 0
      · simp only [hv, map_zero]
        exact le_rfl
      · exact ((g z.1).pos z.2.proj z.2.snd hv).le
    rw [hd z hz, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
  change (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 = Q z
  simpa only [hright] using hval

/-- One actual smooth normal-neighborhood map on a common metric disk, with its
exact distance-ball target and radial minimizing distance. -/
theorem exists_expMap_uniform_normal_neighborhood
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ)
    {D : Set (ℝ × TangentBundle I M)} (hD : IsOpen D)
    (hCD : ∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ D) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
        (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞,
        Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r} ∧
        Φ.target = {q | (q.1, q.2.1) ∈ V ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} ∧
        Φ.source ⊆ D ∧
        (∀ q ∈ Φ.source, q.2.snd ∈ expDomain (g q.1) q.2.proj) ∧
        (∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
          (expMap (g q.1) q.2.proj q.2.snd) =
            ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
          Φ.target ∧
        Φ.toFun = (fun q : ℝ × TangentBundle I M =>
          (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)) := by
  obtain ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, htarget, hD', hdom, hF⟩ :=
    exists_expMap_parameter_graph_uniform_tube g hJ hcomplete hg hC hCJ hD hCD
  have hinj : ∀ b ∈ V, InjOn (expMap (g b.1) b.2) (gBall (g b.1) b.2 r) := by
    intro b hb v hv w hw heq
    have hz : (b.1, (⟨b.2, v⟩ : TangentBundle I M)) =
        (b.1, (⟨b.2, w⟩ : TangentBundle I M)) := by
      apply Φ.injOn
      · rw [hsrc]
        exact ⟨hb, hv⟩
      · rw [hsrc]
        exact ⟨hb, hw⟩
      · rw [hF]
        exact congrArg (fun y => (b.1, b.2, y)) heq
    exact TotalSpace.mk_injective b.2 (congrArg Prod.snd hz)
  have ht : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} := by
    rw [htarget]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzs := (Set.ext_iff.mp hsrc z).mp hz
      refine ⟨hzs.1, ?_⟩
      rw [← image_expMap_gBall (g z.1) (hcomplete z.1 (hVJ hzs.1).1) z.2.proj r]
      exact ⟨z.2.snd, hzs.2, rfl⟩
    · intro hq
      have hball := hq.2
      rw [← image_expMap_gBall (g q.1) (hcomplete q.1 (hVJ hq.1).1) q.2.1 r] at hball
      obtain ⟨v, hv, heq⟩ := hball
      refine ⟨(q.1, (⟨q.2.1, v⟩ : TangentBundle I M)), ?_, ?_⟩
      · rw [hsrc]
        exact ⟨hq.1, hv⟩
      · simp only [heq]
  have hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)) := by
    intro q hq
    have hqs := (Set.ext_iff.mp hsrc q).mp hq
    exact riemannianEDistOf_expMap_eq_of_injOn_gBall (g q.1)
      (hcomplete q.1 (hVJ hqs.1).1) q.2.proj (hinj (q.1, q.2.proj) hqs.1) hqs.2
  have hs := contMDiffOn_distance_sq_of_normal_neighborhood g hg Φ
    (fun q hq => (hVJ ((Set.ext_iff.mp hsrc q).mp hq).1).1) hF hd
  exact ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, ht, hD', hdom, hd, hs, hF⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential
