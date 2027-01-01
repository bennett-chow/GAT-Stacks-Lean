/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalCoefficientTransport

/-!
# Actual coherent coefficients on a whole normal neighborhood

All local families are constructed inside the same actual normal graph and
radius. Their targets are the exact open base restrictions used by the checked
gluing theorem. No local coefficient family or cover is supplied as a hypothesis.
This produces the global transport amplitudes, without a cutoff or jet estimate.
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
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private theorem metric_ball_starConvex (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    StarConvex ℝ (0 : TangentSpace I p) (gBall g p r) := by
  intro v hv a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  change Real.sqrt (g.inner p v v) < r at hv
  change Real.sqrt (g.inner p (a • 0 + b • v) (a • 0 + b • v)) < r
  rw [smul_zero, zero_add, sqrt_gInner_smul_self g p hb v]
  exact (mul_le_mul_of_nonneg_right hb1 (Real.sqrt_nonneg _)).trans_lt
    (by simpa only [one_mul] using hv)

/-- Construct and glue actual coefficients on a specified whole normal graph.
Each local frame, domain, coefficient sequence and cover is produced in the proof. -/
theorem exists_global_coefficients_of_normal_graph
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {V : Set (ℝ × M)} (hV : IsOpen V) (hVJ : V ⊆ J ×ˢ univ) {r : ℝ} (hr : 0 < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) Φ.target) :
    ∃ f : ℕ → ℝ × (M × M) → ℝ,
      (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (f j) Φ.target) ∧
      (∀ q ∈ Φ.target, 0 < f 0 q) ∧
      (∀ p : ℝ × M, (p.1, p.2, p.2) ∈ Φ.target → f 0 (p.1, p.2, p.2) = 1) ∧
      (∀ q ∈ Φ.target, coefficientTransportOperator g 0 (f 0) q = 0) ∧
      (∀ j q, q ∈ Φ.target → coefficientTransportOperator g (j + 1) (f (j + 1)) q =
        -coefficientHeatOperator g Q (f j) q) := by
  classical
  have hex (p : V) := exists_localCoefficient_patch_of_normal_graph b g hJ hg hcomplete Q hQ
    hV hVJ hr Φ hsrc htgt hF hd hS p.1 p.2
  choose A hA hpA hAV Ψ hsrc' htgt' hs hpos hdiag heq0 heq using hex
  have hpatch (i : V) : normalBasePatch Φ.target (A i) = (Ψ i).target := by
    rw [htgt']
    ext q
    constructor
    · rintro ⟨hq, ha⟩
      rw [htgt] at hq
      exact ⟨ha, hq.2⟩
    · intro hq
      refine ⟨?_, hq.1⟩
      rw [htgt]
      exact ⟨hAV i hq.1, hq.2⟩
  have hcover : ∀ q ∈ Φ.target, ∃ i : V, (q.1, q.2.1) ∈ A i := by
    intro q hq
    rw [htgt] at hq
    exact ⟨⟨(q.1, q.2.1), hq.1⟩, hpA _⟩
  have hc : ∀ q ∈ Φ.target, RiemannianMetricComplete (g q.1) := by
    intro q hq
    rw [htgt] at hq
    exact hcomplete q.1 (hVJ hq.1).1
  have hstar : ∀ q ∈ Φ.target, StarConvex ℝ 0 {v : TangentSpace I q.2.1 |
      (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source} := by
    intro q hq
    rw [htgt] at hq
    have he : {v : TangentSpace I q.2.1 |
        (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source} = gBall (g q.1) q.2.1 r := by
      ext v
      rw [hsrc]
      exact and_iff_right hq.1
    rw [he]
    exact metric_ball_starConvex _ _ _
  obtain ⟨f, hfs, _, hfp, hf0, hfe0, hfe⟩ := exists_glued_transport_coefficients g Q Φ hF hd
    hc hstar A hA hcover (fun i => localCoefficient g Q (Ψ i))
    (by intro i j; rw [hpatch]; exact hs i j)
    (by intro i q _; exact hpos i q)
    (by intro i p _ hp; exact (hdiag i p hp).2.1)
    (by intro i q hq; rw [hpatch] at hq; exact heq0 i q hq)
    (by intro i j q hq; rw [hpatch] at hq; exact heq i j q hq)
  exact ⟨f, hfs, hfp, hf0, hfe0, hfe⟩

/-- A smooth complete metric family and potential produce coherent transport
coefficients on one normal neighborhood of any compact set of time-pole pairs. -/
theorem exists_global_coefficient_family [NeZero (Module.finrank ℝ E)]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ f : ℕ → ℝ × (M × M) → ℝ,
        (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (f j)
          {q | (q.1, q.2.1) ∈ V ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r}) ∧
        (∀ q, (q.1, q.2.1) ∈ V → q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r → 0 < f 0 q) ∧
        (∀ p ∈ V, f 0 (p.1, p.2, p.2) = 1) ∧
        (∀ q, (q.1, q.2.1) ∈ V → q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r →
          coefficientTransportOperator g 0 (f 0) q = 0) ∧
        (∀ j q, (q.1, q.2.1) ∈ V → q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r →
          coefficientTransportOperator g (j + 1) (f (j + 1)) q =
            -coefficientHeatOperator g Q (f j) q) := by
  obtain ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, htgt, _, _, hd, hS, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg hC hCJ
      isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨f, hs, hp, hz, he0, he⟩ := exists_global_coefficients_of_normal_graph
    b g hJ hg hcomplete Q hQ hV hVJ hr Φ hsrc htgt hF hd hS
  have hmem (q : ℝ × (M × M)) (hq : (q.1, q.2.1) ∈ V)
      (hx : q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r) : q ∈ Φ.target := by
    rw [htgt]; exact ⟨hq, hx⟩
  refine ⟨V, hV, hCV, hVJ, r, hr, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [← htgt]; exact hs j
  · intro q hq hx; exact hp q (hmem q hq hx)
  · intro p hp
    apply hz p (hmem (p.1, p.2, p.2) hp ?_)
    change riemannianEDistOf (g p.1) p.2 p.2 < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  · intro q hq hx; exact he0 q (hmem q hq hx)
  · intro j q hq hx; exact he j q (hmem q hq hx)

end HeatParametrix
