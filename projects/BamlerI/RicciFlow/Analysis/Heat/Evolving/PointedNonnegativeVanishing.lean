/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedForwardCompactness
import RicciFlow.Pseudolocality.Compactness.ClosedPointedSubsequence
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric

/-!
# Vanishing of bounded nonnegative evolutions through the terminal face

The actual pointed flow limit and canonical heat evolutions produce smooth
subsequential limits. Nonnegativity and a vanishing terminal basepoint value
force each limit to vanish by the closed-top strong maximum principle.
A bad-subsequence argument gives convergence along the whole selected sequence.

The local scalar bound and terminal value convergence are explicit hypotheses.
This is a reusable conditional heat theorem, not a source entropy conclusion.
-/
set_option autoImplicit false
noncomputable section

open Bundle Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped ContDiff Topology NNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
  {T : ℝ} {hT : 0 < T}

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_compactDataEvolution_subsequence_zero
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    (hf0 : ∀ i x, 0 ≤ f i x)
    {η cut : ℝ} (hTη : -T ≤ η) (hηcut : η ≤ cut) (hcut : cut < 0)
    (hbound : ∀ c, cut < c → c < 0 → ∀ Q : Set L.space.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c 0, ∀ x ∈ Q,
        |compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (f (L.subseq n)) t (L.maps.map n x)| ≤ C)
    (hbase : Tendsto (fun n => compactDataEvolution (g (L.subseq n))
      (K (L.subseq n)) η (f (L.subseq n)) 0
      (X.obj (L.subseq n)).basepoint) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ Q : Set (ℝ × L.space.M),
      Q ⊆ Ioc cut 0 ×ˢ univ → IsCompact Q → TendstoUniformlyOn
        (fun n z => compactDataEvolution (g (L.subseq (φ n))) (K (L.subseq (φ n))) η
          (f (L.subseq (φ n))) z.1 (L.maps.map (φ n) z.2))
        (fun _ => 0) atTop Q := by
  let : ConnectedSpace L.space.M := L.connected
  obtain ⟨φ, v, hφ, hv, hlocal, hcompact, _, hpos, heq⟩ :=
    L.exists_compactDataEvolution_smooth_limit hg K hK f hf hTη hηcut hcut hbound
  have hvbase := hlocal.tendsto_at (a := (0, L.space.basepoint))
    ⟨⟨hcut, le_rfl⟩, mem_univ _⟩
  have hzero : Tendsto (fun n => compactDataEvolution (g (L.subseq (φ n)))
      (K (L.subseq (φ n))) η (f (L.subseq (φ n))) 0
      (L.maps.map (φ n) L.space.basepoint)) atTop (𝓝 0) := by
    simpa only [PointedRiemannianConvergenceMaps.map, L.maps.basepoint_map,
      Function.comp_def] using! hbase.comp hφ.tendsto_atTop
  have hvbase0 : v (0, L.space.basepoint) = 0 := tendsto_nhds_unique hvbase hzero
  have hvnonneg := hpos hf0
  have hvzero : ∀ z ∈ Ioc cut 0 ×ˢ (univ : Set L.space.M), v z = 0 := by
    intro z hz
    let c : ℝ := (cut + z.1) / 2
    have hcutc : cut < c := by dsimp [c]; linarith [hz.1.1]
    have hcz : c ≤ z.1 := by dsimp [c]; linarith [hz.1.1]
    have hc : c < 0 := by dsimp [c]; linarith [hcut, hz.1.2]
    have hTc : -T < c := (hTη.trans hηcut).trans_lt hcutc
    have hsub : Icc c 0 ×ˢ (univ : Set L.space.M) ⊆ Ioc cut 0 ×ˢ univ :=
      fun q hq => ⟨⟨hcutc.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
    have hmetric := solution_metricCLMSection_contMDiffOn_closed
      ({ base.metric := L.flow } : SolutionOn (I := I) (M := L.space.M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) L.solution
      hTc hc (Subset.refl _) (Subset.refl _)
    have hX : ContinuousOn (fun p : ℝ × L.space.M =>
        (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I L.space.M))
        (Icc c 0 ×ˢ univ) :=
      ((continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp
        continuous_snd).continuousOn
    have hsuper : ∀ t ∈ Ioc c 0, ∀ x : L.space.M,
        (0 : ℝ) * v (t, x) ≤ derivWithin (fun q => v (q, x)) (Icc c 0) t -
          (laplacian (LeviCivita (L.flow t)) (L.flow t) (fun y => v (t, y)) x +
            (L.flow t).inner x 0 (gradientFun (L.flow t) (fun y => v (t, y)) x)) := by
      intro t ht x
      have hd := ((heq t ⟨hcutc.trans ht.1, ht.2⟩ x).mono
        (fun q hq => ⟨hcutc.le.trans hq.1, hq.2⟩)).derivWithin
          ((uniqueDiffOn_Icc hc) t ⟨ht.1.le, ht.2⟩)
      rw [hd]
      simp only [zero_mul, map_zero, zero_apply, add_zero, sub_self, le_refl]
    have hvanish := (strong_maximum_principle_of_smooth_metric L.flow hc hmetric
      (fun _ _ => 0) hX (fun t x => v (t, x)) (hv.continuousOn.mono hsub)
      (hv.mono (fun q hq => hsub ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩))
      (fun t ht x => hvnonneg (t, x) (hsub ⟨ht, mem_univ x⟩))
      (fun _ _ => 0) 0 (fun _ _ _ => le_rfl) hsuper).2.2
      L.space.basepoint hvbase0
    exact hvanish z.1 ⟨hcz, hz.1.2⟩ z.2
  refine ⟨φ, hφ, fun Q hQ hQc => ?_⟩
  exact (hcompact Q hQ hQc).congr_right (fun z hz => hvzero z (hQ hz))

omit [NeZero (Module.finrank ℝ E)] in
/-- A closed-top local bound and vanishing terminal basepoint value force
nonnegative actual kernel evolutions to tend uniformly to zero on every compact
subset of `(cut,0]`. The whole subsequence selected by `L` is retained; no new
limit function, PDE or compactness hypothesis is supplied. -/
theorem compactDataEvolution_tendstoUniformlyOn_zero_of_bound
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    (hf0 : ∀ i x, 0 ≤ f i x)
    {η cut : ℝ} (hTη : -T ≤ η) (hηcut : η ≤ cut) (hcut : cut < 0)
    (hbound : ∀ c, cut < c → c < 0 → ∀ Q : Set L.space.M, IsCompact Q →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c 0, ∀ x ∈ Q,
        |compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (f (L.subseq n)) t (L.maps.map n x)| ≤ C)
    (hbase : Tendsto (fun n => compactDataEvolution (g (L.subseq n))
      (K (L.subseq n)) η (f (L.subseq n)) 0
      (X.obj (L.subseq n)).basepoint) atTop (𝓝 0)) :
    ∀ Q : Set (ℝ × L.space.M), Q ⊆ Ioc cut 0 ×ˢ univ → IsCompact Q →
      TendstoUniformlyOn
        (fun n z => compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (f (L.subseq n)) z.1 (L.maps.map n z.2)) (fun _ => 0) atTop Q := by
  intro Q hQ hQc
  let F := fun n (z : ℝ × L.space.M) =>
    compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
      (f (L.subseq n)) z.1 (L.maps.map n z.2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨φ, _, hconv⟩ := exists_compactDataEvolution_subsequence_zero
    (L.compSubseq ψ hψ) hg K hK f hf hf0 hTη hηcut hcut
    (by
      intro c hc hc0 A hA
      obtain ⟨C, hC⟩ := hbound c hc hc0 A hA
      exact ⟨C, hψ.tendsto_atTop.eventually hC⟩)
    (hbase.comp hψ.tendsto_atTop)
  have hclose := Metric.tendstoUniformlyOn_iff.mp (hconv Q hQ hQc) ε hε
  change ∀ᶠ n in atTop, ∀ z ∈ Q, dist (0 : ℝ) (F (ψ (φ n)) z) < ε at hclose
  obtain ⟨n, hn⟩ := hclose.exists
  exact hbad (φ n) hn

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
