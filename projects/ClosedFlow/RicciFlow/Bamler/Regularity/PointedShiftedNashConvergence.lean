/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PointedHomogeneousVanishing
import RicciFlow.Bamler.Regularity.CollarReferenceProduction

/-!
# Fixed shifted-reference Nash convergence on closed collars

Original-reference basepoint entropy convergence controls both terms of the
exact Nash Duhamel identity at any fixed later reference. The whole sequence
selected by the geometric limit converges uniformly on compact cylinders
through terminal time zero, using the original kernels and pointed maps.

The later reference remains fixed. No uniformity as it approaches the original
reference, and no original-reference collar propagation, is asserted here.
-/
set_option autoImplicit false
noncomputable section

open Bundle Set Filter TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped ContDiff Topology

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
  [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
  {T : ℝ} {hT : 0 < T}

/-- The actual Nash entropy at a fixed later reference tends uniformly to zero
on each compact cylinder including terminal time zero. The only entropy input
is original-reference basepoint convergence along the whole source sequence.
No production, moment, local entropy bound or heat equation is a premise. -/
theorem shiftedNashEntropy_tendstoUniformlyOn_zero
    (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {σ θ : ℝ} (hTσ : -T < σ) (hσθ : σ < θ) (hθ : θ < 0)
    {Q : Set L.space.M} (hQ : IsCompact Q)
    (hentropy : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-T) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n (z : ℝ × L.space.M) => pointedNashEntropy
        (g (L.subseq n)) (K (L.subseq n)) σ z.1 (L.maps.map n z.2))
      (fun _ => 0) atTop (Icc θ 0 ×ˢ Q) := by
  have hσ : σ < 0 := hσθ.trans hθ
  let η : ℝ := (σ + θ) / 2
  have hση : σ < η := by dsimp [η]; linarith
  have hηθ : η < θ := by dsimp [η]; linarith
  have hη : η < 0 := hηθ.trans hθ
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  have hshifted : Tendsto (fun i => pointedNashEntropy (g i) (K i) σ 0
      (X.obj i).basepoint) atTop (𝓝 0) := by
    have hnonpos (i : ℕ) :
        pointedNashEntropy (g i) (K i) σ 0 (X.obj i).basepoint ≤ 0 := by
      have h := pointedNashEntropy_nonpos
        ({ base.metric := g i } : SolutionOn (I := I) (M := (X.obj i).M)
          (RealTimeInterval.closed (-T) 0 (by linarith))) (hg i) (hK i)
        (hflow i).metric_local_extension le_rfl (Subset.refl _) (Subset.refl _)
        (τ := 0 - σ) ⟨sub_pos.mpr hσ, by linarith⟩ (X.obj i).basepoint
      simpa only [sub_sub_cancel] using! h
    have hcompare (i : ℕ) :
        pointedNashEntropy (g i) (K i) (-T) 0 (X.obj i).basepoint ≤
          pointedNashEntropy (g i) (K i) σ 0 (X.obj i).basepoint := by
      have hm := pointedNashEntropy_antitoneOn_scale
        ({ base.metric := g i } : SolutionOn (I := I) (M := (X.obj i).M)
          (RealTimeInterval.closed (-T) 0 (by linarith))) (hg i) (hK i)
        (hflow i).metric_local_extension le_rfl (Subset.refl _) (Subset.refl _)
        (Nat.pos_of_ne_zero (NeZero.ne _)) (X.obj i).basepoint
      have hh := hm
        (show 0 - σ ∈ Ioc 0 (0 - (-T)) from ⟨sub_pos.mpr hσ, by linarith⟩)
        (show 0 - (-T) ∈ Ioc 0 (0 - (-T)) from
          ⟨sub_pos.mpr (neg_lt_zero.mpr hT), le_rfl⟩)
        (show 0 - σ ≤ 0 - (-T) by linarith)
      simpa only [sub_sub_cancel] using! hh
    have hh := squeeze_zero (fun i => neg_nonneg.mpr (hnonpos i))
      (fun i => neg_le_neg (hcompare i))
      (by simpa only [neg_zero] using hentropy.neg)
    simpa only [neg_neg, neg_zero] using hh.neg
  let Y := X.withFlow (fun i => ({ base.metric := g i } :
    SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)))) hg
  let : ∀ i, CompactSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq i)).M)
  let Φ := L.collarMaps hg
  let : ConnectedSpace L.space.M := L.connected
  have hG : tensor0SFamilyContinuousOnSet (I := I) (M := L.space.M) 2 (Icc θ 0)
      (fun t x => metricTensorField (L.flow t) x) :=
    L.solution.smoothMetric.metricTensor_cont.mono (fun t ht =>
      ⟨(hTσ.trans hσθ).le.trans ht.1, ht.2⟩)
  have hrecent : TendstoUniformlyOn
      (fun n (z : ℝ × L.space.M) => recentNashProduction
        (g (L.subseq n)) (K (L.subseq n)) σ η z.1 (L.maps.map n z.2))
      (fun _ => 0) atTop (Icc θ 0 ×ˢ Q) := by
    simpa only using!
      tendstoUniformlyOn_recentNashProduction_of_collar_convergence_from_reference
        Φ L.space.metric L.flow (L.sourceSpacetimeConvergence hg)
        hTσ.le hση hηθ hθ le_rfl (Subset.refl _) (Subset.refl _)
        (fun i => (hflow (L.subseq i)).metric_local_extension) hG
        (fun i => K (L.subseq i)) (fun i => hK (L.subseq i)) hQ
        (hshifted.comp L.strictMono.tendsto_atTop)
  have hhom := L.homogeneousNashEvolution_tendstoUniformlyOn_zero
    hflow K hK hTσ hση le_rfl hη hentropy (Icc θ 0 ×ˢ Q)
    (fun z hz => ⟨⟨hηθ.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩)
    (isCompact_Icc.prod hQ)
  have hSR (i : ℕ) (r : ℝ) (hr : r ∈ Ioo σ 0) (y : (X.obj i).M)
      (V : TangentSpace I y) :
      -2 * ricciTensor (g i r) y V V ≤ deriv (fun q => (g i q).inner y V V) r := by
    have h := metricDerivAt
      ({ base.metric := g i } : SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) (hg i)
      ⟨r, ⟨hTσ.trans hr.1, hr.2⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (g i r) y (vec2 V V)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using! h.deriv.ge
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hhom (ε / 2) (by linarith),
    Metric.tendstoUniformlyOn_iff.mp hrecent (ε / 2) (by linarith)] with n hn hr
  intro z hz
  have hd := neg_pointedNashEntropy_eq_heat_add_recent (hK (L.subseq n))
    (hflow (L.subseq n)).metric_local_extension hTσ.le hση
    (hηθ.trans_le hz.1.1) hz.1.2
    (fun r hrt y V => hSR (L.subseq n) r ⟨hrt.1, hrt.2.trans_le hz.1.2⟩ y V)
    (L.maps.map n z.2)
  have hn' := hn z hz
  have hr' := hr z hz
  simp only [Real.dist_eq, zero_sub, abs_neg] at hn' hr' ⊢
  calc
    |pointedNashEntropy (g (L.subseq n)) (K (L.subseq n)) σ z.1
        (L.maps.map n z.2)| =
        |-pointedNashEntropy (g (L.subseq n)) (K (L.subseq n)) σ z.1
          (L.maps.map n z.2)| := (abs_neg _).symm
    _ = |kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
        (fun y => -pointedNashEntropy (g (L.subseq n)) (K (L.subseq n)) σ η y)
        z.1 (L.maps.map n z.2) +
        recentNashProduction (g (L.subseq n)) (K (L.subseq n)) σ η z.1
          (L.maps.map n z.2)| := congrArg abs hd
    _ ≤ |kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
        (fun y => -pointedNashEntropy (g (L.subseq n)) (K (L.subseq n)) σ η y)
        z.1 (L.maps.map n z.2)| +
        |recentNashProduction (g (L.subseq n)) (K (L.subseq n)) σ η z.1
          (L.maps.map n z.2)| := abs_add_le _ _
    _ < ε := by linarith

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
