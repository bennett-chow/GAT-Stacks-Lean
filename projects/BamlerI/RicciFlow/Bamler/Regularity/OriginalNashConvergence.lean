/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedNonnegativeVanishing
import RicciFlow.Bamler.Regularity.OriginalReferenceNashBound
import RicciFlow.Bamler.Regularity.CommonDomainReferenceProduction
import RicciFlow.Bamler.Regularity.EntropyClosedCompactness
import RicciFlow.Pseudolocality.Compactness.PointedCollarConvergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-!
# Original-reference Nash convergence with a controlled original scalar slice

The original scalar lower bound supplies the closed-terminal homogeneous bound.
The existing heat compactness and maximum principle, and the original-reference
recent-production estimate, then give convergence through terminal time zero.
All moments come from the later geometric slab using the same full kernel.
No convergence of the metrics before that slab is asserted.

The raw canonical sequence receivers retain the explicit original scalar
lower bound. Dimension one supplies scalar zero from actual geometry and
its public interfaces remain projection corollaries. All receivers retain
the original reference, terminal intrinsic balls, and both
closed time faces. The higher-dimensional source entropy problem remains open
without a uniform lower bound at the original reference.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Regularity RicciFlow.Pseudolocality.Compactness
open scoped ContDiff Topology ENNReal NNReal

universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
section Pointed
variable {X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)}
  [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (X.obj i).M}
  {T : ℝ} {hT : 0 < T}
private local instance (i : ℕ) : MeasurableSpace (X.obj i).M := borel (X.obj i).M
private local instance (i : ℕ) : BorelSpace (X.obj i).M := ⟨rfl⟩

/-- The actual collar moments are computed only on the geometric slab. The
probability measure retains the full original kernel and source metric. -/
private theorem original_kernel_collar_moments
    (L : ClosedPointedFlowLimit X g T hT) {ρ θ : ℝ} (hρ : ρ ≤ -T)
    (hθ : -T < θ) (hθ0 : θ < 0)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc ρ 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) ρ 0 (K i))
    {Q : Set L.space.M} (hQ : IsCompact Q) :
    ∃ M : ℝ, ∀ i, ∀ t (ht : t ∈ Icc θ 0), ∀ x ∈ Q,
      (∫ y, (riemannianEDistOf (g (L.subseq i) t) (L.maps.map i x) y).toReal ^ 2
        ∂(conjugateKernelProbability (g (L.subseq i)) (K (L.subseq i))
          (hK (L.subseq i)) (hρ.trans (hθ.le.trans ht.1)) ht.2 le_rfl
          (X.obj (L.subseq i)).basepoint : Measure (X.obj (L.subseq i)).M)) ≤ M := by
  have hsmall (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0) :=
    (hflow i).mono (Icc_subset_Icc hρ le_rfl)
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hsmall i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  let Y := X.withFlow (fun i => ({ base.metric := g i } :
    SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)))) hg
  let : ∀ i, CompactSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq i)).M)
  let : ConnectedSpace L.space.M := L.connected
  let Φ := L.collarMaps hg
  have hG : tensor0SFamilyContinuousOnSet (I := 𝓘(ℝ, E)) (M := L.space.M) 2
      (Icc θ 0) (fun t x => metricTensorField (L.flow t) x) :=
    L.solution.smoothMetric.metricTensor_cont.mono (Icc_subset_Icc hθ.le le_rfl)
  have hKr (i : ℕ) : IsEvolvingHeatKernel (g i) (-T) 0 (K i) :=
    (hK i).restrict (hflow i).metric_local_extension hρ (neg_lt_zero.mpr hT) le_rfl
  obtain ⟨M, _, hm⟩ := exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    Φ L.space.metric L.flow (L.sourceSpacetimeConvergence hg)
    hθ0 hθ.le le_rfl (Subset.refl _) (Subset.refl _)
    (fun i => (hsmall (L.subseq i)).metric_local_extension) hG
    (fun i => K (L.subseq i)) (fun i => hKr (L.subseq i)) hQ
  exact ⟨M, by simpa only using! hm⟩

/-- A uniform scalar lower bound at the ORIGINAL reference supplies the
missing closed-top bound. All remaining compactness, positivity, production
and limit hypotheses are produced from the actual source geometry. -/
theorem originalNashEntropy_tendstoUniformlyOn_zero_of_scalar_lower_bound
    (L : ClosedPointedFlowLimit X g T hT) {ρ θ Rmin : ℝ} (hρ : ρ ≤ -T)
    (hθ : -T < θ) (hθ0 : θ < 0)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc ρ 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) ρ 0 (K i))
    (hscalar : ∀ i x, Rmin ≤ metricScalarAt (g i ρ) x)
    {Q : Set L.space.M} (hQ : IsCompact Q)
    (hentropy : Tendsto (fun i => pointedNashEntropy (g i) (K i) ρ 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n (z : ℝ × L.space.M) => pointedNashEntropy
        (g (L.subseq n)) (K (L.subseq n)) ρ z.1 (L.maps.map n z.2))
      (fun _ => 0) atTop (Icc θ 0 ×ˢ Q) := by
  have hρ0 : ρ < 0 := hρ.trans_lt (neg_lt_zero.mpr hT)
  let η := (-T+θ)/2
  have hTη : -T < η := by dsimp only [η]; linarith
  have hηθ : η < θ := by dsimp only [η]; linarith
  have hρη : ρ < η := hρ.trans_lt hTη
  have hη0 : η < 0 := hηθ.trans hθ0
  let S := fun i => ({ base.metric := g i } : SolutionOn (I := 𝓘(ℝ, E))
    (M := (X.obj i).M) (RealTimeInterval.closed ρ 0 hρ0.le))
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    (hflow i).isSolutionOn (uniqueDiffOn_Icc hρ0)
  let Y := X.withFlow S hS
  let : ∀ i, CompactSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq i)).M)
  let Φ := L.maps.withFlow S hS
  have hselected := hentropy.comp L.strictMono.tendsto_atTop
  have hNbound (c : ℝ) (hc : η < c) (hc0 : c < 0) (A : Set L.space.M)
      (hA : IsCompact A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc c 0, ∀ x ∈ A,
        pointedNashEntropy (g (L.subseq i)) (K (L.subseq i)) ρ t
          (L.maps.map i x) ∈ Icc (-C) 0 := by
    have hm := L.original_kernel_collar_moments hρ (hTη.trans hc) hc0 hflow K hK hA
    simpa only using! exists_uniform_originalNash_bound_of_kernel_moments
      Φ le_rfl (hρη.trans hc) le_rfl (Subset.refl _) (Subset.refl _)
      (fun i => (hflow (L.subseq i)).metric_local_extension)
      (fun i => K (L.subseq i)) (fun i => hK (L.subseq i))
      Rmin (fun i x => hscalar (L.subseq i) x) hselected.bddBelow_range hm
  let f : ∀ i, (X.obj i).M → ℝ := fun i x => -pointedNashEntropy (g i) (K i) ρ η x
  have hf (i : ℕ) : Continuous (f i) :=
    (pointedNashEntropy_contMDiff (hK i) le_rfl hρη hη0.le).continuous.neg
  have hh (i : ℕ) (t : ℝ) (ht : η < t) (ht0 : t ≤ 0) (x : (X.obj i).M) :
      kernelEvolution (g i) (K i) η (f i) t x ∈
        Icc 0 (-pointedNashEntropy (g i) (K i) ρ t x) :=
    homogeneousNashEvolution_mem_Icc (S i) (hS i) (hK i)
      (hflow i).metric_local_extension le_rfl hρη ht ht0
      (fun _ h => ⟨h.1, h.2.trans_le ht0⟩)
      (fun _ h => ⟨h.1, h.2.trans ht0⟩) x
  have hf0 (i : ℕ) (x : (X.obj i).M) : 0 ≤ f i x := by
    have hs := pointedNashEntropy_nonpos (S i) (hS i) (hK i)
      (hflow i).metric_local_extension hη0.le
      (fun _ h => ⟨h.1, h.2.trans hη0⟩)
      (fun _ h => ⟨h.1, h.2.trans hη0.le⟩)
      (τ := η-ρ) ⟨sub_pos.mpr hρη, le_rfl⟩ x
    exact neg_nonneg.mpr (by simpa only [SolutionOn.family_metric, S, sub_sub_cancel] using hs)
  have hbound : ∀ c, η < c → c < 0 → ∀ A : Set L.space.M, IsCompact A →
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc c 0, ∀ x ∈ A,
        |compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) η
          (f (L.subseq n)) t (L.maps.map n x)| ≤ C := by
    intro c hc hc0 A hA
    obtain ⟨C, hC, hbd⟩ := hNbound c hc hc0 A hA
    refine ⟨⟨C, hC⟩, Eventually.of_forall ?_⟩
    intro n t ht x hx
    have hu := hh (L.subseq n) t (hc.trans_le ht.1) ht.2 (L.maps.map n x)
    change |kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
      (f (L.subseq n)) t (L.maps.map n x)| ≤ C
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans (neg_le.mpr (hbd n t ht x hx).1)
  have hbase : Tendsto (fun n => compactDataEvolution (g (L.subseq n))
      (K (L.subseq n)) η (f (L.subseq n)) 0 (X.obj (L.subseq n)).basepoint)
      atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => (hh (L.subseq n) 0 hη0 le_rfl (X.obj (L.subseq n)).basepoint).1)
      (fun n => (hh (L.subseq n) 0 hη0 le_rfl (X.obj (L.subseq n)).basepoint).2)
    simpa only [neg_zero, Function.comp_def] using hselected.neg
  have hsmall (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0) :=
    (hflow i).mono (Icc_subset_Icc hρ le_rfl)
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hsmall i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  have hKr (i : ℕ) : IsEvolvingHeatKernel (g i) (-T) 0 (K i) :=
    (hK i).restrict (hflow i).metric_local_extension hρ (neg_lt_zero.mpr hT) le_rfl
  have hhom := L.compactDataEvolution_tendstoUniformlyOn_zero_of_bound
    hg K hKr f hf hf0 hTη.le le_rfl hη0 hbound hbase (Icc θ 0 ×ˢ Q)
    (fun z hz => ⟨⟨hηθ.trans_le hz.1.1, hz.1.2⟩, mem_univ _⟩)
    (isCompact_Icc.prod hQ)
  have hm := L.original_kernel_collar_moments hρ hθ hθ0 hflow K hK hQ
  have hrecent : TendstoUniformlyOn
      (fun n (z : ℝ × L.space.M) => recentNashProduction
        (g (L.subseq n)) (K (L.subseq n)) ρ η z.1 (L.maps.map n z.2))
      (fun _ => 0) atTop (Icc θ 0 ×ˢ Q) := by
    simpa only using! tendstoUniformlyOn_recentNashProduction_of_kernel_moments
      Φ le_rfl hρη hηθ hθ0 le_rfl (Subset.refl _) (Subset.refl _)
      (fun i => (hflow (L.subseq i)).metric_local_extension)
      (fun i => K (L.subseq i)) (fun i => hK (L.subseq i)) hm hselected
  have hSR (i : ℕ) (r : ℝ) (hr : r ∈ Ioo ρ 0) (y : (X.obj i).M)
      (V : TangentSpace 𝓘(ℝ, E) y) :
      -2 * ricciTensor (g i r) y V V ≤ deriv (fun q => (g i q).inner y V V) r := by
    have hd := (hflow i).equation r ⟨hr.1.le, hr.2.le⟩ y V V
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using
      (hd.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv.ge
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hhom (ε/2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hrecent (ε/2) (half_pos hε)] with n hn hr
  intro z hz
  have hd := neg_pointedNashEntropy_eq_heat_add_recent (hK (L.subseq n))
    (hflow (L.subseq n)).metric_local_extension le_rfl hρη
    (hηθ.trans_le hz.1.1) hz.1.2
    (fun r hrt y V => hSR (L.subseq n) r ⟨hrt.1, hrt.2.trans_le hz.1.2⟩ y V)
    (L.maps.map n z.2)
  have hn' := hn z hz
  have hr' := hr z hz
  simp only [Real.dist_eq, zero_sub, abs_neg] at hn' hr' ⊢
  change |kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
    (f (L.subseq n)) z.1 (L.maps.map n z.2)| < ε/2 at hn'
  have habs := abs_add_le
    (kernelEvolution (g (L.subseq n)) (K (L.subseq n)) η
      (f (L.subseq n)) z.1 (L.maps.map n z.2))
    (recentNashProduction (g (L.subseq n)) (K (L.subseq n)) ρ η z.1 (L.maps.map n z.2))
  rw [← hd, abs_neg] at habs
  linarith only [hn', hr', habs]

end Pointed
end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

namespace RicciFlow.Bamler.Regularity

/-- Raw original entropy convergence and one uniform scalar lower bound at
the ORIGINAL reference produce an actual complete limit with convergence
through terminal time zero. The scalar premise is additional geometry. -/
theorem exists_canonical_original_nash_convergence_of_scalar_lower_bound
    (Rmin : ℝ)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ T : ℝ} (hT : 0 < T) (hρ : ρ < -T)
    (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
    (hscalar : ∀ j x, Rmin ≤ metricScalarAt ((S j).base.metric ρ) x) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∃ L : ClosedPointedFlowLimit X g T hT,
      ∀ R c : ℝ, 0 ≤ R → -T < c → c ≤ 0 →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c 0,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq j)).metric
            (X.obj (L.subseq j)).basepoint R,
            |pointedNashEntropy (g (L.subseq j)) (K (L.subseq j)) ρ t x| < ε := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN
  let g := fun j s => (S j).base.metric s
  let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  have hρ0 : ρ < 0 := hρ.trans (neg_lt_zero.mpr hT)
  have hS (j : ℕ) : IsSolutionOn (S j) :=
    (hflow j).isSolutionOn_of_ordConnected hinterval hρ0 hcarrier
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (g j) D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  obtain ⟨C, hclosed⟩ := exists_canonical_closed_pointed_flow_limit.{u, uE} (E := E)
  obtain ⟨_, hlimit⟩ := hclosed ρ (-T) 0 hρ (neg_lt_zero.mpr hT)
  have he := hlimit X S hS hcompact hconn hinterval hregular hflow
    ρ 0 hcarrier le_rfl le_rfl hterminal hN
  have hshift : (fun j v => (S j).base.metric (v+0)) = g := by
    funext j v
    simp only [g, add_zero]
  rw [hshift] at he
  have normalize (U : ℝ) (hU : 0 < U) (hUT : U = T)
      (hh : ∃ L : ClosedPointedFlowLimit X g U hU,
        ∀ t ∈ Icc (-U) 0, ∀ x : L.space.M,
          curvDerivNorm 0 (L.flow t) x ≤ C ρ (-T) 0) :
      ∃ L : ClosedPointedFlowLimit X g T hT,
        ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
          curvDerivNorm 0 (L.flow t) x ≤ C ρ (-T) 0 := by
    subst U
    exact hh
  obtain ⟨L, _⟩ := normalize _ _ (by simp) he
  refine ⟨L, ?_⟩
  intro R c hR hc hc0 ε hε
  let θ := (-T+c)/2
  have hθ : -T < θ := by dsimp only [θ]; linarith
  have hθc : θ < c := by dsimp only [θ]; linarith
  have hθ0 : θ < 0 := hθc.trans_le hc0
  have href (k : ℕ) : (L.metricConvergence.domain k).referenceMetric =
      (L.metricConvergence.domain k).limitMetric := by rw [L.canonical]; rfl
  obtain ⟨hQ, k₀, hcapture⟩ :=
    Perelman.KappaSolutions.exists_pointed_inverse_distance_control
      L.metricConvergence href L.complete R hR 1 zero_lt_one
  have hconv := L.originalNashEntropy_tendstoUniformlyOn_zero_of_scalar_lower_bound
    hρ.le hθ hθ0 (fun i => (hflow i).mono hcarrier) K
    (fun i => hK i ρ 0 hρ0 hcarrier) hscalar hQ hN
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε,
    eventually_ge_atTop k₀] with j hj hjk
  intro t ht x hx
  obtain ⟨hxtarget, hxinv⟩ := (hcapture j hjk).1 x hx
  have hh := hj (t, (L.maps.partialDiffeomorph j).symm x)
    ⟨⟨hθc.le.trans ht.1, ht.2⟩, hxinv⟩
  have hinv : L.maps.map j ((L.maps.partialDiffeomorph j).symm x) = x :=
    (L.maps.partialDiffeomorph j).right_inv hxtarget
  simpa only [Real.dist_eq, zero_sub, abs_neg, hinv] using hh

/-- In dimension one, raw original basepoint entropy convergence produces one
actual complete limit whose entire selected sequence has original-reference
Nash convergence on every terminal closed ball through terminal time zero. -/
theorem exists_canonical_original_nash_convergence_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ T : ℝ} (hT : 0 < T) (hρ : ρ < -T)
    (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∃ L : ClosedPointedFlowLimit X g T hT,
      ∀ R c : ℝ, 0 ≤ R → -T < c → c ≤ 0 →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c 0,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq j)).metric
            (X.obj (L.subseq j)).basepoint R,
            |pointedNashEntropy (g (L.subseq j)) (K (L.subseq j)) ρ t x| < ε := by
  apply exists_canonical_original_nash_convergence_of_scalar_lower_bound
    0 X S hcompact hconn hinterval hregular hflow hT hρ hcarrier hterminal
  intro j x
  exact (metricScalarAt_eq_zero_of_finrank_le_one ((S j).base.metric ρ) hdim.le x).ge

/-- Under one uniform ORIGINAL-slice scalar lower bound, convergence holds
along the whole raw sequence on each terminal closed ball times `[c,0]`.
The terminal face, the singleton window `c=0`, and radius zero are retained. -/
theorem eventually_original_nash_small_on_closed_cylinder_of_scalar_lower_bound
    (Rmin : ℝ)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ : ℝ} (hρ0 : ρ < 0) (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric)
    (hscalar : ∀ j x, Rmin ≤ metricScalarAt ((S j).base.metric ρ) x) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∀ R c : ℝ, 0 ≤ R → ρ < c → c ≤ 0 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c 0,
        ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
          |pointedNashEntropy (g j) (K j) ρ t x| < ε := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN R c hR hρc hc ε hε
  let T := -(ρ+c)/2
  have hT : 0 < T := by dsimp only [T]; linarith
  have hρT : ρ < -T := by dsimp only [T]; linarith
  have hTc : -T < c := by dsimp only [T]; linarith
  classical
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨L, hgood⟩ := exists_canonical_original_nash_convergence_of_scalar_lower_bound
    Rmin (X.subseq ψ) (fun j => S (ψ j)) (fun j => hcompact (ψ j))
    (fun j => hconn (ψ j)) hinterval hregular (fun j => hflow (ψ j))
    hT hρT hcarrier (fun j => hterminal (ψ j)) (fun j x => hscalar (ψ j) x)
    (by simpa only [PointedRiemannianSeq.subseq, Function.comp_def] using!
      hN.comp hψ.tendsto_atTop)
  obtain ⟨j, hj⟩ := (hgood R c hR hTc hc ε hε).exists
  apply hbad (L.subseq j)
  intro t ht x hx
  simpa only [PointedRiemannianSeq.subseq] using! hj t ht x hx

/-- The dimension-one original-reference entropy conclusion holds along the
whole raw sequence on each terminal closed ball times `[c, 0]`, including the
terminal face, the singleton window `c=0`, and radius zero. -/
theorem eventually_original_nash_small_on_closed_cylinder_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ : ℝ} (hρ0 : ρ < 0) (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∀ R c : ℝ, 0 ≤ R → ρ < c → c ≤ 0 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc c 0,
        ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
          |pointedNashEntropy (g j) (K j) ρ t x| < ε := by
  apply eventually_original_nash_small_on_closed_cylinder_of_scalar_lower_bound
    0 X S hcompact hconn hinterval hregular hflow hρ0 hcarrier hterminal
  intro j x
  exact (metricScalarAt_eq_zero_of_finrank_le_one ((S j).base.metric ρ) hdim.le x).ge

end RicciFlow.Bamler.Regularity
