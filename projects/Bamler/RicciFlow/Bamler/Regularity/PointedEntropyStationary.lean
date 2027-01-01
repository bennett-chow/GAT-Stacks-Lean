/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PointedHarnackZero
import RicciFlow.Analysis.Heat.Evolving.PointedKernelLimit
import RicciFlow.Analysis.Heat.Evolving.AdmittedPointedTail
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackIdentity
import RicciFlow.Pseudolocality.Rigidity.StationaryEuclidean

/-!
# Stationary Euclidean slabs from original entropy convergence

Original-reference entropy convergence gives one actual Euclidean metric
through a closed past slab, using the same positive kernel limit and the
full equality-case interval conclusion. Terminal flatness alone is not
used as a premise for past flatness. Original finite source domains and
kernels are preserved by the eventual-admission variant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Nash convergence at one admitted entropy scale `ell` produces one
Euclidean identification on every slice in CLOSED[-tau,0], for
0<tau<b<ell<=T. The SAME extracted positive density supplies the equality
case at b. No doubled physical age or source-reference substitution is used. -/
theorem stationary_euclidean_of_original_nash_convergence_at_scale
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {B : ℝ} (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B)
    {b τ ℓ : ℝ} (hτ : 0 < τ) (hτb : τ < b) (hbℓ : b < ℓ) (hℓ : ℓ ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-ℓ) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      ∀ t ∈ Icc (-τ) 0,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t := by
  have hb : 0 < b := hτ.trans hτb
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  obtain ⟨φ, v, hφ, hv, hv0, _, hcompact, hcharts, heq⟩ :=
    exists_pointed_kernel_smooth_limit L hg (NeZero.pos _) K hK
  have hc : ∀ a c : ℝ, 0 < a → a < c → c < T → ∃ R : ℝ,
      ∀ t ∈ Icc a c, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R := by
    intro a c ha _ hc
    refine ⟨B, ?_⟩
    intro t ht x
    exact hcurv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  obtain ⟨hp, hV, hzero⟩ := kernel_limit_harnack_sign_and_eq_zero_of_nash_at_scale
    L hflow K hK φ hφ v hv hv0 hcompact hcharts heq hc hb hbℓ hℓ hN
  let : ConnectedSpace L.space.M := L.connected
  let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  let Dr := RealTimeInterval.openInterval 0 T (T / 2) ⟨by linarith, by linarith⟩
  have hheat : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) 0) (fun t x => -S.scalar (0 - t) x)
      (fun t x => v (t, x)) := L.isHeatPotOn_density_limit v hv heq
  have hheatreg : Ioc 0 b ⊆ Dr.regular := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hsign : ∀ t ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (0 - t)) (fun y => v (t, y)) t x ≤ 0 := by
    intro t ht x
    simpa only [S, zero_sub] using hV t (hheatreg ht) x
  have hz : slicePerelmanV (S.base.metric (0 - b)) (fun y => v (b, y)) b
      L.space.basepoint = 0 := by
    simpa only [S, zero_sub] using hzero L.space.basepoint
  have hcarrier : Icc (0 - (b + T) / 2) 0 ⊆
      (RealTimeInterval.closed (-T) 0 (by linarith)).carrier := by
    intro t ht
    change -T ≤ t ∧ t ≤ 0
    exact ⟨by linarith [ht.1], ht.2⟩
  have hregular : Ioo (0 - (b + T) / 2) 0 ⊆
      (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
    intro t ht
    change -T < t ∧ t < 0
    exact ⟨by linarith [ht.1], ht.2⟩
  have hc' : ∀ t ∈ Icc (0 - (b + T) / 2) 0, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ B := by
    intro t ht x
    exact hcurv t (hcarrier ht) x
  have hstat := RicciFlow.Pseudolocality.Rigidity.stationary_euclidean_of_perelman_density_zero_at
    S L.solution 0 (fun t x => v (t, x)) hheat (fun t ht x => hp t ht.1 x)
    hτ hτb (show b < (b + T) / 2 by linarith) hheatreg hsign hz hcarrier hregular hc'
    (L.slice_complete 0 ⟨by linarith, le_rfl⟩)
  simpa only [S, zero_sub] using hstat

/-- Legacy doubled-scale projection with its original public contract. -/
theorem stationary_euclidean_of_original_nash_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {B : ℝ} (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B)
    {b τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) (h2b : 2 * b ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * b)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      ∀ t ∈ Icc (-τ) 0,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t := by
  exact stationary_euclidean_of_original_nash_convergence_at_scale
    L hflow K hK hcurv hτ hτb (show b < 2 * b by linarith) h2b hN

/-- The original finite source domains only need eventually to contain the
working slab. A genuine admitted tail retains the same original kernels,
reference poles, metric limit and time zero. A finite prefix contributes
no entropy or geometric assumptions on a window it does not admit. -/
theorem stationary_euclidean_of_eventually_admitted_original_nash_convergence_at_scale
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    (hwindow : ∀ᶠ i in atTop, Icc (-T) 0 ⊆ J i)
    {B : ℝ} (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B)
    {b τ ℓ : ℝ} (hτ : 0 < τ) (hτb : τ < b) (hbℓ : b < ℓ) (hℓ : ℓ ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-ℓ) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      ∀ t ∈ Icc (-τ) 0,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t := by
  obtain ⟨N, _, hf, _, hk, _, _, _⟩ :=
    exists_admitted_pointed_tail_of_isRicciFlowOn X g J hflow L K hK hwindow
  have hq : StrictMono (fun i => L.subseq (i + N)) :=
    L.strictMono.comp (fun _ _ hij => Nat.add_lt_add_right hij N)
  let : ∀ i, CompactSpace ((X.subseq (fun j => L.subseq (j + N))).obj i).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq (i + N))).M)
  let : ∀ i, PreconnectedSpace ((X.subseq (fun j => L.subseq (j + N))).obj i).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq (i + N))).M)
  exact stationary_euclidean_of_original_nash_convergence_at_scale (L.reindexTail N) hf
    (fun i => K (L.subseq (i + N))) hk hcurv hτ hτb hbℓ hℓ (hN.comp hq.tendsto_atTop)


/-- Legacy eventually-admitted doubled-scale projection with its original contract. -/
theorem stationary_euclidean_of_eventually_admitted_original_nash_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    (hwindow : ∀ᶠ i in atTop, Icc (-T) 0 ⊆ J i)
    {B : ℝ} (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B)
    {b τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) (h2b : 2 * b ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * b)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      ∀ t ∈ Icc (-τ) 0,
        Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t := by
  exact stationary_euclidean_of_eventually_admitted_original_nash_convergence_at_scale
    J hflow L K hK hwindow hcurv hτ hτb (show b < 2 * b by linarith) h2b hN

end RicciFlow.Bamler.Regularity
