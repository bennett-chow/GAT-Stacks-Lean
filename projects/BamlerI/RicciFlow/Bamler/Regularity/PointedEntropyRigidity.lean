/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PointedHarnackZero
import RicciFlow.Analysis.Heat.Evolving.PointedKernelLimit
import RicciFlow.Analysis.Heat.Evolving.AdmittedPointedTail
import RicciFlow.Pseudolocality.Compactness.PointedLimitStrictGap

/-!
# Euclidean rigidity of an actual original-entropy limit

The original Nash entropy at twice a fixed scale tends to zero along actual
compact Ricci flows. On the same complete pointed limit, a genuine global
curvature bound through terminal time zero permits the equality case to
identify the terminal metric with Euclidean space.

The smooth positive kernel, Harnack sign and equality are constructed.
The actual geometric limit and its closed-slab curvature bound remain
inputs; normalized source selection and the final source contradiction
are separate obligations in the proof of Bamler I Theorem 10.2.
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

/-- Original-reference Nash convergence forces the actual terminal limit
metric to be globally Euclidean. The curvature bound is on the entire
closed physical slab, including time zero, before every spatial point. -/
theorem terminal_euclidean_of_original_nash_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {B : ℝ} (hcurv : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B)
    {b : ℝ} (hb : 0 < b) (h2b : 2 * b ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * b)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow 0 := by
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
  obtain ⟨hp, hV, hzero⟩ := kernel_limit_harnack_sign_and_eq_zero_of_nash
    L hflow K hK φ hφ v hv hv0 hcompact hcharts heq hc hb h2b hN
  by_contra hne
  obtain ⟨x, _, hx⟩ := L.exists_negative_limit_harnack_in_base_ball v hv
    (fun z hz => hp z.1 hz.1 z.2) heq hV hb
    (show b < (b + T) / 2 by linarith)
    (show (b + T) / 2 ≤ T by linarith)
    (fun t ht y => hcurv t ⟨by linarith [ht.1], ht.2⟩ y) (Or.inr hne)
  exact (ne_of_lt hx) (hzero x)

/-- The original finite source domains only need eventually to contain the
working slab. A genuine admitted tail retains the same original kernels,
reference poles, metric limit and time zero. A finite prefix contributes
no entropy or geometric assumptions on a window it does not admit. -/
theorem terminal_euclidean_of_eventually_admitted_original_nash_convergence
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
    {b : ℝ} (hb : 0 < b) (h2b : 2 * b ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * b)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    ∃ Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow 0 := by
  obtain ⟨N, _, hf, _, hk, _, _, _⟩ :=
    exists_admitted_pointed_tail_of_isRicciFlowOn X g J hflow L K hK hwindow
  have hq : StrictMono (fun i => L.subseq (i + N)) :=
    L.strictMono.comp (fun _ _ hij => Nat.add_lt_add_right hij N)
  let : ∀ i, CompactSpace ((X.subseq (fun j => L.subseq (j + N))).obj i).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq (i + N))).M)
  let : ∀ i, PreconnectedSpace ((X.subseq (fun j => L.subseq (j + N))).obj i).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq (i + N))).M)
  exact terminal_euclidean_of_original_nash_convergence (L.reindexTail N) hf
    (fun i => K (L.subseq (i + N))) hk hcurv hb h2b (hN.comp hq.tendsto_atTop)

end RicciFlow.Bamler.Regularity
