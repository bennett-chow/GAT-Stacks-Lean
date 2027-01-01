/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.EntropyWindowBound
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit

/-!
# Global positive-time kernel bounds from expanding original entropy scales

The actual waiting interval produces a global scalar lower bound, and Nash
monotonicity transfers the original entropy lower bound to a fixed smaller
scale. The resulting positive-time bound is independent of every spatial
compact set and passes to the same pointed kernel limit. No curvature,
moment or supplied kernel-bound assumption is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

namespace RicciFlow.Bamler.Entropy

/-- Expanding original entropy scales give one eventual bound on the whole
manifold and all times in a closed positive backward-time slab. The explicit
constant depends only on dimension, original entropy deficit and the lower
time margin; no curvature bound or all-index radius positivity is required. -/
theorem eventually_kernel_abs_le_of_expanding_entropy
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M) (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ} (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) :
    ∀ᶠ i in atTop, ∀ tau ∈ Icc a T, ∀ y : (X.obj i).M,
      |K i (X.obj i).basepoint 0 y (-tau)| ≤
        entropyKernelWindowBound (Module.finrank ℝ E) Y a := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hT : 0 < T := ha.trans_le haT
  have hlarge := hRinf.eventually (eventually_ge_atTop (Real.sqrt (2 * T)))
  filter_upwards [hwindow, hN, hlarge] with i hiwindow hiN hiR
  have hRT : 2 * T ≤ R i ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (2 * T)) hiR 2
    simpa only [Real.sq_sqrt (by positivity : 0 ≤ 2 * T)] using h
  have hR2 : 0 < R i ^ 2 := lt_of_lt_of_le (by positivity : 0 < 2 * T) hRT
  have hgap : -(R i ^ 2) < 0 := neg_lt_zero.mpr hR2
  let D := RealTimeInterval.closed (-(R i ^ 2)) 0 hgap.le
  let S : SolutionOn (I := I) (M := (X.obj i).M) D := { base.metric := g i }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    (hflow i).mono hiwindow
  have hS : IsSolutionOn S := hrestricted.isSolutionOn_of_ordConnected
    ordConnected_Icc hgap (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn (g i) (-(R i ^ 2)) 0 :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn (hflow i).metric_local_extension hiwindow
  have hk : IsEvolvingHeatKernel (g i) (-(R i ^ 2)) 0 (K i) :=
    hK i _ _ hgap hiwindow
  have hmono := pointedNashEntropy_antitoneOn_scale S hS (T := 0) hk hg le_rfl
    (fun _ ht => ht) (fun _ ht => ht) hn (X.obj i).basepoint
  have hTR : T ≤ R i ^ 2 := by linarith only [hRT, hT]
  have hsmall := hmono
    (show T ∈ Ioc 0 (0 - -(R i ^ 2)) from ⟨hT, by simpa only [zero_sub, neg_neg] using hTR⟩)
    (show R i ^ 2 ∈ Ioc 0 (0 - -(R i ^ 2)) from
      ⟨hR2, by simp only [zero_sub, neg_neg, le_refl]⟩) hTR
  have hNT : -Y ≤ pointedNashEntropy (g i) (K i) (-T) 0 (X.obj i).basepoint :=
    hiN.trans (by simpa only [zero_sub, SolutionOn.family_metric] using! hsmall)
  have hbound := kernel_abs_le_of_original_entropy_window S hS
    (a := -(R i ^ 2)) (b := 0) (T := 0) (ρ := T) (δ := a) (Y := Y) hk hg
    (fun _ ht => ht) (fun _ ht => ht) ha haT
    (show -(R i ^ 2) ≤ 0 - 2 * T by linarith only [hRT]) le_rfl hn
    (X.obj i).basepoint
    (by simpa only [zero_sub, SolutionOn.family_metric] using! hNT)
  simpa only [zero_sub, SolutionOn.family_metric] using! hbound

end RicciFlow.Bamler.Entropy

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
open RicciFlow.Bamler.Entropy

/-- The global source bound passes to the SAME pointwise limit through the
original pointed maps and composed subsequence. The upper time of the closed
sampling slab is strictly inside the given limit's open convergence horizon. -/
theorem kernel_limit_abs_le_of_expanding_entropy
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {Htime : ℝ} {hH : 0 < Htime} (L : ClosedPointedFlowLimit X g Htime hH)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ} (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    {phi : ℕ → ℕ} (hphi : StrictMono phi) {v : ℝ × L.space.M → ℝ}
    (hconv : ∀ tau ∈ Ioo 0 Htime, ∀ x : L.space.M,
      Tendsto (fun i => K (L.subseq (phi i)) (X.obj (L.subseq (phi i))).basepoint 0
        (L.maps.map (phi i) x) (-tau)) atTop (𝓝 (v (tau, x))))
    {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTH : T < Htime) :
    ∀ tau ∈ Icc a T, ∀ x : L.space.M,
      |v (tau, x)| ≤ entropyKernelWindowBound (Module.finrank ℝ E) Y a := by
  have hsource := eventually_kernel_abs_le_of_expanding_entropy X g J hflow K hK
    hRinf hwindow hN ha haT
  have hselected := (L.strictMono.comp hphi).tendsto_atTop.eventually hsource
  intro tau htau x
  apply le_of_tendsto (hconv tau ⟨ha.trans_le htau.1, htau.2.trans_lt hTH⟩ x).abs
  filter_upwards [hselected] with i hi
  exact hi tau htau (L.maps.map (phi i) x)

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
