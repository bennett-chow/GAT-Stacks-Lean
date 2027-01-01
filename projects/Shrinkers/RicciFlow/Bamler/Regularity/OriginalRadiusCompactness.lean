/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyAncientCompactness
import RicciFlow.Bamler.Regularity.PointedEntropyStationary
import RicciFlow.Bamler.Regularity.OriginalRadiusLimit
import RicciFlow.Geometry.Compactness.AncientClosedSlab

/-!
# Original curvature radius from actual source geometry and entropy

Actual local source curvature bounds and original Nash entropy construct
one ancient pointed limit, its bounded complete closed slab, and a stationary
Euclidean identification. Past convergence and forward pseudolocality then
control the original two-sided source radius. No limit, convergence maps,
limit curvature, kernel-limit density or Euclidean witness is supplied.
This assembles the compactness contradiction in Bamler I, Theorem 10.2;
constructing the normalized source sequence remains a separate obligation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Compactness RicciFlow.Geometry.Metric.Family
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH
namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- The original entropy at scale `4*R^2` and an actual source curvature
coefficient chosen before spatial and temporal windows produce a strict
subsequence with admissible ORIGINAL two-sided radius `R`. All limiting
objects and their bounds are constructed from the source assumptions. -/
theorem exists_subsequence_isCurvatureRadius_of_original_nash_and_curvature
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, ConnectedSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier)
    (K : ∀ i, KernelFunction (F i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (F i).S.base.metric (D i).carrier (K i))
    (hwindow : ∀ T : ℝ, 0 < T → ∀ᶠ i in atTop,
      Icc (-T) 0 ⊆ (D i).carrier)
    {B : ℝ} (hB : 0 < B)
    (hcurv : ∀ R T : ℝ, 0 < R → 0 < T → ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvDerivNorm 0 ((F i).S.base.metric t) x ≤ B)
    {R : ℝ} (hR : 0 < R)
    (hN : Tendsto (fun i => pointedNashEntropy (F i).S.base.metric (K i)
      (-(4 * R ^ 2)) 0 (F i).basepoint) atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ᶠ i in atTop, IsCurvatureRadius (F (f i)).S (F (f i)).basepoint 0 R := by
  let X : PointedRiemannianSeq I := { obj := fun i => (F i).atTime 0 }
  let : ∀ i, CompactSpace (X.obj i).M :=
    fun i => inferInstanceAs (CompactSpace (F i).M)
  let : ∀ i, ConnectedSpace (X.obj i).M :=
    fun i => inferInstanceAs (ConnectedSpace (F i).M)
  let : ∀ i, PreconnectedSpace (X.obj i).M :=
    fun i => inferInstanceAs (PreconnectedSpace (F i).M)
  have hwindowFull (T : ℝ) (hT' : 0 < T) : ∀ᶠ i in atTop,
      Icc (-T) 0 ⊆ (D i).carrier ∧ Ioo (-T) 0 ⊆ (D i).regular := by
    filter_upwards [hwindow T hT'] with i hi
    exact ⟨hi, ((isOpen_Ioo.subset_interior_iff.mpr
      (Ioo_subset_Icc_self.trans hi))).trans (hregular i)⟩
  have hT : 0 < 4 * R ^ 2 := by positivity
  have hNlower : ∀ᶠ i in atTop,
      -(1 : ℝ) ≤ pointedNashEntropy (F i).S.base.metric (K i)
        (-(4 * R ^ 2)) 0 (F i).basepoint := by
    filter_upwards [hN.eventually (lt_mem_nhds (by norm_num : -(1 : ℝ) < 0))] with i hi
    exact hi.le
  have hcurvSq : ∀ r T : ℝ, 0 < r → 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint r,
        curvDerivNormSq 0 ((F i).S.base.metric t) x ≤ C ^ 2 := by
    intro r T hr hT'
    refine ⟨B, hB, ?_⟩
    filter_upwards [hcurv r T hr hT'] with i hi
    exact fun t ht x hx => (Real.sqrt_le_iff.mp (hi t ht x hx)).2
  obtain ⟨f, hf, P, maps, ⟨C, hcanonical⟩, hcomplete, hconn, htarget,
    V, N, hV, hsrc, φ, hφ, hmap, G, hG0, hGsol, ψ, hψ, hconv⟩ :=
    exists_ancient_pointed_flow_limit_of_local_curvature_and_pointedNashEntropy
      X D (fun i => (F i).S) (fun i => (F i).isSolution)
      (fun i => inferInstanceAs (CompactSpace (F i).M))
      (fun i => inferInstanceAs (ConnectedSpace (F i).M)) K hK
      (fun i => (hflow i).metric_local_extension) (fun _ => rfl)
      hwindowFull hcurvSq hT hNlower
  let g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M :=
    fun i => (F i).S.base.metric
  let W : ∀ (_ : ℕ) (i : ℕ), Opens (X.obj i).M := fun _ _ => ⊤
  let L := closedPointedFlowLimitOfAncientConvergence hf maps C hcanonical hcomplete hconn
    htarget V N hV hsrc (fun i => (F i).S.base.metric) W φ hφ hmap G hG0 hGsol hψ hconv
    (fun T hT' => ⟨B, hB.le, fun r hr => hcurv r T hr hT'⟩) (4 * R ^ 2) hT
  have hsource : ∀ k, ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-(4 * R ^ 2)) 0, ∀ x : W k i,
        (x : (X.obj i).M) ∈ riemannianClosedBallOf (X.obj i).metric
          (X.obj i).basepoint ((k + 1 : ℕ) : ℝ) →
            curvDerivNorm 0 ((g i t).restrictOpen (W k i)) x ≤ B := by
    intro k
    filter_upwards [hcurv ((k + 1 : ℕ) : ℝ) (4 * R ^ 2) (by positivity) hT] with i hi
    intro t ht x hx
    rw [curvDerivNorm_restrictOpen]
    change curvDerivNorm 0 ((F i).S.base.metric t) x.val ≤ B
    exact hi t ht x.val hx
  have hlimit := curvature_bound_of_ancient_pointed_flow_convergence hf maps C hcanonical
    hcomplete hconn V N hV W (fun k i t => ((F i).S.base.metric t).restrictOpen (W k i))
    G φ hφ hmap hψ (fun k A hA ε hε => hconv k A hA 2 ε hε)
    hT tendsto_const_nhds hsource
  have hlimitSq : ∀ t ∈ Icc (-(4 * R ^ 2)) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) ≤ B ^ 2 := by
    change ∀ t ∈ Icc (-(4 * R ^ 2)) 0, ∀ x : P.M,
      normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2
    intro t ht x
    have hb := (Real.sqrt_le_iff.mp (hlimit t ht x)).2
    change normSq0S (G t) x 4 (metricRm04 (G t) x) ≤ B ^ 2 at hb
    simpa only [metricRm04_apply] using hb
  obtain ⟨Phi, hPhi⟩ := stationary_euclidean_of_eventually_admitted_original_nash_convergence
    (fun i => (D i).carrier) hflow L K hK
    (hwindow _ hT) hlimitSq
    (b := 2 * R ^ 2) (τ := R ^ 2) (sq_pos_of_pos hR)
    (by nlinarith [sq_pos_of_pos hR]) (by ring_nf; exact le_rfl)
    (by convert hN using 1; ring_nf; rfl)
  have hloc : ∀ i b, 0 < b → b ∈ (D i).carrier →
      LocallySmoothOn (F i).S.base.metric (Icc 0 b) := by
    intro i b _ hb
    exact (hflow i).metric_local_extension.mono ((hinterval i).out (hzero i) hb)
  exact ⟨L.subseq, L.strictMono,
    eventually_isCurvatureRadius_of_stationary_euclidean_limit
      D F hzero hinterval hregular hloc L hR (by nlinarith [sq_nonneg R]) Phi hPhi⟩

/-- The normalized ORIGINAL radius-one sequence in the regularity proof
is impossible once actual source cylinder bounds and original Nash
convergence have been produced. The limit and rigidity inputs are all
derived by the preceding theorem. -/
theorem not_unit_curvatureRadius_of_original_nash_and_curvature
    (D : ℕ → RealTimeInterval) (F : ∀ i, PointedFlowData.{u, uE, uH} I (D i))
    [∀ i, CompactSpace (F i).M] [∀ i, ConnectedSpace (F i).M]
    (hzero : ∀ i, 0 ∈ (D i).carrier)
    (hinterval : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (F i).S.base.metric (D i).carrier)
    (K : ∀ i, KernelFunction (F i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (F i).S.base.metric (D i).carrier (K i))
    (hwindow : ∀ T : ℝ, 0 < T → ∀ᶠ i in atTop,
      Icc (-T) 0 ⊆ (D i).carrier)
    {B : ℝ} (hB : 0 < B)
    (hcurv : ∀ R T : ℝ, 0 < R → 0 < T → ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf ((F i).S.base.metric 0) (F i).basepoint R,
        curvDerivNorm 0 ((F i).S.base.metric t) x ≤ B)
    (hN : Tendsto (fun i => pointedNashEntropy (F i).S.base.metric (K i)
      (-16) 0 (F i).basepoint) atTop (𝓝 0))
    (hnormalized : ∀ i, curvatureRadius (F i).S (F i).basepoint 0 = 1) : False := by
  obtain ⟨f, _, hf⟩ := exists_subsequence_isCurvatureRadius_of_original_nash_and_curvature
    D F hzero hinterval hregular hflow K hK hwindow hB hcurv (R := 2) (by norm_num)
    (by norm_num; exact hN)
  obtain ⟨i, hi⟩ := hf.exists
  have hb := hi.le_radius
  change ENNReal.ofReal (2 : ℝ) ≤ curvatureRadius (F (f i)).S (F (f i)).basepoint 0 at hb
  rw [hnormalized] at hb
  norm_num at hb

end RicciFlow.Bamler.Regularity
