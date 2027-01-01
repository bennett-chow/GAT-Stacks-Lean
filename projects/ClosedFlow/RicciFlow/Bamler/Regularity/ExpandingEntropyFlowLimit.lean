/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyInjectivity
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity
import RicciFlow.Pseudolocality.Compactness.FlatFlowLimit
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-!
# Closed flat limits from expanding original entropy scales

Original-reference pointed entropy and actual curvature on expanding source
cylinders produce base injectivity and one complete closed pointed flow limit.
A single explicit finite tail makes the original source window admissible.
All source metrics, basepoints and full kernels are retained on that tail.
No modified source flow or pre-existing limiting geometry is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Expanding original source cylinders with a uniform original-reference
entropy lower bound have a complete flat pointed flow limit on every fixed
closed backward slab. The explicit finite tail retains the original source
metrics and kernels; all limit data, source injectivity and completeness are
produced. No entropy convergence or limiting geometry is assumed. -/
theorem exists_closed_flat_limit_of_expanding_entropy
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, IsRicciFlowOn (g i) (J i))
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i t) y ≤ (R i)⁻¹ ^ 2)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℕ, (∀ i, 1 ≤ R (i + N)) ∧
      (∀ i, Icc (-2 * T) 0 ⊆ J (i + N)) ∧
      ∃ L : ClosedPointedFlowLimit (X.subseq (fun i => i + N))
          (fun i => g (i + N)) T hT,
        ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M, curvDerivNorm 0 (L.flow t) x = 0 := by
  obtain ⟨ι, hι, hinjectivity⟩ :=
    exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound I Y
  have hgood : ∀ᶠ i in atTop, 1 ≤ R i ∧ 2 * T ≤ R i ^ 2 ∧
      Icc (-(R i ^ 2)) 0 ⊆ J i ∧
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint ∧
      ∀ t ∈ Icc (-(R i ^ 2)) 0,
        ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
          curvDerivNorm 0 (g i t) y ≤ (R i)⁻¹ ^ 2 := by
    filter_upwards [hRinf.eventually_ge_atTop 1,
      hRinf.eventually_ge_atTop (Real.sqrt (2 * T)), hwindow, hN, hRm]
      with i h1 h2 hw hn hrm
    refine ⟨h1, ?_, hw, hn, hrm⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * T by positivity), Real.sqrt_nonneg (2 * T)]
  obtain ⟨N, htail⟩ := eventually_atTop.mp hgood
  have hall (i : ℕ) := htail (i + N) (Nat.le_add_left N i)
  let XN := X.subseq (fun i => i + N)
  let gN : ∀ i, ℝ → SmoothRiemannianMetric I (XN.obj i).M := fun i => g (i + N)
  let : ∀ i, CompactSpace (XN.obj i).M := fun i =>
    inferInstanceAs (CompactSpace (X.obj (i + N)).M)
  have hadmitted (i : ℕ) : Icc (-(2 * T)) 0 ⊆ J (i + N) := by
    intro t ht
    exact (hall i).2.2.1 ⟨by linarith [(hall i).2.1, ht.1], ht.2⟩
  have hcomplete (i : ℕ) : RiemannianMetricComplete (XN.obj i).metric :=
    RiemannianMetricComplete.of_compact _
  have hinj (i : ℕ) : ENNReal.ofReal ι ≤
      Geometry.Riemannian.intrinsicInjectivityRadiusOf
        (XN.obj i).metric (hcomplete i) (XN.obj i).basepoint := by
    have hgap : -(R (i + N) ^ 2) < (0 : ℝ) := neg_neg_of_pos (sq_pos_of_pos (hR _))
    let D := RealTimeInterval.closed (-(R (i + N) ^ 2)) 0 hgap.le
    let S : SolutionOn (I := I) (M := (X.obj (i + N)).M) D :=
      { base.metric := g (i + N) }
    have hS : IsSolutionOn S :=
      ((hflow (i + N)).mono (hall i).2.2.1).isSolutionOn (uniqueDiffOn_Icc hgap)
    have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn
      (hflow (i + N)).metric_local_extension (hall i).2.2.1
    have he := hinjectivity (X.obj (i + N)).M S hS
      (hK (i + N) _ _ hgap (hall i).2.2.1) hg
      (fun _ ht => ht) (fun _ ht => ht) 0 (R (i + N))
      (X.obj (i + N)).basepoint (hR _) (by simp only [zero_sub, le_refl]) le_rfl
      (by simpa only [zero_sub, S, SolutionOn.family] using! (hall i).2.2.2.1)
      ((hall i).2.2.2.2 0 ⟨neg_nonpos.mpr (sq_nonneg _), le_rfl⟩)
    have he' : InjOn (expMap (XN.obj i).metric (XN.obj i).basepoint)
        {v : TangentSpace I (XN.obj i).basepoint |
          Real.sqrt ((XN.obj i).metric.inner (XN.obj i).basepoint v v) <
            ι * R (i + N)} := by
      simpa only [S, SolutionOn.family, hterminal] using! he
    have hrad : ENNReal.ofReal (ι * R (i + N)) ≤
        Geometry.Riemannian.intrinsicInjectivityRadiusOf
          (XN.obj i).metric (hcomplete i) (XN.obj i).basepoint := by
      apply RicciFlow.Geometry.Exponential.le_intrinsicInjectivityRadiusOf_of_expMap_injOn
      exact he'.mono (fun v hv =>
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mp hv)
    exact (ENNReal.ofReal_le_ofReal (by nlinarith [(hall i).1])).trans hrad
  have hshift : Tendsto (fun i : ℕ => i + N) atTop atTop :=
    (show StrictMono (fun i : ℕ => i + N) from
      fun _ _ hij => Nat.add_lt_add_right hij N).tendsto_atTop
  have hrad : Tendsto (fun i => R (i + N) / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) (hRinf.comp hshift)
  have hbound : Tendsto (fun i => (R (i + N))⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using!
      (tendsto_inv_atTop_zero.comp (hRinf.comp hshift)).pow 2
  have hcurv (i : ℕ) (t : ℝ) (ht : t ∈ Icc (-(2 * T)) 0)
      (x : (XN.obj i).M)
      (hx : x ∈ riemannianClosedBallOf (XN.obj i).metric
        (XN.obj i).basepoint (R (i + N) / 2)) :
      curvDerivNorm 0 (gN i t) x ≤ (R (i + N))⁻¹ ^ 2 := by
    apply (hall i).2.2.2.2 t ⟨by linarith [ht.1, (hall i).2.1], ht.2⟩ x
    rw [hterminal]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hR _)).mpr (by linarith [hR (i + N)]))
  obtain ⟨f, hf, P, F, ⟨C, hcanonical⟩, hPc, hconn, htarget,
    V, m, hV, hmono, hcover, hsrc, φ, hφ, hmap, G, hG0, hGsol, hGc, hflat, hconv⟩ :=
    exists_complete_flat_limit_of_expanding_curvature_balls XN hcomplete
      (show 0 < 2 * T by positivity) hι gN
      (fun i => (hflow (i + N)).mono (hadmitted i)) (fun i => hterminal (i + N))
      (fun i => R (i + N) / 2) hrad hinj (fun i => (R (i + N))⁻¹ ^ 2) hbound hcurv
  have htime : -(2 * T) / 2 = -T := by ring
  simp only [htime] at hGc hflat hconv
  have hGsol' : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.closed (-T) 0 (by linarith))) := by
    apply isSolutionOn_timeRestrict hGsol
    · intro t ht
      change t ∈ Icc (-(2 * T / 2)) 0
      change t ∈ Icc (-T) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
    · intro t ht
      change t ∈ Ioo (-(2 * T / 2)) 0
      change t ∈ Ioo (-T) 0 at ht
      constructor <;> linarith [ht.1, ht.2]
  let L : ClosedPointedFlowLimit XN gN T hT :=
    { subseq := f
      strictMono := hf
      space := P
      maps := F
      metricConvergence := C
      canonical := hcanonical
      complete := hPc
      connected := hconn
      captures := htarget
      domain := V
      tail := m
      domain_eq_ball := hV
      monotone := hmono
      covers := hcover
      in_source := hsrc
      localMap := φ
      localDiffeomorph := hφ
      localMap_eq := hmap
      flow := G
      terminal := hG0
      solution := hGsol'
      slice_complete := hGc
      converges := hconv }
  refine ⟨N, fun i => (hall i).1, ?_, L, hflat⟩
  intro i t ht
  apply hadmitted i
  simpa only [neg_mul] using ht

end RicciFlow.Bamler.Regularity
