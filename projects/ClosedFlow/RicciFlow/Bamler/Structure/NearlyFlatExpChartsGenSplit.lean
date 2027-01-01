/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.NearlyFlatExpChartsProof

/-! # Exponential charts of nearly flat slices in dimension `n`

Proof of `NearlyFlatExpChartsStatementGen E n` (child 2 of `CentredPastFlatChartsGenSplit.lean`,
job J47), the dimension-`n` port of `nearlyFlatExpCharts` (`NearlyFlatExpChartsProof.lean:686`).

## The `n = 4` proof and what depends on the dimension

`NearlyFlatExpChartsProof.lean` (704 lines) has three parts:

* the analysis of the normal-coordinate coefficients `g_y - ⟪·,·⟫` on the model space `E`
  (`opNorm_le_of_symm_diag`, `intrinsicFrameMetric_diag_sub_le`, `pointedFrameMetric_jet_le`,
  `pointedFrameMetric_sub_innerE_le`, `pointedFrameMetric_flat`, lines 53–598): it never
  mentions `ℝ⁴` and only needs `NeZero (finrank E)`; reused unchanged;
* the pointed exponential `pointedExp` and its smoothness, centring and `1`-Lipschitz bound
  (lines 300–500), and the closed slices `slicePointed`, `sliceFrameMetric_flat`
  (lines 602–680): dimension-free, reused unchanged;
* the pull-back through a linear isometry `L : ℝ⁴ ≃ E` (`chart_iteratedFDeriv_le` :234,
  64 lines; `pointedChart_iteratedFDeriv_le` :504, 33 lines; `sliceExpChart` and its four
  lemmas :616–658, 45 lines) and the assembly `nearlyFlatExpCharts` (:686, 19 lines). These
  are the only places with `Fin 4`; they are ported below with `Fin n`.

The case `finrank E = 0` (`n = 0`) has no exponential map in the library (it needs
`NeZero (finrank E)`); there the constant chart `χᵢ = pᵢ` works, since `ℝ⁰ = {0}`.

No child is left open: the statement is proved outright for every `n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace NearlyFlatExp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## The chart metric through a linear isometry `ℝⁿ ≃ E` -/

/-- **The chart metric through a linear isometry** (port of `chart_iteratedFDeriv_le` with
`Fin n`). For `χ = exp_p ∘ L`, every derivative of `z ↦ g(dχ v, dχ w) - ⟪v, w⟫` at `x` is
bounded, for `|v|, |w| ≤ 1`, by the same derivative of the normal-coordinate coefficients
`g_y - ⟪·,·⟫` at `L x`. -/
theorem chart_iteratedFDeriv_le_gen [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (m : ℕ)
    (x v w : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (fun z => g.inner (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m
        (fun y => intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p y - innerE E) (L x)‖ := by
  have hsm := intrinsicFrame_smooth (I := 𝓘(ℝ, E)) g hEnorm p
  have hder : ∀ z u : EuclideanSpace ℝ (Fin n),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p) (L z)
          (L u) := by
    intro z u
    have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p) (L z) :=
      hsm.mdifferentiableAt (by simp)
    have hL : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
        (L : EuclideanSpace ℝ (Fin n) → E) z (L : EuclideanSpace ℝ (Fin n) →L[ℝ] E) :=
      L.hasFDerivAt.hasMFDerivAt
    have h := mfderiv_comp_apply z hF hL.mdifferentiableAt u
    rw [hL.mfderiv] at h
    exact h
  set Φ : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun y => intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p y - innerE E with hΦ
  have hfun : (fun z => g.inner (intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          (fun z => intrinsicFramedExp (I := 𝓘(ℝ, E)) g hEnorm p (L z)) z w) -
        inner ℝ v w) = (fun y => Φ y (L v) (L w)) ∘ L := by
    funext z
    rw [Function.comp_apply, hΦ]
    simp only [sub_apply, innerE_apply, L.inner_map_map]
    rw [intrinsicFrameMetric_apply, hder z v, hder z w]
  have hΦs : ContDiff ℝ ∞ Φ :=
    (contDiff_intrinsicFrameMetric (I := 𝓘(ℝ, E)) g hEnorm p).sub contDiff_const
  rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  have hΦv : ContDiff ℝ ∞ (fun y => Φ y (L v)) := hΦs.clm_apply contDiff_const
  calc ‖iteratedFDeriv ℝ m (fun y => Φ y (L v) (L w)) (L x)‖
      ≤ ‖L w‖ * ‖iteratedFDeriv ℝ m (fun y => Φ y (L v)) (L x)‖ :=
        norm_iteratedFDeriv_clm_apply_const (contDiff_infty.1 hΦv m).contDiffAt le_rfl
    _ ≤ 1 * (‖L v‖ * ‖iteratedFDeriv ℝ m Φ (L x)‖) := by
        rw [L.norm_map]
        exact mul_le_mul hw
          (norm_iteratedFDeriv_clm_apply_const (contDiff_infty.1 hΦs m).contDiffAt le_rfl)
          (norm_nonneg _) zero_le_one
    _ ≤ ‖iteratedFDeriv ℝ m Φ (L x)‖ := by
        rw [one_mul, L.norm_map]
        exact mul_le_of_le_one_left (norm_nonneg _) hv

/-- The chart metric of `exp_p ∘ L` against the pointed coefficients (port of
`pointedChart_iteratedFDeriv_le` with `Fin n`). -/
theorem pointedChart_iteratedFDeriv_le_gen [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (P : PointedRiemannianManifold.{u, uE, uE} (I := 𝓘(ℝ, E))) (hc : MetricComplete P)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (m : ℕ) (x v w : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace E P.M := P.charted
    letI : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
    ‖iteratedFDeriv ℝ m (fun z => P.metric.inner (pointedExp P hc (L z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => pointedExp P hc (L z)) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun z => pointedExp P hc (L z)) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun y => pointedFrameMetric P hc y - innerE E) (L x)‖ := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace E P.M := P.charted
  let _ : IsManifold 𝓘(ℝ, E) ∞ P.M := P.smooth
  let _ : IsManifold 𝓘(ℝ, E) 1 P.M :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle 𝓘(ℝ, E) P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle (I := 𝓘(ℝ, E))
  let _ : (y : P.M) → InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    P.riemInner (I := 𝓘(ℝ, E))
  let _ : IsContinuousRiemannianBundle E (fun y : P.M => TangentSpace 𝓘(ℝ, E) y) :=
    P.riemBundle_cont (I := 𝓘(ℝ, E))
  let _ : EMetricSpace P.M := P.emetricSpace (I := 𝓘(ℝ, E))
  let _ : CompleteSpace P.M := MetricComplete.complete (I := 𝓘(ℝ, E)) P hc
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) P.metric := fun y v => by
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) P.metric y v
  exact chart_iteratedFDeriv_le_gen P.metric hEnorm P.basepoint L m x v w hv hw

end NearlyFlatExp

/-! ## The exponential charts of the closed slices -/

namespace NearlyFlatExp

/-- The exponential chart `x ↦ exp_p(L x)` of the time-`T` slice, `L : ℝⁿ ≃ E`. -/
def sliceExpChartGen [NeZero (Module.finrank ℝ E)] {n : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (T : ℝ) (p : X.data.M) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) :
    EuclideanSpace ℝ (Fin n) → X.data.M :=
  fun x => pointedExp (slicePointed X T p) (slicePointed_complete X T p) (L x)

theorem sliceExpChartGen_zero [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) :
    sliceExpChartGen X T p L 0 = p := by
  change pointedExp (slicePointed X T p) (slicePointed_complete X T p) (L 0) = p
  rw [map_zero]
  exact pointedExp_zero (slicePointed X T p) (slicePointed_complete X T p)

theorem sliceExpChartGen_contMDiff [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (sliceExpChartGen X T p L) := by
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (pointedExp (slicePointed X T p) (slicePointed_complete X T p) : E → X.data.M) :=
    pointedExp_contMDiff (slicePointed X T p) (slicePointed_complete X T p)
  exact h.comp L.contDiff.contMDiff

theorem sliceExpChartGen_edist_le [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (x : EuclideanSpace ℝ (Fin n)) :
    riemannianEDistOf (X.data.S.base.metric T) p (sliceExpChartGen X T p L x) ≤
      ENNReal.ofReal ‖x‖ := by
  have h : riemannianEDistOf (X.data.S.base.metric T) p (sliceExpChartGen X T p L x) ≤
      ENNReal.ofReal ‖L x‖ :=
    pointedExp_edist_le (slicePointed X T p) (slicePointed_complete X T p) (L x)
  rwa [L.norm_map] at h

theorem sliceExpChartGen_metric_le [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (T : ℝ) (p : X.data.M)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (m : ℕ) (x v w : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (fun z => (X.data.S.base.metric T).inner (sliceExpChartGen X T p L z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (sliceExpChartGen X T p L) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (sliceExpChartGen X T p L) z w) -
        inner ℝ v w) x‖ ≤
      ‖iteratedFDeriv ℝ m (fun y => pointedFrameMetric (slicePointed X T p)
        (slicePointed_complete X T p) y - innerE E) (L x)‖ :=
  pointedChart_iteratedFDeriv_le_gen (slicePointed X T p) (slicePointed_complete X T p) L m x
    v w hv hw

end NearlyFlatExp

/-- **`n = 0`.** If `finrank E = 0`, the constant charts `χᵢ = pᵢ` work: `ℝ⁰ = {0}`, so both
vectors vanish and the pulled-back metric defect is identically `0`. -/
theorem nearlyFlatExpChartsGen_zero : NearlyFlatExpChartsStatementGen.{u} E 0 := by
  intro hdim X T p _
  have hE : Subsingleton E := Module.finrank_zero_iff.1 hdim
  refine ⟨fun i _ => p i, fun _ => rfl, fun _ => contMDiff_const, fun i x => ?_, ?_⟩
  · rw [riemannianEDistOf_self]
    exact zero_le
  · intro K _ m ε hε
    refine Eventually.of_forall fun i x _ v w _ _ => ?_
    have hT : ∀ a b : TangentSpace 𝓘(ℝ, E) (p i),
        ((X i).data.S.base.metric (T i)).inner (p i) a b = 0 := by
      intro a b
      have : Subsingleton (TangentSpace 𝓘(ℝ, E) (p i)) := hE
      rw [Subsingleton.elim a 0, map_zero]
      rfl
    have hv : v = 0 := Subsingleton.elim _ _
    simp only [hT]
    simp only [hv, inner_zero_left, sub_zero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hε.le

open NearlyFlatExp in
/-- **`NearlyFlatExpChartsStatementGen` for `n ≥ 1`.** The charts `χᵢ = exp_{pᵢ} ∘ ι`, with
`ι : ℝⁿ ≃ E` a fixed linear isometry and `exp` the intrinsic framed exponential of the closed
slice `(Mᵢ, g(Tᵢ))`, are smooth, centred, `1`-Lipschitz from `0`, and carry metrics
converging smoothly to the Euclidean metric on compact sets (port of `nearlyFlatExpCharts`). -/
theorem nearlyFlatExpChartsGen_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    NearlyFlatExpChartsStatementGen.{u} E n := by
  intro hdim X T p hdec
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact hn⟩
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr.symm
  refine ⟨fun i => sliceExpChartGen (X i) (T i) (p i) L, fun i => sliceExpChartGen_zero _ _ _ _,
    fun i => sliceExpChartGen_contMDiff _ _ _ _, fun i x => sliceExpChartGen_edist_le _ _ _ _ x,
    ?_⟩
  intro K hK m ε hε
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hR : 0 < max R0 0 + 1 := by have := le_max_right R0 0; linarith
  filter_upwards [sliceFrameMetric_flat X T p hdec hR m hε] with i hi x hx v w hv hw
  refine (sliceExpChartGen_metric_le (X i) (T i) (p i) L m x v w hv hw).trans (hi (L x) ?_)
  rw [mem_closedBall_zero_iff, L.norm_map]
  have hx' := hR0 hx
  rw [mem_closedBall_zero_iff] at hx'
  have := le_max_left R0 0
  linarith

/-- **`NearlyFlatExpChartsStatementGen` in every dimension** (child 2 of
`CentredPastFlatChartsGenSplit.lean`, port of the `n = 4` theorem `nearlyFlatExpCharts`). -/
theorem nearlyFlatExpChartsGen (n : ℕ) : NearlyFlatExpChartsStatementGen.{u} E n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact nearlyFlatExpChartsGen_zero
  · exact nearlyFlatExpChartsGen_of_ne_zero hn

/-- `nearlyFlatExpChartsGen_of_children`: the job's closer. No child is open, so it is the
theorem itself, recorded under the protocol's name for the coordinator's ledger. -/
theorem nearlyFlatExpChartsGen_of_children (n : ℕ) : NearlyFlatExpChartsStatementGen.{u} E n :=
  nearlyFlatExpChartsGen n

end RicciFlow.Bamler.Structure
