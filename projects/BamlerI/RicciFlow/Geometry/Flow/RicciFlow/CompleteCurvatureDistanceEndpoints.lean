/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CompleteCurvatureDistanceBound
import RicciFlow.Analysis.Heat.Evolving.MetricSmoothRestriction
import RicciFlow.Analysis.Parabolic.ContinuousEndpoints

/-!
# Complete local curvature estimates with only open-slab equations

First apply the estimate on strictly contained slabs. The same explicit
cutoff function and constants are used on every such slab, so continuity
recovers the included terminal slice without extending the Ricci flow.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The global weighted estimate includes both faces; the equation is required
only in the open slab. -/
theorem curvatureNormSq_complete_distance_cutoff_bound_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w Q A Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (S.base.metric t)) (O : M)
    (hinit : ∀ x ∈ riemannianBallOf (S.base.metric 0) O (2 * w),
      nablaKRm04NormSqIntrinsic S 0 0 x ≤ A)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (S.base.metric t) O (2 * w),
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) ≤ Q) :
    let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
      (Module.finrank ℝ E : ℝ) ^ 2 * Q * R
    let ε := Csq / w ^ 2 + Analysis.CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
    ∀ t ∈ Icc 0 T, ∀ x,
      Analysis.CutoffProfile.value
          ((riemannianEDistOf (S.base.metric t) O x).toReal / w) ^ 2 *
        nablaKRm04NormSqIntrinsic S 0 t x ≤
        Real.exp ((rmTowerCost (Module.finrank ℝ E) 0 * Q) * t) *
          (A + (18 * ε * Q ^ 2) * t) := by
  let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
    (Module.finrank ℝ E : ℝ) ^ 2 * Q * R
  let ε := Csq / w ^ 2 + Analysis.CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
  let f := fun t x => Analysis.CutoffProfile.value
    ((riemannianEDistOf (S.base.metric t) O x).toReal / w) ^ 2 *
      nablaKRm04NormSqIntrinsic S 0 t x
  let v := fun t : ℝ => Real.exp ((rmTowerCost (Module.finrank ℝ E) 0 * Q) * t) *
    (A + (18 * ε * Q ^ 2) * t)
  have hinterior (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) : f t x ≤ v t := by
    let τ := (t + T) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith [ht.1]
    have hτT : τ < T := by dsimp [τ]; linarith [ht.2]
    have htτ : t ≤ τ := by dsimp [τ]; linarith [ht.2]
    have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT.le
    have hh := curvatureNormSq_complete_distance_cutoff_bound S hS hτ hR hRw hQ hA hCsq hsq
      (hsub.trans hslab) (fun s hs => hreg ⟨hs.1, hs.2.trans_lt hτT⟩)
      (fun s hs => hcomplete s (hsub hs)) O hinit (fun s hs => hcap s (hsub hs))
    exact hh t ⟨ht.1, htτ⟩ x
  have hd : ContinuousOn (fun p : ℝ × M =>
      (riemannianEDistOf (S.base.metric p.1) O p.2).toReal) (Icc 0 T ×ˢ univ) :=
    ENNReal.continuousOn_toReal.comp
      (Geometry.Riemannian.continuousOn_riemannianEDistOf S.base.metric ordConnected_Icc
        (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O)
      (fun _ _ => riemannianEDistOf_ne_top _ _ _)
  have hnorm : ContinuousOn (fun p : ℝ × M => nablaKRm04NormSqIntrinsic S 0 p.1 p.2)
      (Icc 0 T ×ˢ univ) := by
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
      hS.continuousOn_rmNormSq.mono (prod_mono hslab subset_rfl)
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Icc 0 T ×ˢ univ) :=
    ((Analysis.CutoffProfile.contDiff.continuous.comp_continuousOn
      (hd.div_const w)).pow 2).mul hnorm
  have hv : Continuous v := by dsimp [v]; fun_prop
  change ∀ t ∈ Icc 0 T, ∀ x, f t x ≤ v t
  exact RicciFlow.Analysis.Parabolic.le_on_closed_slab_of_Ico hT hf
    (hv.comp continuous_fst).continuousOn hinterior

/-- The actual moving-ball estimate with both closed endpoints and only
open-slab regularity for the Ricci-flow equation. -/
theorem curvatureNormSq_complete_bound_on_distance_ball_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w Q A Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (S.base.metric t)) (O : M)
    (hinit : ∀ x ∈ riemannianBallOf (S.base.metric 0) O (2 * w),
      nablaKRm04NormSqIntrinsic S 0 0 x ≤ A)
    (hcap : ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianBallOf (S.base.metric t) O (2 * w),
      Real.sqrt (nablaKRm04NormSqIntrinsic S 0 t x) ≤ Q) :
    let B := 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
      (Module.finrank ℝ E : ℝ) ^ 2 * Q * R
    let ε := Csq / w ^ 2 + Analysis.CutoffProfile.derivBound * (B / w + 1 / w ^ 2)
    ∀ t ∈ Icc 0 T, ∀ x ∈ riemannianClosedBallOf (S.base.metric t) O w,
      nablaKRm04NormSqIntrinsic S 0 t x ≤
        Real.exp ((rmTowerCost (Module.finrank ℝ E) 0 * Q) * t) *
          (A + (18 * ε * Q ^ 2) * t) := by
  have hb := curvatureNormSq_complete_distance_cutoff_bound_Icc S hS hT hR hRw hQ hA hCsq hsq
    hslab hreg hcomplete O hinit hcap
  dsimp only at hb ⊢
  intro t ht x hx
  have hh := hb t ht x
  have hchi : Analysis.CutoffProfile.value
      ((riemannianEDistOf (S.base.metric t) O x).toReal / w) = 1 :=
    Analysis.CutoffProfile.one_of_le_one ((div_le_one (hR.trans_le hRw)).mpr
      (ENNReal.toReal_le_of_le_ofReal (hR.trans_le hRw).le hx))
  simpa only [hchi, one_pow, one_mul] using hh

end DifferentialGeometry.PDE.RicciFlow
