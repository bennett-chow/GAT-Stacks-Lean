/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CompleteDistanceDissipationCutoff
import RicciFlow.Geometry.Flow.RicciFlow.CurvatureLocalized
import DifferentialGeometry.Geometry.Curvature.Bounds.QuadraticForm

/-!
# A complete-manifold curvature-square estimate on actual moving balls

The outer curvature cap is explicit and is intended to come from point
selection. This lemma does not claim pseudolocality. Its useful content is
the uniform quantitative dependence on the initial curvature and a boundary
error which vanishes as the outer radius increases.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Quantitative forward propagation of a small initial curvature-square
bound through a point-selected outer region. The initial slice is included. -/
theorem curvatureNormSq_complete_distance_cutoff_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w Q A Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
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
  have hw : 0 < w := hR.trans_le hRw
  let K := (Module.finrank ℝ E : ℝ) ^ 2 * Q
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hQ
  have hRic : ∀ t ∈ Icc 0 T, ∀ y,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v := by
    intro t ht y hy v
    have hy' : y ∈ riemannianBallOf (S.base.metric t) O (2 * w) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hs := hcap t ht y hy'
    have hn := nablaKRm04NormSqIntrinsic_nonneg S 0 t y
    have hsq' := Real.sq_sqrt hn
    have hb : normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ Q ^ 2 := by
      change nablaKRm04NormSqIntrinsic S 0 t y ≤ Q ^ 2
      nlinarith [Real.sqrt_nonneg (nablaKRm04NormSqIntrinsic S 0 t y)]
    have hr := ricci_quadratic_form_bound_of_solution_curvature_bound S y v hb
    rw [Real.sqrt_sq hQ] at hr
    exact (le_abs_self _).trans hr
  obtain ⟨cut, hchi, _, hzero⟩ := exists_complete_distance_dissipation_cutoff S hS hT hR hRw
    hK hCsq hsq hslab hreg hcomplete O hRic
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) (hx : 0 < cut.chi t x) :
      x ∈ riemannianBallOf (S.base.metric t) O (2 * w) := by
    by_contra hn
    rw [hzero t ht x hn] at hx
    exact lt_irrefl 0 hx
  have hinit' : ∀ x, cut.chi 0 x ^ 2 * nablaKRm04NormSqIntrinsic S 0 0 x ≤ A := by
    intro x
    by_cases hx : x ∈ riemannianBallOf (S.base.metric 0) O (2 * w)
    · have hr := cut.range 0 ⟨le_rfl, hT.le⟩ x
      have hc : cut.chi 0 x ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
      have hm := mul_le_mul_of_nonneg_right hc
        (nablaKRm04NormSqIntrinsic_nonneg S 0 0 x)
      apply le_trans _ (hinit x hx)
      simpa only [one_mul] using hm
    · rw [hzero 0 ⟨le_rfl, hT.le⟩ x hx, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      exact hA
  have hb := curvatureNormSq_localized_bound S hS hT hQ hA hslab hreg cut hinit'
    (fun t ht x hx => hcap t ht x (hpos t ht x hx))
  dsimp only
  intro t ht x
  have hh := hb t ht x
  rw [hchi] at hh
  exact hh

/-- Quantitative forward propagation of a small initial curvature-square
bound through a point-selected outer region. The initial slice is included. -/
theorem curvatureNormSq_complete_bound_on_distance_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R w Q A Csq : ℝ} (hT : 0 < T) (hR : 0 < R) (hRw : R ≤ w)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hCsq : 0 ≤ Csq)
    (hsq : ∀ z, deriv Analysis.CutoffProfile.value z ^ 2 ≤
      Csq * Analysis.CutoffProfile.value z)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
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
  have hb := curvatureNormSq_complete_distance_cutoff_bound S hS hT hR hRw hQ hA hCsq hsq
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
