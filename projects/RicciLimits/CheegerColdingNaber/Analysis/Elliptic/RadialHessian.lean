/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LipschitzHessian
import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff

/-! Actual radial Caccioppoli bounds for harmonic Hessians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A compact outer ball and local harmonicity give an explicit interior Hessian
energy bound using the actual distance cutoff, including at its nonsmooth locus. -/
theorem integral_closedBall_hessian_energy_le_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) (o : M)
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hK : IsCompact (riemannianClosedBallOf g o R))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {U : Set M} (hU : IsOpen U) (hKU : riemannianClosedBallOf g o R ⊆ U)
    (hharm : ∀ x ∈ U, ΔG g ⟨u, hu⟩ x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianClosedBallOf g o R) (-κ)) :
    (∫ x in riemannianClosedBallOf g o (R / 2),
      normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      (16 / R ^ 2 + 8 * κ) * (∫ x in riemannianClosedBallOf g o R,
        normGradSqFun g u x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g o R
  let A := riemannianClosedBallOf g o (R / 2)
  let φ := radialDistanceCutoff g o R
  let L : ℝ≥0 := ⟨1 / R, by positivity⟩
  let e := normGradSqFun g u
  let H := fun x => normSq0S g x 2 (hessTensorAt g u x)
  have hAK : A ⊆ K := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hAcl : IsClosed A := isClosed_le (continuous_riemannianEDist g o) continuous_const
  have hAc : IsCompact A := hK.of_isClosed_subset hAcl hAK
  have hφK : tsupport φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (radialDistanceCutoff_eq_zero_of_not_mem_closedBall g o hR hn)
  have hφc : HasCompactSupport φ := hasCompactSupport_radialDistanceCutoff g o hR hK
  have hφ01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := radialDistanceCutoff_mem_Icc g o hR
  have hφlip : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    have hh := edist_radialDistanceCutoff_le g o hR x y
    have hL : ENNReal.ofReal (1 / R) = (L : ℝ≥0∞) := by
      change ENNReal.ofReal (L : ℝ) = (L : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rwa [hL] at hh
  have hφcont : Continuous φ := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hφlip
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x)
  have he : Continuous e := (normGradSqFun_contMDiff g hu).continuous
  have hφsqc : HasCompactSupport (fun x => φ x ^ 2) := by
    have hc : HasCompactSupport (φ * φ) := hφc.mul_right
    convert hc using 1
    ext x
    simp only [pow_two, Pi.mul_apply]
  have hφH : Integrable (fun x => φ x ^ 2 * H x) μ :=
    ((hφcont.pow 2).mul hH).integrable_of_hasCompactSupport hφsqc.mul_right
  have hφE : Integrable (fun x => φ x ^ 2 * e x) μ :=
    ((hφcont.pow 2).mul he).integrable_of_hasCompactSupport hφsqc.mul_right
  have hEi : Integrable (K.indicator e) μ :=
    (he.continuousOn.integrableOn_compact hK).integrable_indicator hK.isClosed.measurableSet
  have hHi : Integrable (A.indicator H) μ :=
    (hH.continuousOn.integrableOn_compact hAc).integrable_indicator hAcl.measurableSet
  have hφlower {x : M} (hx : x ∈ A) : (1 / 2 : ℝ) ≤ φ x := by
    have hd : (riemannianEDistOf g o x).toReal ≤ R / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    change (1 / 2 : ℝ) ≤ max 0 (1 - _ / R)
    apply le_trans _ (le_max_right _ _)
    have hh : (riemannianEDistOf g o x).toReal / R ≤ 1 / 2 :=
      (div_le_iff₀ hR).mpr (by linarith)
    linarith
  have hsmall : (∫ x in A, H x ∂μ) ≤ 4 * (∫ x, φ x ^ 2 * H x ∂μ) := by
    have hh := integral_mono hHi (hφH.const_mul 4) (fun x => by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        have hp := hφlower hx
        have hh : 1 ≤ 4 * φ x ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hh (normSq0S_nonneg g x 2 (hessTensorAt g u x))]
      · rw [indicator_of_notMem hx]
        have hH0 : 0 ≤ H x := normSq0S_nonneg g x 2 (hessTensorAt g u x)
        positivity)
    rwa [integral_indicator hAcl.measurableSet, integral_const_mul] at hh
  have hlarge : (∫ x, φ x ^ 2 * e x ∂μ) ≤ ∫ x in K, e x ∂μ := by
    have hh := integral_mono hφE hEi (fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hp := hφ01 x
        have hh : φ x ^ 2 ≤ 1 := by
          nlinarith [hp.1, hp.2, mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
        exact (mul_le_mul_of_nonneg_right hh (normGradSqFun_nonneg g u x)).trans_eq (one_mul _)
      · have hz : φ x = 0 := radialDistanceCutoff_eq_zero_of_not_mem_closedBall g o hR hx
        rw [indicator_of_notMem hx, hz]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, le_refl])
    rwa [integral_indicator hK.isClosed.measurableSet] at hh
  have hsupp : (∫ x in tsupport φ, e x ∂μ) ≤ ∫ x in K, e x ∂μ :=
    setIntegral_mono_set (he.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun x => normGradSqFun_nonneg g u x) (Eventually.of_forall hφK)
  have hb := integral_lipschitz_cutoff_hessian_energy_le_of_harmonic g hu hφlip hφ01 hφc
    hU (hφK.trans hKU) hharm (fun x hx v => hRic x (hφK hx) v)
  change (∫ x, φ x ^ 2 * H x ∂μ) ≤ 4 * (1 / R) ^ 2 * (∫ x in tsupport φ, e x ∂μ) +
    2 * κ * (∫ x, φ x ^ 2 * e x ∂μ) at hb
  have hb' := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hsupp (by positivity))
    (mul_le_mul_of_nonneg_left hlarge (by positivity)))
  calc
    _ ≤ 4 * (∫ x, φ x ^ 2 * H x ∂μ) := hsmall
    _ ≤ 4 * (4 * (1 / R) ^ 2 * (∫ x in K, e x ∂μ) + 2 * κ * (∫ x in K, e x ∂μ)) :=
      mul_le_mul_of_nonneg_left hb' (by norm_num)
    _ = _ := by dsimp only [K, e]; ring

/-- The radial Hessian estimate uses only local smoothness and harmonicity on an
open buffer of the outer ball. The original function is retained on both balls. -/
theorem integral_closedBall_hessian_energy_le_of_contMDiffOn_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) (o : M)
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hK : IsCompact (riemannianClosedBallOf g o R))
    {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hKU : riemannianClosedBallOf g o R ⊆ U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (riemannianClosedBallOf g o R) (-κ)) :
    (∫ x in riemannianClosedBallOf g o (R / 2),
      normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      (16 / R ^ 2 + 8 * κ) * (∫ x in riemannianClosedBallOf g o R,
        normGradSqFun g u x ∂riemannianVolumeMeasure I M g) := by
  let K := riemannianClosedBallOf g o R
  let A := riemannianClosedBallOf g o (R / 2)
  have hAK : A ⊆ K := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hAcl : IsClosed A := isClosed_le (continuous_riemannianEDist g o) continuous_const
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨hKU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hFV : ∀ x ∈ V, ΔG g ⟨F, hF⟩ x = 0 := by
    intro x hx
    have heq : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
    rw [← laplacian_levi_eq g hF x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
        (hu.contMDiffAt (hU.mem_nhds hx.1)) heq]
    exact hharm x hx.1
  have hgEq (x : M) (hx : x ∈ K) : normGradSqFun g F x = normGradSqFun g u x := by
    simp only [normGradSqFun_def, gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hHEq (x : M) (hx : x ∈ K) : hessTensorAt g F x = hessTensorAt g u x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by
      funext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hFu x hx)]
  have hb := integral_closedBall_hessian_energy_le_of_harmonic g o hR hκ hK hF
    hV hKV hFV hRic
  have hleft : (∫ x in A, normSq0S g x 2 (hessTensorAt g F x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hAcl.measurableSet
    intro x hx
    change normSq0S g x 2 (hessTensorAt g F x) = normSq0S g x 2 (hessTensorAt g u x)
    rw [hHEq x (hAK hx)]
  have hright : (∫ x in K, normGradSqFun g F x ∂riemannianVolumeMeasure I M g) =
      ∫ x in K, normGradSqFun g u x ∂riemannianVolumeMeasure I M g :=
    setIntegral_congr_fun hK.measurableSet hgEq
  rw [hleft, hright] at hb
  exact hb

end DifferentialGeometry
