/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicStationarity

import HarmonicMaps.Geometry.Riemannian.LocalSquaredDistance
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceSmoothness
import HarmonicMaps.Geometry.Riemannian.RadialProfiles


/-!
# Actual local radial virial tests for intrinsic stationary maps

Source: Chapter3, `l:stationary:local_radial_tests`, and Chapter4,
`l:stationary:local_radial_hessian_error`, in the complete working V154 manuscript.

The prescribed-ball engine retains an explicit quadratic Hessian error; its
sectional-curvature corollary derives that error as K^2 * r^2 on the smaller
closed ball. The qualitative local-radius theorem remains a thin specialization.
Original weak gradients and metric volume are retained without source completeness.
These smooth-profile estimates are not yet a monotonicity formula.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- On a prescribed ball with a genuine smooth squared-distance potential,
all compact radial profiles satisfy the actual weak-stationary virial bound. -/
theorem IsIntrinsicDomainStationary.abs_integral_radial_virial_le
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {R r ε : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    (heik : ∀ q ∈ riemannianBallOf g p R,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (hr : 0 < r) (hrR : r < R) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ s, 1 / 2 ≤ s → φ s = 0)
    (herr : ∀ x ∈ riemannianClosedBallOf g p r, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ ε * g.inner x v v) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
    let c := fun q => deriv φ (f q / r ^ 2) / r ^ 2
    let V := (riemannianBallOf g p R).indicator (fun x =>
      (((Module.finrank ℝ E : ℝ) - 2) * φ (f x / r ^ 2) + 2 * c x * f x) *
          weakIntrinsicEnergyDensity hu x -
        2 * c x * ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2)
    Integrable V (riemannianVolumeMeasure I M g) ∧
      |∫ x, V x ∂riemannianVolumeMeasure I M g| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * ε *
          ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  classical
  have hR : 0 < R := hr.trans hrR
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
  let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
  let c := fun q => deriv φ (f q / r ^ 2) / r ^ 2
  have hrc := hRc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p r)
    (riemannianClosedBallOf_mono g p hrR.le)
  obtain ⟨hη, hηc, hs, hgrad⟩ := contMDiff_radialProfile_zeroExtension g p hr hrR hrc hf hφ hzero
  have hU : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsU : tsupport η ⊆ riemannianBallOf g p R := by
    intro x hx
    exact (hs hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  have hv := h.abs_integral_virial_le hη hηc hU hsU hf (fun x hx => herr x (hs hx))
  have hd (x : M) (hx : x ∈ riemannianBallOf g p R) (v : TangentSpace I x) :
      mvfderiv I η x v = c x * mvfderiv I f x v := by
    rw [← gradFun_metricDual_mvfderiv, hgrad x hx, map_smul, smul_apply, smul_eq_mul,
      gradFun_metricDual_mvfderiv]
  have heq (x : M) :
      (((Module.finrank ℝ E : ℝ) - 2) * η x + mvfderiv I η x (gradFun g f x)) *
          weakIntrinsicEnergyDensity hu x -
        2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) * mvfderiv I f x ((hu a).weakGrad x) =
      (riemannianBallOf g p R).indicator (fun y =>
        (((Module.finrank ℝ E : ℝ) - 2) * φ (f y / r ^ 2) + 2 * c y * f y) *
            weakIntrinsicEnergyDensity hu y -
          2 * c y * ∑ a, (mvfderiv I f y ((hu a).weakGrad y)) ^ 2) x := by
    by_cases hx : x ∈ riemannianBallOf g p R
    · have he : mvfderiv I f x (gradFun g f x) = 2 * f x := by
        rw [← gradFun_metricDual_mvfderiv]
        exact heik x hx
      rw [indicator_of_mem hx, show η x = φ (f x / r ^ 2) from indicator_of_mem hx _,
        hd x hx, he]
      simp only [hd x hx]
      have hsum : (∑ a, c x * mvfderiv I f x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x)) =
          c x * ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hsum]
      ring
    · have hn : x ∉ tsupport η := fun hx' => hx (hsU hx')
      have hnearη : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hn
      have hDη : mvfderiv I η x = 0 := by
        unfold mvfderiv
        rw [hnearη.mfderiv_eq, mfderiv_const]
        simp only [ContinuousLinearMap.comp_zero]
      simp only [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hn,
        hDη, zero_apply, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
  refine ⟨hv.1.congr (Eventually.of_forall heq), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall heq)]
  exact hv.2


/-- Every center has a local actual metric-ball window supporting all smooth
radial virial tests, with the original weak gradients and metric volume. The
Hessian error remains an explicit geometric hypothesis at the chosen scale. -/
theorem IsIntrinsicDomainStationary.exists_pos_radial_virial_window
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {O : Set M} (hO : O ∈ 𝓝 p) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    ∃ R : ℝ, 0 < R ∧ IsCompact (riemannianClosedBallOf g p R) ∧
      riemannianClosedBallOf g p R ⊆ O ∧
      ∀ (r : ℝ), 0 < r → r < R → ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∀ s, 1 / 2 ≤ s → φ s = 0) → ∀ (ε : ℝ),
      (∀ x ∈ riemannianClosedBallOf g p r, ∀ v : TangentSpace I x,
        |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) →
      let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
      let c := fun q => deriv φ (f q / r ^ 2) / r ^ 2
      let V := (riemannianBallOf g p R).indicator (fun x =>
        (((Module.finrank ℝ E : ℝ) - 2) * φ (f x / r ^ 2) + 2 * c x * f x) *
            weakIntrinsicEnergyDensity hu x -
          2 * c x * ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2)
      Integrable V (riemannianVolumeMeasure I M g) ∧
        |∫ x, V x ∂riemannianVolumeMeasure I M g| ≤
          ((Module.finrank ℝ E : ℝ) + 2) * ε *
            ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  classical
  obtain ⟨R, hR, hRc, hRO, hf, heik⟩ :=
    exists_pos_isCompact_closedBall_squaredDistance_potential g p hO
  dsimp only
  refine ⟨R, hR, hRc, hRO, ?_⟩
  intro r hr hrR φ hφ hzero ε herr
  exact h.abs_integral_radial_virial_le p hRc hf heik hr hrR φ hφ hzero herr

/-- The prescribed-ball radial virial error is controlled by sectional
curvature, with its original gradients, volume, and radius. -/
theorem IsIntrinsicDomainStationary.abs_integral_radial_virial_le_of_sectional_bound
    [ConnectedSpace M]
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K R r : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (Geometry.Riemannian.Exponential.expMap g p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hr : 0 < r) (hrR : r < R) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ s, 1 / 2 ≤ s → φ s = 0) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    let η := (riemannianBallOf g p R).indicator (fun q => φ (f q / r ^ 2))
    let c := fun q => deriv φ (f q / r ^ 2) / r ^ 2
    let V := (riemannianBallOf g p R).indicator (fun x =>
      (((Module.finrank ℝ E : ℝ) - 2) * φ (f x / r ^ 2) + 2 * c x * f x) *
          weakIntrinsicEnergyDensity hu x -
        2 * c x * ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2)
    Integrable V (riemannianVolumeMeasure I M g) ∧
      |∫ x, V x ∂riemannianVolumeMeasure I M g| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * (K ^ 2 * r ^ 2) *
          ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  have hR : 0 < R := hr.trans hrR
  have hf := Geometry.Riemannian.Exponential.contMDiffOn_squaredDistance_of_isCompact_closedBall
    g p hR hRc hsmall hinj hsec
  have heik :=
    Geometry.Riemannian.Exponential.inner_gradient_squaredDistance_of_isCompact_closedBall
    g p hR hRc hsmall hinj hsec
  simp only [gradient_eq_gradFun] at heik
  apply h.abs_integral_radial_virial_le p hRc hf heik hr hrR φ hφ hzero
  intro x hx v
  have hxR : x ∈ riemannianBallOf g p R :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  have hb :=
    Geometry.Riemannian.Exponential.abs_squaredDistance_hess_sub_inner_le_of_isCompact_closedBall
    g p hR hRc hsmall hinj hsec hxR v
  apply hb.trans
  have hdist : (riemannianEDistOf g p x).toReal ≤ r := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rwa [ENNReal.toReal_ofReal hr.le] at hle
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ENNReal.toReal_nonneg hr.le).mpr hdist) (sq_nonneg K))
    (metric_inner_self_nonneg g x v)


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
