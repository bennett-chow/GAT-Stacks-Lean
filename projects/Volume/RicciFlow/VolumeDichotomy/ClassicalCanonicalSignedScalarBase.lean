/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedScalarBaseIntegral
import RicciFlow.VolumeDichotomy.ScalarBase

/-! # The canonical scalar-base weight and Gaussian inequality

The exterior pointwise reaction sign is separated from the canonical
curvature/moment/cutoff analysis. Source: VolumeDichotomy02.tex, §3,
lem:tail and eq:scalar-base.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

open DifferentialGeometry.Integral.DivergenceTheorem
/-- Assemble the actual smooth tail weight, boundary-flux limit, transpose
identity and scalar-base inequality. The only remaining sign input is the
pointwise high-scalar reaction conclusion on the true tail support. -/
theorem CandidateCanonicalLimitWitness.signed_scalar_base_estimate_of_exterior_sign
    (hball : LiWangBallMomentStatement g f) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhpos : ∀ s, 0 < h s)
    {c : ℝ} (hc : 0 < c) (htail : ∀ s ≥ 3, h s = c * s ^ (-p))
    (hsign : ∃ F : ℝ, ∀ x, F ≤ f x → 4 < metricScalarAt g x →
      metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) →
      ∀ T : ℝ, 4 ≤ T → scalarWeightDensity g f h T x ≤ 0) :
    ∃ U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ScalarBaseEstimate g f p h U := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨m,_,_,_,hm,_,_,_,hfloor,_⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  obtain ⟨A,hA,hq⟩ := W.signed_scalar_quotients_on_tail_support hdim hzero κ hcompare h17 hmin
    hexclude hm hfloor
  have hpos (x : M) := hm.trans_le (hfloor x)
  have hSf (x : M) : metricScalarAt g x ≤ f x := by
    linarith [hn.2.2 x, normGradSqFun_nonneg g f x]
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  obtain ⟨ξ, K, hK, hξ, hcut⟩ :=
    exists_scalar_cutoff_with_contraction_bound hn hdim hpos hA hq
  have hsupp (x : M) (hx : ξ x ≠ 0) : metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) := by
    by_contra! hz
    exact hx ((hξ x).trans (scalarTailCutoff_zero
      ((le_div_iff₀ (Real.sqrt_pos.mpr (by linarith [hf x]))).mpr hz.le)))
  have hξabs (x : M) : |ξ x| ≤ 1 := by
    rw [hξ, abs_of_nonneg (scalarTailCutoff_mem _).1]
    exact (scalarTailCutoff_mem _).2
  have hgrad (x : M) (hx : ξ x ≠ 0) :
      normGradSqFun g (metricScalarAt g) x ≤ A * metricScalarAt g x^3 :=
    (div_le_iff₀ (pow_pos (hpos x) 3)).mp ((le_abs_self _).trans (hq x (Or.inl (hsupp x hx))).2.1)
  have hLW := liWangMoment_of_ballMoment g f hn hdim hball
  have hmom := integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hfloor
  obtain ⟨F,hFsign⟩ := hsign
  have hnonpos (x : M) (hx : F ≤ f x) (hs : 4 < metricScalarAt g x) (hz : 0 < ξ x)
      (T : ℝ) (hT : 4 ≤ T) : scalarWeightDensity g f h T x ≤ 0 :=
    hFsign x hx hs (hsupp x hz.ne') T hT
  obtain ⟨H, hH, hj⟩ := bounded_scalar_multiplier_jets hh hp.le htail
  obtain ⟨D, hD, hdens⟩ := W.signed_scalar_base_integral hdim hzero κ hcompare h17 hmin
    hexclude hLW hm hfloor hp hp1 hc.le h hh htail ξ hξ hq ⟨F, hnonpos⟩
  let U := gluedScalarBaseWeight g ξ h hh
  have hu (x : M) : U x = scalarTailWeight h (metricScalarAt g x) (f x) := by
    change ξ x * (h (metricScalarAt g x) * halfScalarWeight g x) + (1-ξ x) = _
    rw [halfScalarWeight_apply, hξ, scalarTailWeight]
    ring
  obtain ⟨lo, hi, hlo, hhi, ha⟩ := scalarAmplitude_bounds hh.continuous hhpos hp1.le hm hc htail
  have hw : WeightBounds (metricScalarAt g) (U : M → ℝ) p (min lo 1) (max hi 1) := by
    have hboth (x : M) := scalarTailWeight_bounds (f := f x) ha (hpos x).le (hfloor x)
    exact ⟨hp, hp1, lt_min hlo zero_lt_one, hhi.trans_le (le_max_left _ _),
      fun x => (hu x).symm ▸ (hboth x).1, fun x => (hu x).symm ▸ (hboth x).2⟩
  refine ⟨U, hu, ⟨_, _, hw⟩, ?_, ξ, hξ, D, hD, ?_⟩
  · obtain ⟨J, hJ, hout⟩ := mem_cocompact.mp
      ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop 15)
    refine ⟨J, hJ, ?_⟩
    intro x hx hs
    have hlarge : 15 < f x := hout hx
    exact (hu x).trans (scalarTailWeight_eq_amplitude (hf x)
      (hs.trans (Real.le_sqrt_of_sq_le (by linarith))))
  intro T hT
  have h1 : 1 ≤ T := by linarith
  obtain ⟨hiD, hiLow, hest⟩ := hdens T hT
  obtain ⟨hiU, _, hiSU, hifU⟩ := calibration_integrability_of_weightBounds hn hLW hm hfloor
    U.contMDiff.continuous hw h1
  let S := scalarCurvatureMap g
  let b := scalarTailFluxCoefficient g ξ h hh
  have heqb : (b : M → ℝ) = fun x => ξ x * (S x/2) * deriv h (S x) := by
    funext x
    change ξ x * halfScalarWeight g x * deriv h (metricScalarAt g x) = _
    rw [halfScalarWeight_apply]
    rfl
  have hflux := scalar_tail_boundary_flux_tendsto_zero hn ξ h hh hA.le hH.le
    (fun x => (hpos x).le) hξabs (fun x => (hj _ (hpos x).le).2.1) hgrad T (hmom 3 h1)
  have hpt := calibrationOperator_gluedScalarBaseWeight g f ξ h hh T
  have htD := transposePairing_eq_integral_density_of_boundary_limit hn hdim U S b
    (scalarBaseDensity g f ξ h T) T hpt hiU hifU hiSU hiD
    (by rw [heqb]; exact hflux.1) (by rw [heqb]; exact hflux.2)
  let L := max A K
  have hL : 0 ≤ L := hA.le.trans (le_max_left _ _)
  have hgL (x : M) (hz : ξ x ≠ 0) :
      normGradSqFun g (metricScalarAt g) x ≤ L * metricScalarAt g x^3 :=
    (hgrad x hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hpos x).le _))
  have hlL (x : M) (hz : ξ x ≠ 0) :
      |laplacian (LeviCivita g) g (metricScalarAt g) x| ≤ L * (1 + f x)^2 := by
    have hb := (hq x (Or.inl (hsupp x hz))).1
    rw [scalarLaplacianRatio, abs_div, abs_sq] at hb
    exact ((div_le_iff₀ (sq_pos_of_pos (hpos x))).mp hb).trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (hpos x).le (by linarith [hSf x]) 2)
        (sq_nonneg _) hL)
  have hcL (x : M) := (hcut x).trans (mul_le_mul_of_nonneg_right (le_max_right A K)
    (pow_nonneg (by linarith [hf x] : 0 ≤ 1 + f x) 3))
  have hdiv := integrable_scalar_tail_divergence hn ξ b h hh (fun x => congrFun heqb x)
    hL hH.le (fun x => (hpos x).le) hξabs (fun x => (hj _ (hpos x).le).2.1)
    (fun x => (hj _ (hpos x).le).2.2) hgL hlL hcL T (hmom 4 h1)
  have hiQ : Integrable (fun x => calibrationOperator g f U x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
    apply (hiD.sub (hdiv.const_mul 2)).congr
    filter_upwards with x
    rw [hpt]
    let w := gaussianWeight (f : M → ℝ) T x
    let div := gaussianWeightedDivergence g f T
      ((b : M → ℝ) • fun y => gradientFun g (metricScalarAt g) y) x
    change scalarBaseDensity g f ξ h T x * w - 2 * (div * w) =
      (scalarBaseDensity g f ξ h T x - 2 * div) * w
    ring
  have he := integral_calibrationOperator_eq_transposePairing hn hdim U T hiQ hiU hifU hiSU
  exact ⟨hflux.2, hiQ, hiLow, he, he.trans htD, (he.trans htD).le.trans hest⟩

end RicciFlow.VolumeDichotomy
