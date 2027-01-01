/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedQuotients
import RicciFlow.VolumeDichotomy.ScalarTailSupport
import RicciFlow.VolumeDichotomy.ScalarTailTransitionBounds

/-! # Canonical scalar-tail derivative and integrated cutoff bounds

The quotient estimate on the actual scalar-scale end is extended over the
compact potential core by properness. Native cutoff integration is reused.
Source: VolumeDichotomy02.tex, §3, proof of lem:tail.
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

/-- Actual global quotient control on the entire scalar-tail support,
including its compact part; only canonical-coordinate inputs are used. -/
theorem CandidateCanonicalLimitWitness.signed_scalar_quotients_on_tail_support
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨
      metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧
        |scalarRicciRatio g x| ≤ A := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := metricScalarAt g
  let Ss : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨S, metricScalar_smooth g⟩
  have hpos (x : M) : 0 < S x := hm.trans_le (hlower x)
  have hS : Continuous S := (metricScalar_smooth g).continuous
  have hRic (x : M) : scalarRicciRatio g x = (S x - weightedLaplacian g f Ss x) / S x ^ 2 := by
    rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
    dsimp only [S, Ss, scalarRicciRatio]
    ring
  have hR : Continuous (scalarRicciRatio g) := by
    simp_rw [funext hRic]
    exact (hS.sub (weightedLaplacian_contMDiff g f Ss).continuous).div (hS.pow 2)
      (fun x => pow_ne_zero _ (hpos x).ne')
  have hL : Continuous (scalarLaplacianRatio g) :=
    (contMDiff_laplacian_leviCivita g (metricScalar_smooth g)).continuous.div (hS.pow 2)
      (fun x => pow_ne_zero _ (hpos x).ne')
  have hG : Continuous (scalarGradientRatio g) :=
    (normGradSqFun_continuous g (metricScalar_smooth g)).div (hS.pow 3)
      (fun x => pow_ne_zero _ (hpos x).ne')
  let Q := fun x => max |scalarLaplacianRatio g x|
    (max |scalarGradientRatio g x| |scalarRicciRatio g x|)
  have hc : Continuous Q := hL.abs.max (hG.abs.max hR.abs)
  obtain ⟨B, hB, hquot⟩ := W.signed_uniform_scalar_quotient_bounds hdim hzero κ
    hcompare h17 hmin hexclude
  let X := {x : M // S x ≤ 2 * Real.sqrt (1 + f x) ∧ S x < f x}
  let F := fun z : X => f z.val
  let l := comap F atTop
  have hf : Tendsto F l atTop := tendsto_comap
  have hratio : Tendsto (fun z : X => S z.val / F z) l (𝓝 0) :=
    scalar_ratio_tendsto_zero_of_sqrt_range hf (.of_forall fun z => (hpos z.val).le)
      (.of_forall fun z => z.property.1)
  have framed (z : X) : ∃ a : ScalarSectionalFrame g f, a.center = z.val := by
    apply exists_scalar_sectional_frame_at_regular_point g f hdim z.val (hpos z.val)
    have hh := hn.2.2 z.val
    have hlt := z.property.2
    change 0 < normGradSqFun g f z.val
    linarith
  choose v hv using framed
  have hframes : Tendsto v l (scalarScaleEnd (fun a : ScalarSectionalFrame g f => f a.center)
      (fun a => S a.center)) := by
    apply tendsto_scalarScaleEnd_iff.mpr
    simpa only [hv] using And.intro hf hratio
  have hev : ∀ᶠ z in l, Q z.val ≤ B := by
    filter_upwards [hframes.eventually hquot] with z hz
    rw [hv] at hz
    exact max_le hz.1 (max_le hz.2.1 hz.2.2)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp hev)
  let R := max b 128
  let K := (f : M → ℝ) ⁻¹' Icc 0 R
  have hcpt : IsCompact K :=
    (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage isCompact_Icc
  obtain ⟨D, hD⟩ := hcpt.bddAbove_image hc.continuousOn
  refine ⟨max D B, hB.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have hQ : Q x ≤ max D B := by
    by_cases hfx : R ≤ f x
    · have hlarge : 128 ≤ f x := (le_max_right b 128).trans hfx
      have hhi : S x ≤ 2 * Real.sqrt (1 + f x) := by
        rcases hx with h | h
        · exact h
        · have hs : 2 ≤ Real.sqrt (1 + f x) := Real.le_sqrt_of_sq_le (by linarith)
          linarith
      have hrat := scalar_ratio_le_of_sqrt_range (S := S x) (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num; linarith : max 1 (32/(1/2 : ℝ)^2) ≤ f x) hhi
      have hlt : S x < f x := (div_lt_one (by linarith : 0 < f x)).mp (by linarith)
      let z : X := ⟨x, hhi, hlt⟩
      exact (hb (f x) ((le_max_left b 128).trans hfx) z rfl).trans (le_max_right _ _)
    · exact (hD (mem_image_of_mem Q ⟨normalizedGradientRicciSoliton_potential_nonneg hn x,
        (lt_of_not_ge hfx).le⟩)).trans (le_max_left _ _)
  exact ⟨(le_max_left _ _).trans hQ, (le_max_left _ _).trans ((le_max_right _ _).trans hQ),
    (le_max_right _ _).trans ((le_max_right _ _).trans hQ)⟩

/-- Canonical quotient control gives the derivative bounds required by the
native integrated tail-cutoff error engine. -/
theorem CandidateCanonicalLimitWitness.signed_scalar_tail_transition_derivative_bounds
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, 3 ≤ metricScalarAt g x →
      Real.sqrt (1 + f x) ≤ metricScalarAt g x →
      metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) →
      Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
        A * metricScalarAt g x * Real.sqrt (metricScalarAt g x) ∧
      |weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x| ≤
        B * metricScalarAt g x ^ 2 := by
  obtain ⟨A,hA,hquot⟩ := W.signed_scalar_quotients_on_tail_support hdim hzero κ hcompare h17 hmin
    hexclude hm hlower
  refine ⟨A+1,A+1,by positivity,by positivity,?_⟩
  intro x hS _ hhi
  have hs : 0 < metricScalarAt g x := hm.trans_le (hlower x)
  obtain ⟨_,hg,hr⟩ := hquot x (Or.inl hhi)
  have hgrad : normGradSqFun g (metricScalarAt g) x ≤ A * metricScalarAt g x ^ 3 := by
    apply (div_le_iff₀ (pow_pos hs 3)).mp
    exact (le_abs_self _).trans hg
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have ha : A ≤ (A+1)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right ha (pow_nonneg hs.le 3)
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le]
    nlinarith
  · let S := metricScalarAt g x
    have he : weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x / S^2 =
        1/S - scalarRicciRatio g x := by
      rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
      dsimp only [scalarRicciRatio,S]
      field_simp [hs.ne']
    have hh := abs_sub (1/S) (scalarRicciRatio g x)
    have hlow : 1/S ≤ 1 := (div_le_one hs).mpr (by linarith)
    rw [abs_of_pos (one_div_pos.mpr hs)] at hh
    have hb : |weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x| / S^2 ≤ A+1 := by
      rw [← abs_of_nonneg (sq_nonneg S),← abs_div,he]
      linarith
    exact (div_le_iff₀ (sq_pos_of_pos hs)).mp hb

/-- The literal high-scalar error enjoys the Gaussian power saving. -/
theorem CandidateCanonicalLimitWitness.signed_integrated_scalar_tail_cutoff_error
    (hLW : LiWangMomentStatement g f) {m p C : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C) :
    let S : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    ∃ ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∃ D : ℝ, 0 < D ∧
      (∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) ∧
      ∀ T : ℝ, 1 ≤ T →
        Integrable (fun x => highScalarTailCutoffError g f S ξ p C x *
          gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
        (∫ x, |highScalarTailCutoffError g f S ξ p C x| * gaussianWeight (f : M → ℝ) T x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ D * T ^ (1 - p / 4) := by
  obtain ⟨A, B, hA, hB, hderiv⟩ := W.signed_scalar_tail_transition_derivative_bounds
    hdim hzero κ hcompare h17 hmin hexclude hm hlower
  exact exists_integrated_normalized_scalar_tail_cutoff_error hn hdim hLW hm hlower
    hp hp1 hC hA hB hderiv

end RicciFlow.VolumeDichotomy
