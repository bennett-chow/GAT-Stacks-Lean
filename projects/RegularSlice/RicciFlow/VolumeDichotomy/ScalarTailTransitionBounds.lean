/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarTailIntegratedError
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.ScalarSectionalFramesAtInfinity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth

/-! # Uniform scalar derivative bounds throughout the tail transition

The zero-AVR scalar-scale quotient bounds control the exterior. Properness
and the positive scalar floor extend the bounds over the remaining compact
potential sublevel. Source: `VolumeDichotomy02.tex`, proof of `lem:tail`.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual scalar derivative bounds on the complete high-scalar transition,
including its compact part. These discharge the derivative premise of the
integrated cutoff-error theorem. -/
theorem scalar_tail_transition_derivative_bounds_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, 3 ≤ metricScalarAt g x →
      Real.sqrt (1 + f x) ≤ metricScalarAt g x →
      metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) →
      Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
        A * metricScalarAt g x * Real.sqrt (metricScalarAt g x) ∧
      |weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x| ≤
        B * metricScalarAt g x ^ 2 := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := metricScalarAt g
  let Ss : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨S, metricScalar_smooth g⟩
  have hSpos (x : M) : 0 < S x := hm.trans_le (hlower x)
  have hf0 (x : M) : 0 ≤ f x := by
    have hh := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x, (hSpos x).le]
  let Q := fun x => normGradSqFun g S x / S x ^ 3 +
    |weightedLaplacian g f Ss x| / S x ^ 2
  have hQc : Continuous Q :=
    ((normGradSqFun_continuous g (metricScalar_smooth g)).div
      ((metricScalar_smooth g).continuous.pow 3) (fun x => pow_ne_zero _ (hSpos x).ne')).add
    ((weightedLaplacian_contMDiff g f Ss).continuous.abs.div
      ((metricScalar_smooth g).continuous.pow 2) (fun x => pow_ne_zero _ (hSpos x).ne'))
  obtain ⟨B, hB, hquot⟩ := uniform_scalar_quotient_bounds_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  let X := {x : M // 3 ≤ S x ∧ S x ≤ 2 * Real.sqrt (1 + f x) ∧ S x < f x}
  let F := fun z : X => f z.val
  let l := comap F atTop
  have hf : Tendsto F l atTop := tendsto_comap
  have hratio : Tendsto (fun z : X => S z.val / F z) l (𝓝 0) :=
    scalar_ratio_tendsto_zero_of_sqrt_range hf (.of_forall fun z => (hSpos z.val).le)
      (.of_forall fun z => z.property.2.1)
  have framed (z : X) : ∃ a : ScalarSectionalFrame g f, a.center = z.val := by
    apply exists_scalar_sectional_frame_at_regular_point g f hdim z.val (hSpos z.val)
    have hh := hn.2.2 z.val
    have hlt := z.property.2.2
    change 0 < normGradSqFun g f z.val
    linarith
  choose v hv using framed
  have hframes : Tendsto v l (scalarScaleEnd (fun a : ScalarSectionalFrame g f => f a.center)
      (fun a => S a.center)) := by
    apply tendsto_scalarScaleEnd_iff.mpr
    simpa only [hv] using And.intro hf hratio
  have hbound : ∀ᶠ z in l, Q z.val ≤ 2 * B + 1 := by
    filter_upwards [hframes.eventually hquot] with z hz
    rw [hv] at hz
    have hs : 3 ≤ S z.val := z.property.1
    have hsp := hSpos z.val
    have hG : normGradSqFun g S z.val / S z.val ^ 3 ≤ B := (le_abs_self _).trans hz.2.1
    have hlap : weightedLaplacian g f Ss z.val / S z.val ^ 2 =
        1 / S z.val - scalarRicciRatio g z.val := by
      rw [gradientRicciSoliton_weightedLaplacian_scalar hn.2.1]
      simp only [one_mul]
      dsimp only [scalarRicciRatio, S]
      field_simp [(hSpos z.val).ne']
    have hab := abs_sub (1 / S z.val) (scalarRicciRatio g z.val)
    rw [abs_of_pos (one_div_pos.mpr hsp)] at hab
    have hlow : 1 / S z.val ≤ 1 := (div_le_one hsp).mpr (by linarith)
    have hD : |weightedLaplacian g f Ss z.val| / S z.val ^ 2 ≤ B + 1 := by
      rw [← abs_of_nonneg (sq_nonneg (S z.val)), ← abs_div, hlap]
      linarith [hz.2.2]
    dsimp only [Q]
    linarith
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp hbound)
  let R := max b 128
  have hRpos : 0 < R := by dsimp [R]; linarith [le_max_right b 128]
  have hexterior (x : M) (hx : R ≤ f x) (hs : 3 ≤ S x)
      (hhi : S x ≤ 2 * Real.sqrt (1 + f x)) : Q x ≤ 2 * B + 1 := by
    have hfpos : 0 < f x := hRpos.trans_le hx
    have hrat := scalar_ratio_le_of_sqrt_range (S := S x) (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num; linarith [(le_max_right b 128).trans hx] :
        max 1 (32 / (1/2 : ℝ)^2) ≤ f x) hhi
    have hlt : S x < f x := (div_lt_one hfpos).mp (by linarith)
    let z : X := ⟨x, hs, hhi, hlt⟩
    exact hb (f x) ((le_max_left b 128).trans hx) z rfl
  let K := (f : M → ℝ) ⁻¹' Icc 0 R
  have hK : IsCompact K :=
    (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage isCompact_Icc
  obtain ⟨D₀, hD₀⟩ := hK.bddAbove_image hQc.continuousOn
  let D := max 1 (max D₀ (2 * B + 1))
  have hDpos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hglobal (x : M) (hs : 3 ≤ S x) (hhi : S x ≤ 2 * Real.sqrt (1 + f x)) : Q x ≤ D := by
    by_cases hx : R ≤ f x
    · exact (hexterior x hx hs hhi).trans ((le_max_right D₀ _).trans (le_max_right 1 _))
    · exact (hD₀ (mem_image_of_mem Q ⟨hf0 x, (lt_of_not_ge hx).le⟩)).trans
        ((le_max_left D₀ _).trans (le_max_right 1 _))
  refine ⟨D + 1, D, by positivity, hDpos.le, ?_⟩
  intro x hs _ hhi
  have hx := hglobal x hs hhi
  have hsp := hSpos x
  have hn0 := normGradSqFun_nonneg g S x
  have hgrad : normGradSqFun g S x / S x ^ 3 ≤ D := by
    dsimp [Q] at hx
    exact le_trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (sq_nonneg _))) hx
  have hlap : |weightedLaplacian g f Ss x| / S x ^ 2 ≤ D := by
    dsimp [Q] at hx
    exact le_trans (le_add_of_nonneg_left (div_nonneg hn0 (pow_nonneg hsp.le _))) hx
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hn := (div_le_iff₀ (pow_pos hsp 3)).mp hgrad
    have hd : D ≤ (D + 1)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hd (pow_nonneg hsp.le 3)
    rw [mul_pow, mul_pow, Real.sq_sqrt hsp.le]
    nlinarith
  · exact (div_le_iff₀ (sq_pos_of_pos hsp)).mp hlap

/-- The actual high-scalar cutoff error has the Gaussian power saving from
zero-AVR curvature-scale bounds and Li–Wang moments. There is no remaining
scalar derivative or cutoff derivative premise. -/
theorem integrated_scalar_tail_cutoff_error_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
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
  obtain ⟨A, B, hA, hB, hderiv⟩ := scalar_tail_transition_derivative_bounds_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hm hlower
  exact exists_integrated_normalized_scalar_tail_cutoff_error hn hdim hLW hm hlower
    hp hp1 hC hA hB hderiv

end RicciFlow.VolumeDichotomy
