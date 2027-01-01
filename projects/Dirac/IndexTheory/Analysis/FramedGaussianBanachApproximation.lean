import DifferentialGeometry.Analysis.Heat.Kernel.GaussianApproximation
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.PolarFramed

/-! # Banach-valued Gaussian approximation in an orthonormal exponential chart -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace F] in
private theorem integral_image_framed_smul_eq_volume
    (g : SmoothRiemannianMetric I M) (p : M) (f : M → F)
    {B : Set E} (hB : MeasurableSet B)
    (hBs : B ⊆ (framedExpDiffeo g p).source)
    (hf : AEStronglyMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
        (framedExpDiffeo g p '' B))) :
    ∫ y in framedExpDiffeo g p '' B, f y ∂riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ z in B, (paramDensity g (framedExpDiffeo g p) z /
        paramDensity g (framedExpDiffeo g p) 0) • f (framedExpDiffeo g p z) := by
  let Ψ := framedExpDiffeo g p
  have hd : 0 < paramDensity g Ψ 0 :=
    paramDensity_pos g Ψ (zero_mem_framedExp_source g p)
  rw [integral_image_eq_integral_paramDensity_smul g Ψ.open_source hB hBs
    Ψ.contMDiffOn_toFun (Ψ.toPartialEquiv.injOn.mono hBs) f hf]
  conv_rhs => rw [← framedDens_haar g p]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hd.le]
  rw [← integral_smul]
  apply setIntegral_congr_fun hB
  intro z hz
  dsimp only
  rw [smul_smul]
  congr 1
  change paramDensity g Ψ z = paramDensity g Ψ 0 * (paramDensity g Ψ z / paramDensity g Ψ 0)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']

/-- Gaussian averaging in an orthonormal exponential chart, for coefficients
valued in one fixed Banach space. The density at the origin normalizes the
model Haar measure, so the limit is the actual zeroth coefficient. -/
theorem tendsto_integral_framed_gaussian_smul_polynomial
    (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : E → ℝ) (a : ℕ → M → F)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).source)
    (ha : ∀ k ≤ N, Continuous (a k)) :
    Tendsto (fun t : ℝ => ∫ y in (framedExpDiffeo g p).target,
      (χ ((framedExpDiffeo g p).symm y) *
        Parabolic.Euclidean.heatKernel t (-((framedExpDiffeo g p).symm y))) •
        (∑ k ∈ Finset.range (N + 1), t ^ k • a k y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (a 0 p)) := by
  let Ψ := framedExpDiffeo g p
  let d := paramDensity g Ψ
  have hd : 0 < d 0 := paramDensity_pos g Ψ (zero_mem_framedExp_source g p)
  let A : ℕ → E → F := fun k z => (d z / d 0) • a k (Ψ z)
  have hA : ∀ k ≤ N, ∀ z ∈ tsupport χ, ContinuousAt (A k) z := by
    intro k hk z hz
    have hΨ := Ψ.contMDiffOn_toFun.continuousOn.continuousAt
      (Ψ.open_source.mem_nhds (hχs hz))
    have hdz := (paramDensity_contOn g Ψ).continuousAt
      (Ψ.open_source.mem_nhds (hχs hz))
    exact (hdz.div_const (d 0)).smul ((ha k hk).continuousAt.comp hΨ)
  have hlim := Parabolic.Euclidean.tendsto_integral_heatKernel_smul_cutoff_polynomial
    N χ A (0 : E) hχ hχc hχ0 hA
  have hA0 : A 0 0 = a 0 p := by
    simp only [A, Ψ, framedExp_zero]
    rw [div_self hd.ne', one_smul]
  rw [hA0] at hlim
  apply hlim.congr'
  filter_upwards with t
  let f : M → F := fun y =>
    (χ (Ψ.symm y) * Parabolic.Euclidean.heatKernel t (-(Ψ.symm y))) •
      ∑ k ∈ Finset.range (N + 1), t ^ k • a k y
  have hK : Continuous (fun z : E => Parabolic.Euclidean.heatKernel t (-z)) := by
    unfold Parabolic.Euclidean.heatKernel Parabolic.Euclidean.heatScale
      Parabolic.Euclidean.baseHeat
    fun_prop
  have hf : ContinuousOn f Ψ.target := by
    have hi := Ψ.contMDiffOn_invFun.continuousOn
    exact ((hχ.comp_continuousOn hi).mul (hK.comp_continuousOn hi)).smul
      (continuous_finsetSum _ (fun k hk =>
        continuous_const.smul (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))).continuousOn
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hfm : AEStronglyMeasurable f
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict (Ψ '' Ψ.source)) := by
    rw [Ψ.toPartialEquiv.image_source_eq_target]
    exact hf.aestronglyMeasurable Ψ.open_target.measurableSet
  rw [show Ψ.target = Ψ '' Ψ.source from Ψ.toPartialEquiv.image_source_eq_target.symm]
  rw [integral_image_framed_smul_eq_volume g p f Ψ.open_source.measurableSet Subset.rfl hfm]
  have heq : (∫ z in Ψ.source, (d z / d 0) • f (Ψ z)) =
      ∫ z in Ψ.source, Parabolic.Euclidean.heatKernel t (-z) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • (χ z • A k z) := by
    apply setIntegral_congr_fun Ψ.open_source.measurableSet
    intro z hz
    dsimp only [f]
    have hinv : Ψ.symm.toPartialEquiv (Ψ.toPartialEquiv z) = z := Ψ.left_inv hz
    rw [hinv]
    simp only [Finset.smul_sum, smul_smul, A]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ring
  rw [heq]
  simp only [zero_sub]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hχz : χ z = 0 := by
    by_contra hn
    exact hz (hχs (subset_closure hn))
  simp only [hχz, zero_smul, smul_zero, Finset.sum_const_zero]


omit [T2Space M] [SigmaCompactSpace M] in
private theorem banach_framed_cutoff_pullback
    (g : SmoothRiemannianMetric I M) (p : M) (χ : M → ℝ)
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (framedExpDiffeo g p).target) :
    let Ψ := framedExpDiffeo g p
    let η := Ψ.source.indicator (fun z => χ (Ψ z))
    Continuous η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ψ.source ∧
      tsupport η ⊆ Ψ.symm '' tsupport χ ∧
      (∀ y ∈ Ψ.target, η (Ψ.symm y) = χ y) := by
  classical
  let Ψ := framedExpDiffeo g p
  let η := Ψ.source.indicator (fun z => χ (Ψ z))
  let K := Ψ.symm '' tsupport χ
  have hK : IsCompact K := hc.image_of_continuousOn
    (Ψ.contMDiffOn_invFun.continuousOn.mono hs)
  have hKs : K ⊆ Ψ.source := by
    rintro z ⟨y, hy, rfl⟩
    exact Ψ.map_target (hs hy)
  have hsη : Function.support η ⊆ K := by
    intro z hz
    have hzS : z ∈ Ψ.source := by
      by_contra h
      exact hz (by simp [η, h])
    have hχz : χ (Ψ z) ≠ 0 := by simpa only [Function.mem_support, η, indicator_of_mem hzS] using hz
    refine ⟨Ψ z, subset_closure hχz, ?_⟩
    exact Ψ.left_inv hzS
  have htη : tsupport η ⊆ K := hK.isClosed.closure_subset_iff.mpr hsη
  refine ⟨?_, IsCompact.of_isClosed_subset hK (isClosed_tsupport η) htη,
    htη.trans hKs, htη, ?_⟩
  · apply continuous_of_tsupport
    intro z hz
    have hzS := hKs (htη hz)
    have heq : η =ᶠ[𝓝 z] (fun z => χ (Ψ z)) := by
      filter_upwards [Ψ.open_source.mem_nhds hzS] with w hw
      exact indicator_of_mem hw _
    exact (hχ.continuousAt.comp (Ψ.contMDiffOn_toFun.continuousOn.continuousAt
      (Ψ.open_source.mem_nhds hzS))).congr_of_eventuallyEq heq
  · intro y hy
    have hyS := Ψ.map_target hy
    change Ψ.source.indicator (fun z => χ (Ψ z)) (Ψ.symm y) = χ y
    have hi : Ψ.source.indicator (fun z => χ (Ψ z)) (Ψ.symm.toPartialEquiv y) =
        χ (Ψ (Ψ.symm.toPartialEquiv y)) := indicator_of_mem hyS _
    exact hi.trans (congrArg χ (Ψ.right_inv hy))


/-- A manifold cutoff gives the same fixed-Banach-space Gaussian limit. -/
theorem tendsto_integral_manifold_gaussian_smul_polynomial
    (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (a : ℕ → M → F)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (ha : ∀ k ≤ N, Continuous (a k)) :
    Tendsto (fun t : ℝ => ∫ y,
      (χ y * Parabolic.Euclidean.heatKernel t (-((framedExpDiffeo g p).symm y))) •
        (∑ k ∈ Finset.range (N + 1), t ^ k • a k y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (a 0 p)) := by
  classical
  let Ψ := framedExpDiffeo g p
  let η := Ψ.source.indicator (fun z => χ (Ψ z))
  obtain ⟨hη, hηc, hηs, _, hηeq⟩ :=
    banach_framed_cutoff_pullback g p χ hχ hχc hχs
  have hη0 : η 0 = 1 := by
    dsimp only [η, Ψ]
    rw [indicator_of_mem (zero_mem_framedExp_source g p), framedExp_zero, hχ0]
  have hlim := tendsto_integral_framed_gaussian_smul_polynomial
    g p N η a hη hηc hη0 hηs ha
  apply hlim.congr'
  filter_upwards with t
  calc
    _ = ∫ y in Ψ.target,
        (χ y * Parabolic.Euclidean.heatKernel t (-(Ψ.symm y))) •
          (∑ k ∈ Finset.range (N + 1), t ^ k • a k y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      apply setIntegral_congr_fun Ψ.open_target.measurableSet
      intro y hy
      dsimp only
      have hηy : η ((framedExpDiffeo g p).symm.toPartialEquiv y) = χ y := hηeq y hy
      rw [hηy]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : χ y = 0 := by
        by_contra hn
        exact hy (hχs (subset_closure hn))
      simp only [hz, zero_mul, zero_smul]

end DifferentialGeometry.Analysis.HeatEquation
