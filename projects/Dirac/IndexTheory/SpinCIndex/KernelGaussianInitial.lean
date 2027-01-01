import IndexTheory.SpinCIndex.GaussianSectionColumn
import IndexTheory.SpinCIndex.KernelMovingTime

/-!
# Initial endpoint for original Gaussian columns and the spectral kernel

The static limit is Banach-valued in one original output fiber. The moving-time
limit follows from the actual uniform L1 bound and the original spectral kernel
estimate. Transport construction, coefficient regularity, and heat-operator
representation are separate obligations, not conclusions assumed here.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold Topology ContDiff

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
  {F : M → Type*} [∀ y, NormedAddCommGroup (F y)]
  [∀ y, InnerProductSpace ℂ (F y)] [∀ y, CompleteSpace (F y)]

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed-row Gaussian limit retains the actual varying input fibers and
the value of the leading coefficient at the actual centre. -/
theorem tendsto_integral_kernel_framedGaussianSectionColumn
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (a : ℕ → ∀ y, F y) (x : M) (K : ∀ y, F y →L[ℂ] F x)
    (hrow : ∀ k ≤ N, Continuous (fun y => K y (a k y))) :
    Tendsto (fun s => ∫ y, K y (framedGaussianSectionColumn g p N χ a s y)
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 (K p (a 0 p))) := by
  have hh := tendsto_integral_manifold_gaussian_smul_polynomial g p N χ
    (fun k y => K y (a k y)) hχ (HasCompactSupport.of_compactSpace _) hχp hχs hrow
  convert hh using 1
  ext s
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [framedGaussianSectionColumn, ContinuousLinearMap.map_smul_of_tower, map_sum]

/-- The time-shifted original kernel applied to a geometric Gaussian column
tends to the actual kernel column at its centre. The only regularity inputs
are actual row continuity and integrability, together with coefficient bounds. -/
theorem tendsto_integral_spectralKernel_framedGaussianSectionColumn_shifted
    {ι : Type*} (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (a : ℕ → ∀ y, F y) (B : ℕ → ℝ)
    (hB : ∀ k ≤ N, 0 ≤ B k) (ha : ∀ k ≤ N, ∀ y, ‖a k y‖ ≤ B k)
    (ψ : ι → ∀ y, F y) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j y, ‖ψ j y‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun j => Real.exp (-(t / 4) * rate j))) (x : M)
    (hrow : ∀ k ≤ N, Continuous (fun y => spectralSectionKernel ψ rate t x y (a k y)))
    (hint : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Integrable (fun y => ‖framedGaussianSectionColumn g p N χ a s y‖)
          (riemannianVolumeMeasure I M g) ∧
        ∀ j, Integrable (fun y => inner ℂ (ψ j y)
          (framedGaussianSectionColumn g p N χ a s y)) (riemannianVolumeMeasure I M g)) :
    Tendsto (fun s => ∫ y, spectralSectionKernel ψ rate (t - s) x y
      (framedGaussianSectionColumn g p N χ a s y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (spectralSectionKernel ψ rate t x p (a 0 p))) := by
  have hzero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_integral_spectralSectionKernel_moving_time
    (riemannianVolumeMeasure I M g) ψ rate hrate C hC m hψ
    (framedGaussianSectionColumn g p N χ a) (fun s => t - s) ht hsum x
    (spectralSectionKernel ψ rate t x p (a 0 p))
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hzero)
    (tendsto_integral_kernel_framedGaussianSectionColumn g p N χ hχ hχp hχs a x
      (spectralSectionKernel ψ rate t x) hrow) hint
  exact exists_eventually_integral_norm_framedGaussianSectionColumn_le
    g p N χ hχ hχp hχs a B hB ha (hint.mono (fun _ h => h.1))

end IndexTheory.SpinCIndex
