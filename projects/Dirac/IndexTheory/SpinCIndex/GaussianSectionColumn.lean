import IndexTheory.Analysis.FramedGaussianBanachApproximation

/-!
# Gaussian columns in the original varying fibers

These estimates concern a cutoff Gaussian times an actual finite polynomial of
sections. They require no global frame and no L2 bound as time tends to zero.
The scalar mass argument uses the existing, unchanged orthonormal exponential
chart approximation theorem. Producing the geometric transport coefficients and
their smooth extension across the cutoff remains a separate obligation.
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
  {F : M → Type*} [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℝ (F y)]

local instance : MeasurableSpace E := borel E
local instance : BorelSpace E := ⟨rfl⟩
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Gaussian polynomial column takes values in the original fiber
over its integration variable. Its centre and cutoff are retained explicitly. -/
def framedGaussianSectionColumn
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (a : ℕ → ∀ y, F y) (s : ℝ) (y : M) : F y :=
  (χ y * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
    (-((framedExpDiffeo g p).symm y))) •
    ∑ k ∈ Finset.range (N + 1), s ^ k • a k y

omit [T2Space M] [CompactSpace M] in
/-- A cutoff supported inside the actual exponential chart removes the
discontinuity of the globally extended partial inverse outside that chart. -/
theorem continuous_cutoff_framedGaussian
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M)
    (χ : M → ℝ) (hχ : Continuous χ)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target) (s : ℝ) :
    Continuous (fun y => χ y *
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))) := by
  have hK : Continuous (fun z : E =>
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s (-z)) := by
    unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale
      DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
    fun_prop
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.continuousAt.mul (hK.continuousAt.comp
      ((framedExpDiffeo g p).contMDiffOn_invFun.continuousOn.continuousAt
        ((framedExpDiffeo g p).open_target.mem_nhds (hχs hy))))
  · have hzero : ContinuousAt (fun _ : M => (0 : ℝ)) y := continuousAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change χ z = 0 at hz
    simp only [hz, zero_mul]

/-- The absolute scalar mass of a normalized cutoff Gaussian is eventually at
most two, with the original Riemannian measure and its correct chart density. -/
theorem eventually_integral_abs_framedGaussian_le_two
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M)
    (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ y, |χ y *
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))|
      ∂riemannianVolumeMeasure I M g) ≤ 2 := by
  have hsupp : tsupport (fun y => |χ y|) ⊆ (framedExpDiffeo g p).target := by
    have he : Function.support (fun y => |χ y|) = Function.support χ := by
      ext y
      simp only [Function.mem_support, ne_eq, abs_eq_zero]
    rw [tsupport, he]
    exact hχs
  have hlim := tendsto_integral_manifold_gaussian_smul_polynomial g p 0
    (fun y => |χ y|) (fun _ _ => (1 : ℝ)) hχ.abs (HasCompactSupport.of_compactSpace _)
    (by rw [hχp, abs_one]) hsupp (fun _ _ => continuous_const)
  filter_upwards [hlim.eventually (ge_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    self_mem_nhdsWithin] with s hs2 hs0
  refine le_trans (le_of_eq ?_) hs2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, smul_eq_mul,
      mul_one]
    rw [abs_mul, abs_of_nonneg
      (DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel_nonneg hs0 _)]

omit [T2Space M] [CompactSpace M] in
/-- The finite coefficient polynomial has a uniform pointwise bound for
times in [0,1], in each original normed fiber. -/
theorem norm_framedGaussianSectionColumn_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (a : ℕ → ∀ y, F y) (C : ℕ → ℝ)
    (hC : ∀ k ≤ N, 0 ≤ C k) (ha : ∀ k ≤ N, ∀ y, ‖a k y‖ ≤ C k)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (y : M) :
    ‖framedGaussianSectionColumn g p N χ a s y‖ ≤
      |χ y * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))| * ∑ k ∈ Finset.range (N + 1), C k := by
  rw [framedGaussianSectionColumn, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs k)]
  exact (mul_le_mul_of_nonneg_left (ha k hkN y) (pow_nonneg hs k)).trans
    (mul_le_of_le_one_left (hC k hkN) (pow_le_one₀ hs hs1))

/-- Integrable original Gaussian columns have a uniform L1 bound near zero.
No claim of L2 boundedness or L2 convergence is used. -/
theorem exists_eventually_integral_norm_framedGaussianSectionColumn_le
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (χ : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hχs : tsupport χ ⊆ (framedExpDiffeo g p).target)
    (a : ℕ → ∀ y, F y) (C : ℕ → ℝ)
    (hC : ∀ k ≤ N, 0 ≤ C k) (ha : ∀ k ≤ N, ∀ y, ‖a k y‖ ≤ C k)
    (hint : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Integrable (fun y => ‖framedGaussianSectionColumn g p N χ a s y‖)
      (riemannianVolumeMeasure I M g)) :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∫ y, ‖framedGaussianSectionColumn g p N χ a s y‖
        ∂riemannianVolumeMeasure I M g) ≤ B := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let B := ∑ k ∈ Finset.range (N + 1), C k
  have hB : 0 ≤ B := Finset.sum_nonneg (fun k hk =>
    hC k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine ⟨2 * B, ?_⟩
  filter_upwards [eventually_integral_abs_framedGaussian_le_two g p χ hχ hχp hχs,
    Ioc_mem_nhdsGT zero_lt_one, hint] with s hmass hs01 hInt
  have hGint : Integrable (fun y => |χ y *
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))|) (riemannianVolumeMeasure I M g) :=
    (continuous_cutoff_framedGaussian g p χ hχ hχs s).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y, |χ y * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))| * B ∂riemannianVolumeMeasure I M g :=
      integral_mono hInt (hGint.mul_const B) (fun y =>
        norm_framedGaussianSectionColumn_le g p N χ a C hC ha hs01.1.le hs01.2 y)
    _ = (∫ y, |χ y * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s
        (-((framedExpDiffeo g p).symm y))| ∂riemannianVolumeMeasure I M g) * B :=
      integral_mul_const B _
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right hmass hB

end IndexTheory.SpinCIndex
