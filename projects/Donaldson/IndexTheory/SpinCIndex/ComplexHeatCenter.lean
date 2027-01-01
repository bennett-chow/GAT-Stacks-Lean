import IndexTheory.SpinCIndex.ComplexHeatSource
import IndexTheory.SpinCIndex.CoordinateGradedSource
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! # Tie the actual operator sources to the original center Laplacian

The displayed center-comparison input is the SAME geometric theorem already
proved in CoordinateLaplacian, specialized by the original Pro consumer. This
adapter applies it to the unchanged coefficients and transfers evaluation
through real second derivatives. It does not assume a source trace formula.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (K : ∀ y, V y →L[ℂ] V y)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (F →L[ℝ] F)
      (fun y => V y →L[ℝ] V y))))
  (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
  (hstar : StarConvex ℝ 0 Φ.source)
  {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
  (hJpos : ∀ v ∈ Φ.source, 0 < J v)
  (q : ∀ y, V y ≃L[ℂ] F)
  (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) (TotalSpace.proj ⁻¹' Φ.target))
  (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))

variable (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
  MDifferentiableAt I (I.prod 𝓘(ℝ, F))
    (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)

/-- The SAME model coefficient is smooth after pullback to its actual
parameter chart. No off-source regularity is inferred. -/
theorem contDiffAt_complexHeatCoefficientInChartModel_pullback (k : ℕ)
    {v : E} (hv : v ∈ Φ.source) :
    ContDiffAt ℝ ∞ (fun w =>
      complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ w)) v := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact ((contMDiffOn_complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi
    hcomplex k).comp Φ.contMDiffOn (fun _ hw => Φ.map_source hw)).contMDiffAt
      (Φ.open_source.mem_nhds hv)

/-- A proved center formula for the ORIGINAL geometric Laplacian gives the
source identity for every actual coefficient, as a complex endomorphism.
The potential is its SAME conjugate by the supplied coframe. -/
theorem complexHeatCoefficientSourceInChartModel_center
    {ι : Type*} [Fintype ι] (e : ι → E) (h₀ : (0 : E) ∈ Φ.source)
    (hlap : ∀ (σ : ∀ y, V y), ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ 0) →
      q (Φ 0) (rawBundleConnLap g cov σ (Φ 0)) =
        ∑ i, fderiv ℝ (fderiv ℝ (fun w => q (Φ w) (σ (Φ w)))) 0 (e i) (e i)) (k : ℕ) :
    let U := fun w => complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ w)
    complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ 0) =
      (∑ i, fderiv ℝ (fderiv ℝ U) 0 (e i) (e i)) -
        (q (Φ 0)).conjContinuousAlgEquiv (K (Φ 0)) * U 0 := by
  let U := fun w => complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ w)
  have hU : ContDiffAt ℝ 2 U 0 :=
    (contDiffAt_complexHeatCoefficientInChartModel_pullback g cov hcov K hK Φ hstar hJ hJpos q hq hqi
      hcomplex k h₀).of_le (by simp)
  apply ContinuousLinearMap.ext
  intro a
  let σ := complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ 0) :=
    ((contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar hJ hJpos q hq hqi a k).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source h₀))).of_le (by simp)
  have he : (fun w => q (Φ w) (σ (Φ w))) =ᶠ[𝓝 (0 : E)] (fun w => U w a) := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with w hw
    exact (complexHeatCoefficientInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
      k (Φ w) (Φ.map_source hw) a).symm
  have hd (i : ι) :
      fderiv ℝ (fderiv ℝ (fun w => q (Φ w) (σ (Φ w)))) 0 (e i) (e i) =
        (fderiv ℝ (fderiv ℝ U) 0 (e i) (e i)) a := by
    rw [he.fderiv.fderiv_eq]
    exact fderiv_fderiv_clm_comp ((ContinuousLinearMap.apply ℂ F a).restrictScalars ℝ) hU (e i) (e i)
  rw [complexHeatCoefficientSourceInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
    k (Φ 0) (Φ.map_source h₀) a, map_sub, hlap σ hσ]
  simp only [sub_apply, sum_apply, mul_apply_eq_comp,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  simp_rw [hd]
  congr 1
  rw [complexHeatCoefficientInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
    k (Φ 0) (Φ.map_source h₀) a, ContinuousLinearEquiv.symm_apply_apply]

/-- The first source at zero is the SAME center operator applied to rho id,
minus the original conjugated potential term. This is a derived identity, not
an independent source-normalization hypothesis. -/
theorem complexHeatCoefficientSourceInChartModel_zero_center
    {ι : Type*} [Fintype ι] (e : ι → E) (h₀ : (0 : E) ∈ Φ.source)
    (hlap : ∀ (σ : ∀ y, V y), ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ 0) →
      q (Φ 0) (rawBundleConnLap g cov σ (Φ 0)) =
        ∑ i, fderiv ℝ (fderiv ℝ (fun w => q (Φ w) (σ (Φ w)))) 0 (e i) (e i)) :
    let ρ := fun w => (Real.sqrt (J w))⁻¹
    complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 0 (Φ 0) =
      (∑ i, fderiv ℝ (fderiv ℝ (fun w => ρ w • ContinuousLinearMap.id ℂ F)) 0 (e i) (e i)) -
        (q (Φ 0)).conjContinuousAlgEquiv (K (Φ 0)) * (ρ 0 • ContinuousLinearMap.id ℂ F) := by
  have he : (fun w => complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi
      hcomplex 0 (Φ w)) =ᶠ[𝓝 (0 : E)]
      (fun w => (Real.sqrt (J w))⁻¹ • ContinuousLinearMap.id ℂ F) := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with w hw
    rw [complexHeatCoefficientInChartModel_zero g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
      (Φ w) (Φ.map_source hw)]
    have hinv : Φ.symm.toPartialEquiv (Φ.toPartialEquiv w) = w := Φ.left_inv hw
    rw [hinv]
  have hs := complexHeatCoefficientSourceInChartModel_center g cov hcov K hK Φ hstar hJ hJpos q hq hqi
    hcomplex e h₀ hlap 0
  dsimp only at hs ⊢
  rw [he.fderiv.fderiv_eq, he.eq_of_nhds] at hs
  exact hs

/-- The actual second coefficient is one half of the center Hessian trace
of its SAME first coefficient, plus its SAME E=-K potential contribution.
The center-Laplacian comparison is explicit and independently produced. -/
theorem complexHeatCoefficientInChartModel_two_center_operator
    {ι : Type*} [Fintype ι] (e : ι → E) (h₀ : (0 : E) ∈ Φ.source) (hJ₀ : J 0 = 1)
    (hlap : ∀ (σ : ∀ y, V y), ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ 0) →
      q (Φ 0) (rawBundleConnLap g cov σ (Φ 0)) =
        ∑ i, fderiv ℝ (fderiv ℝ (fun w => q (Φ w) (σ (Φ w)))) 0 (e i) (e i)) :
    let U1 := fun w => complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 1 (Φ w)
    let V0 := -(q (Φ 0)).conjContinuousAlgEquiv (K (Φ 0))
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 2 (Φ 0) =
      (1 / 2 : ℝ) • ((∑ i, fderiv ℝ (fderiv ℝ U1) 0 (e i) (e i)) + V0 * U1 0) := by
  rw [complexHeatCoefficientInChartModel_two_center g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex h₀ hJ₀,
    complexHeatCoefficientSourceInChartModel_center g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
      e h₀ hlap 1]
  simp only [neg_mul, sub_eq_add_neg]

end IndexTheory.SpinCIndex
