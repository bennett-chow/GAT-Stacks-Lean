import IndexTheory.SpinCIndex.ComplexHeatCoefficient
import IndexTheory.Analysis.RadialIntegralNaturality

/-! # Actual complex heat-coefficient sources and operator recursions

Every source below is the SAME geometric (raw connection Laplacian - K)
applied to the unchanged coefficient recursion. Complex linearity and real
smoothness are proved from that recursion's existing regularity. No desired
curvature expression is used to define a source or coefficient.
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

/-- The actual Laplace-type source as a complex-linear source-fiber map.
Its value is (L-K) applied to the SAME recursively defined coefficient. -/
def complexHeatCoefficientSourceInChartCLM (k : ℕ) (y : M) (hy : y ∈ Φ.target) :
    F →L[ℂ] V y := by
  let σ := fun a => complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k
  have hs (a : F) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, σ a z⟩ : TotalSpace F V)) y :=
    ((contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar hJ hJpos q hq hqi a k).contMDiffAt (Φ.open_target.mem_nhds hy)).of_le (by simp)
  let B := complexHeatCoefficientInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k
  let : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  refine LinearMap.toContinuousLinearMap
    { toFun := fun a => rawBundleConnLap g cov (σ a) y - K y (σ a y)
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    have he : ∀ᶠ z in 𝓝 y, σ (a + b) z = (σ a + σ b) z := by
      filter_upwards [Φ.open_target.mem_nhds hy] with z hz
      exact (B z hz).map_add a b
    have hv : σ (a + b) y = σ a y + σ b y := (B y hy).map_add a b
    rw [rawBundleConnLap_congr_of_eventuallyEq g cov hcov (hs (a + b)) he,
      rawBundleConnLap_add_at g cov hcov (hs a) (hs b), hv, map_add, add_sub_add_comm]
  · intro c a
    have he : ∀ᶠ z in 𝓝 y, σ (c • a) z = (c • σ a) z := by
      filter_upwards [Φ.open_target.mem_nhds hy] with z hz
      exact (B z hz).map_smul c a
    have hv : σ (c • a) y = c • σ a y := (B y hy).map_smul c a
    rw [rawBundleConnLap_congr_of_eventuallyEq g cov hcov (hs (c • a)) he,
      rawBundleConnLap_complex_smul_at g cov hcov hcomplex (hs a) c, hv,
      map_smul, smul_sub]
    rfl

/-- The packaged source evaluates to the original geometric source, without
any substitution of an independently specified operator or curvature term. -/
theorem complexHeatCoefficientSourceInChartCLM_apply (k : ℕ) (y : M)
    (hy : y ∈ Φ.target) (a : F) :
    complexHeatCoefficientSourceInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y hy a =
      rawBundleConnLap g cov
        (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k) y -
      K y (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k y) := rfl

/-- The SAME geometric source in the supplied complex model frame. Zero
outside the actual target is only a totalization for local calculus. -/
def complexHeatCoefficientSourceInChartModel (k : ℕ) (y : M) : F →L[ℂ] F := by
  classical
  exact if hy : y ∈ Φ.target then
    (q y).toContinuousLinearMap.comp
      (complexHeatCoefficientSourceInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y hy)
  else 0

/-- Original source values are retained in the original supplied model frame. -/
theorem complexHeatCoefficientSourceInChartModel_apply (k : ℕ) (y : M)
    (hy : y ∈ Φ.target) (a : F) :
    complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y a =
      q y (rawBundleConnLap g cov
        (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k) y -
      K y (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k y)) := by
  simp only [complexHeatCoefficientSourceInChartModel, dite_eq_left hy,
    ContinuousLinearMap.comp_apply]
  rfl

/-- The actual geometric source operator is smooth over the REAL base on
its actual target. This regularity is derived from the same coefficient. -/
theorem contMDiffOn_complexHeatCoefficientSourceInChartModel (k : ℕ) :
    ContMDiffOn I 𝓘(ℝ, F →L[ℂ] F) ∞
      (complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k)
      Φ.target := by
  let : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  apply contMDiffOn_complex_clm_of_pointwise
  intro a
  have hcol := contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar hJ hJpos q hq hqi a k
  have hsrc := (contMDiffOn_rawBundleConnLap g cov hcov Φ.open_target hcol).sub_section
    (hK.contMDiffOn.clm_bundle_apply hcol)
  have hcoord := contMDiff_snd.comp_contMDiffOn (hq.comp hsrc (fun _ hy => hy))
  apply hcoord.congr
  intro y hy
  exact complexHeatCoefficientSourceInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi
    hcomplex k y hy a

/-- The leading operator is the SAME normalized inverse square root density
multiplying the identity on the model fiber, throughout the actual target. -/
theorem complexHeatCoefficientInChartModel_zero (y : M) (hy : y ∈ Φ.target) :
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 0 y =
      (Real.sqrt (J (Φ.symm y)))⁻¹ • ContinuousLinearMap.id ℂ F := by
  ext a
  rw [complexHeatCoefficientInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 0 y hy a]
  change q y ((Real.sqrt (J (Φ.symm y)))⁻¹ • (q y).symm a) =
    (Real.sqrt (J (Φ.symm y)))⁻¹ • a
  rw [LinearMapClass.map_smul_of_tower, ContinuousLinearEquiv.apply_symm_apply]

/-- The actual weighted source operator is smooth on the source of the SAME
chart. This supplies the integrability needed to interchange evaluation and
radial integration, instead of treating totalized integrals as freely linear. -/
theorem contDiffOn_complexHeatCoefficient_weightedSource (k : ℕ) :
    ContDiffOn ℝ ∞ (fun v => Real.sqrt (J v) •
      complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ v))
      Φ.source := by
  have hsqrt : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun v => Real.sqrt (J v)) Φ.source := by
    intro v hv
    exact (Real.contDiffAt_sqrt (hJpos v hv).ne').contMDiffAt.comp_contMDiffWithinAt v (hJ v hv)
  exact contMDiffOn_iff_contDiffOn.mp (hsqrt.smul
    ((contMDiffOn_complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi
      hcomplex k).comp Φ.contMDiffOn (fun _ hv => Φ.map_source hv)))

/-- The unchanged column recursion is the same operator-valued radial
recursion. The source is the actual (L-K)b_k, with its own proved regularity. -/
theorem complexHeatCoefficientInChartModel_succ (k : ℕ) {v : E} (hv : v ∈ Φ.source) :
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex (k + 1) (Φ v) =
      (Real.sqrt (J v))⁻¹ • radialIntegral k (fun w => Real.sqrt (J w) •
        complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ w)) v := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  ext a
  rw [complexHeatCoefficientInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
    (k + 1) (Φ v) (Φ.map_source hv) a]
  change q (Φ v) ((Real.sqrt (J (Φ.symm (Φ v))))⁻¹ • (q (Φ v)).symm
      (radialIntegral k (fun w => Real.sqrt (J w) • q (Φ w)
        (rawBundleConnLap g cov
          (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k) (Φ w) -
          K (Φ w) (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k (Φ w))))
        (Φ.symm (Φ v)))) = _
  have hinv : Φ.symm.toPartialEquiv (Φ.toPartialEquiv v) = v := Φ.left_inv hv
  rw [hinv, LinearMapClass.map_smul_of_tower, ContinuousLinearEquiv.apply_symm_apply]
  have hev := map_radialIntegral ((ContinuousLinearMap.apply ℂ F a).restrictScalars ℝ) k hstar
    (contDiffOn_complexHeatCoefficient_weightedSource g cov hcov K hK Φ hstar hJ hJpos q hq hqi
      hcomplex k).continuousOn hv
  simp only [smul_apply]
  congr 1
  rw [show (radialIntegral k (fun w => Real.sqrt (J w) •
      complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ w)) v) a = _ from hev]
  unfold radialIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hw : t • v ∈ Φ.source := hstar.smul_mem hv ht'.1 ht'.2
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    smul_apply]
  rw [complexHeatCoefficientSourceInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi
    hcomplex k (Φ (t • v)) (Φ.map_source hw) a]

/-- The first operator uses precisely the normalized inverse-density radial
integral required by the graded-source calculation. Its source is (L-K)b_0. -/
theorem complexHeatCoefficientInChartModel_one {v : E} (hv : v ∈ Φ.source) :
    let ρ := fun w => (Real.sqrt (J w))⁻¹
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 1 (Φ v) =
      ρ v • radialIntegral 0 (fun w => (ρ w)⁻¹ •
        complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 0 (Φ w)) v := by
  simpa only [inv_inv] using complexHeatCoefficientInChartModel_succ g cov hcov K hK Φ hstar
    hJ hJpos q hq hqi hcomplex 0 hv

/-- At the center every actual successor operator is its SAME geometric
source divided by its positive order, with the normalized density retained. -/
theorem complexHeatCoefficientInChartModel_succ_center
    (h₀ : (0 : E) ∈ Φ.source) (hJ₀ : J 0 = 1) (k : ℕ) :
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex (k + 1) (Φ 0) =
      (((k + 1 : ℕ) : ℝ)⁻¹) •
        complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k (Φ 0) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [complexHeatCoefficientInChartModel_succ g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k h₀,
    radialIntegral_zero, hJ₀, Real.sqrt_one, inv_one, one_smul, one_smul]

/-- In particular U2 is one half of the SAME (L-K)b_1 source, as an
endomorphism identity. No curvature polynomial defines either side. -/
theorem complexHeatCoefficientInChartModel_two_center
    (h₀ : (0 : E) ∈ Φ.source) (hJ₀ : J 0 = 1) :
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 2 (Φ 0) =
      (1 / 2 : ℝ) •
        complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex 1 (Φ 0) := by
  simpa using complexHeatCoefficientInChartModel_succ_center g cov hcov K hK Φ hstar
    hJ hJpos q hq hqi hcomplex h₀ hJ₀ 1

end IndexTheory.SpinCIndex
