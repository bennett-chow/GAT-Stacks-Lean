import IndexTheory.SpinCIndex.ComplexTransportCoefficient
import IndexTheory.SpinCIndex.HeatCoefficientRegularity
import IndexTheory.SpinCIndex.TransportSourceRegularity
import IndexTheory.SpinCIndex.ComplexOperatorRegularity

/-! # Actual complex local heat coefficients

Assemble the SAME supplied-chart recursion as a complex-linear map using its
proved coefficient and source regularity. The potential and frame are genuinely
complex linear. No regularity hypothesis about lower coefficients is assumed.
The original connection's smoothness and complex scalar law remain explicit.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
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

include hcov hK hstar hJ hJpos hq hqi

omit [VectorBundle ℂ F V] in
/-- Every column of the SAME complex-frame recursion is smooth on the actual
chart target; this follows from its geometric inputs. -/
theorem contMDiffOn_complexFrameTransportCoefficient (a : F) (k : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, complexFrameTransportCoefficient g cov K Φ Φ.symm J
        (fun y => (q y).symm) a k y⟩ : TotalSpace F V)) Φ.target := by
  exact contMDiffOn_bundleHeatCoefficientInChart g cov hcov hK Φ hstar hJ hJpos
    (fun y => complexFrameToRealEquiv (q y)) hq hqi a k

omit [VectorBundle ℂ F V] in
/-- The actual radial source of every coefficient is smooth on the chart
source, so its radial integral has the required additivity. -/
theorem contMDiffOn_complexFrameTransportCoefficient_source (a : F) (k : ℕ) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
      (fun z => Real.sqrt (J z) • q (Φ z)
        (rawBundleConnLap g cov (complexFrameTransportCoefficient g cov K Φ Φ.symm J
          (fun y => (q y).symm) a k) (Φ z) -
          K (Φ z) (complexFrameTransportCoefficient g cov K Φ Φ.symm J
            (fun y => (q y).symm) a k (Φ z)))) Φ.source := by
  exact contMDiffOn_transportCoefficientSource g cov hcov Φ.open_target
    (contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar hJ hJpos q hq hqi a k)
    hK.contMDiffOn (T := fun y => complexFrameToRealEquiv (q y).symm)
    (contMDiffOn_coframe_hom_of_map (fun y => complexFrameToRealEquiv (q y)) hq)
    Φ.contMDiffOn (fun _ hz => Φ.map_source hz) hJ hJpos

variable (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
  MDifferentiableAt I (I.prod 𝓘(ℝ, F))
    (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)

/-- The actual recursion as a continuous complex-linear map, with all lower
coefficient and source regularity derived from the SAME supplied data. -/
def complexHeatCoefficientInChartCLM (k : ℕ) (y : M) (hy : y ∈ Φ.target) : F →L[ℂ] V y :=
  complexFrameTransportCoefficientCLM g cov hcov hcomplex K Φ Φ.symm J
    (fun z => (q z).symm) Φ.open_target hstar (fun _ hz => Φ.map_source hz) (fun _ hy => Φ.symm.map_source hy) k
    (fun m _ a => (contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar
      hJ hJpos q hq hqi a m).of_le (by simp))
    (fun m _ a => (contMDiffOn_complexFrameTransportCoefficient_source g cov hcov K hK Φ hstar
      hJ hJpos q hq hqi a m).continuousOn) y hy

/-- The constructed complex-linear map evaluates to the original unchanged
real-base coefficient recursion, including its original source vector. -/
theorem complexHeatCoefficientInChartCLM_apply (k : ℕ) (y : M) (hy : y ∈ Φ.target) (a : F) :
    complexHeatCoefficientInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y hy a =
      bundleHeatCoefficientInCoordinates g cov (fun z => (K z).restrictScalars ℝ)
        Φ Φ.symm J (fun z => complexFrameToRealEquiv (q z).symm) a k y := rfl

/-- The actual transported complex coefficient in its fixed model fiber.
The zero extension is a totalization only; smoothness is asserted on the
actual open chart target. -/
def complexHeatCoefficientInChartModel (k : ℕ) (y : M) : F →L[ℂ] F := by
  classical
  exact if hy : y ∈ Φ.target then
    (q y).toContinuousLinearMap.comp
      (complexHeatCoefficientInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y hy)
  else 0

/-- The transported operator evaluates to the SAME recursive column followed
by the SAME output coframe. -/
theorem complexHeatCoefficientInChartModel_apply (k : ℕ) (y : M)
    (hy : y ∈ Φ.target) (a : F) :
    complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y a =
      q y (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k y) := by
  simp only [complexHeatCoefficientInChartModel, dite_eq_left hy, ContinuousLinearMap.comp_apply]
  rfl

/-- The SAME complex operator field is smooth over the REAL chart base, by
proved regularity of its actual columns. This is not holomorphic smoothness. -/
theorem contMDiffOn_complexHeatCoefficientInChartModel (k : ℕ) :
    ContMDiffOn I 𝓘(ℝ, F →L[ℂ] F) ∞
      (complexHeatCoefficientInChartModel g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k)
      Φ.target := by
  let : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  apply contMDiffOn_complex_clm_of_pointwise
  intro a
  have hcol := contMDiffOn_complexFrameTransportCoefficient g cov hcov K hK Φ hstar hJ hJpos q hq hqi a k
  have hcoord : ContMDiffOn I 𝓘(ℝ, F) ∞
      (fun y => q y (complexFrameTransportCoefficient g cov K Φ Φ.symm J (fun z => (q z).symm) a k y))
      Φ.target :=
    contMDiff_snd.comp_contMDiffOn (hq.comp hcol (fun _ hy => hy))
  apply hcoord.congr
  intro y hy
  exact complexHeatCoefficientInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex k y hy a

/-- At the center the leading original-fiber map is the identity. The source
fiber is explicitly retained by composing with its SAME center coframe. -/
theorem complexHeatCoefficientInChartCLM_zero_center
    (h₀ : (0 : E) ∈ Φ.source) (hJ₀ : J 0 = 1) :
    (complexHeatCoefficientInChartCLM g cov hcov K hK Φ hstar hJ hJpos q hq hqi hcomplex
      0 (Φ 0) (Φ.map_source h₀)).comp (q (Φ 0)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (V (Φ 0)) := by
  ext ξ
  change (Real.sqrt (J (Φ.symm (Φ 0))))⁻¹ • (q (Φ 0)).symm (q (Φ 0) ξ) = ξ
  have hJcenter : J (Φ.symm.toPartialEquiv (Φ.toPartialEquiv 0)) = 1 :=
    (congrArg J (Φ.left_inv h₀)).trans hJ₀
  rw [hJcenter, Real.sqrt_one, inv_one, one_smul]
  exact (q (Φ 0)).symm_apply_apply ξ

end IndexTheory.SpinCIndex
