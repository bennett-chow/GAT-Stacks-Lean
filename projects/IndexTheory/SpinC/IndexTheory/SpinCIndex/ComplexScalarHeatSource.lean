import IndexTheory.SpinCIndex.ScalarColumnLaplacian
import IndexTheory.SpinCIndex.ComplexChartConnection
import IndexTheory.SpinCIndex.ComplexHeatSource

/-! # The actual first heat source on scalar identity columns

This comparison starts from the unchanged recursively defined coefficient and
its actual geometric source. The complex column fields are tied to the original
connection by scalar restriction on a germ. Neither the source nor its trace
is supplied as a desired differential expression.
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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F

variable [IsContMDiffRiemannianBundle I 1 F V]
  (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (K : ∀ y, V y →L[ℂ] V y)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (F →L[ℝ] F)
      (fun y => V y →L[ℝ] V y))))
  (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
  (hstar : StarConvex ℝ 0 Φ.source)
  {J : E → ℝ} (hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source)
  (hJpos : ∀ v ∈ Φ.source, 0 < J v)
  (q : ∀ y, V y ≃ₗᵢ[ℂ] F)
  (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) (TotalSpace.proj ⁻¹' Φ.target))
  (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)

/-- At every actual chart point, the ORIGINAL first source is the original
scalar-column Laplacian minus the SAME conjugated potential. Frame and scalar
regularity are derived from the chart data, not added as independent inputs. -/
theorem complexHeatCoefficientSourceInChartModel_zero_scalar_of_columnField
    {x : M} (hx : x ∈ Φ.target)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (e i)) x)
    (C : ∀ y : M, TangentSpace I y →L[ℝ] (F →L[ℂ] F))
    (hC : ∀ᶠ y in 𝓝 x, ∀ X : TangentSpace I y,
      (C y X).restrictScalars ℝ = columnConnectionForm cov (realUnitaryCoframe q) y X) :
    let ρ := fun y => (Real.sqrt (J (Φ.symm y)))⁻¹
    complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos
      (fun y => (q y).toContinuousLinearEquiv) hq hqi hcomplex 0 x =
      scalarColumnExpression I ρ e (fun i y => C y (e i y)) x
        (fun i => LeviCivita g (e i) x (e i x))
        (fun i => C x (LeviCivita g (e i) x (e i x))) -
      (q x).toContinuousLinearEquiv.conjContinuousAlgEquiv (K x) * (ρ x • 1) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hcov
  let ρ := fun y => (Real.sqrt (J (Φ.symm y)))⁻¹
  have hJx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => J (Φ.symm y)) x :=
    ((hJ.comp Φ.symm.contMDiffOn (fun _ hy => Φ.map_target hy)).contMDiffAt
      (Φ.open_target.mem_nhds hx))
  have hρ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ρ x := by
    have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (J (Φ.symm y))) x :=
      (Real.contDiffAt_sqrt (hJpos _ (Φ.map_target hx)).ne').contMDiffAt.comp x hJx
    exact (hs.inv₀ (Real.sqrt_pos.mpr (hJpos _ (Φ.map_target hx))).ne').of_le (by simp)
  have hq2 := eventually_contMDiffAt_chart_inverseFrame Φ q hqi hx
  have hB (i) : (fun y => (C y (e i y)).restrictScalars ℝ) =ᶠ[𝓝 x]
      fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y) :=
    hC.mono (fun y hy => hy (e i y))
  have hCe (X : TangentSpace I x) :
      complexColumnConnectionForm cov hcomplex q
        (fun w => (hq2.self_of_nhds w).of_le (by norm_num)) X = C x X := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact (congrArg (fun T : F →L[ℝ] F => T ξ) (hC.self_of_nhds X)).symm
  apply ContinuousLinearMap.ext
  intro ξ
  rw [complexHeatCoefficientSourceInChartModel_apply g cov hcov K hK Φ hstar hJ hJpos
    (fun y => (q y).toContinuousLinearEquiv) hq hqi hcomplex 0 x hx ξ]
  change q x (rawBundleConnLap g cov (fun y => ρ y • (q y).symm ξ) x -
    K x (ρ x • (q x).symm ξ)) = _
  rw [map_sub, column_rawBundleConnLap_scalar_of_frameRegularity g cov hcomplex q hq2 hρ
    e he heDiff (fun i y => C y (e i y)) hB ξ]
  simp_rw [hCe]
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearMap.map_smul_of_tower]
  congr 1
  exact LinearMapClass.map_smul_of_tower (q x) (ρ x) (K x ((q x).symm ξ))

/-- The actual first source uses the complex connection field constructed
from this SAME frame. No separate field-matching premise remains. -/
theorem complexHeatCoefficientSourceInChartModel_zero_scalar
    {x : M} (hx : x ∈ Φ.target)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (e i)) x) :
    let ρ := fun y => (Real.sqrt (J (Φ.symm y)))⁻¹
    let C := complexChartColumnConnectionForm cov Φ q hqi hcomplex
    complexHeatCoefficientSourceInChartModel g cov hcov K hK Φ hstar hJ hJpos
      (fun y => (q y).toContinuousLinearEquiv) hq hqi hcomplex 0 x =
      scalarColumnExpression I ρ e (fun i y => C y (e i y)) x
        (fun i => LeviCivita g (e i) x (e i x))
        (fun i => C x (LeviCivita g (e i) x (e i x))) -
      (q x).toContinuousLinearEquiv.conjContinuousAlgEquiv (K x) * (ρ x • 1) := by
  apply complexHeatCoefficientSourceInChartModel_zero_scalar_of_columnField g cov hcov K hK
    Φ hstar hJ hJpos q hq hqi hcomplex hx e he heDiff
  filter_upwards [Φ.open_target.mem_nhds hx] with y hy X
  exact complexChartColumnConnectionForm_restrictScalars cov Φ q hqi hcomplex hy X

end IndexTheory.SpinCIndex
