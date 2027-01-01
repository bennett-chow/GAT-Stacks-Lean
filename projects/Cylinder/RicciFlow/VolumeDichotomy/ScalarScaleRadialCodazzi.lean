import RicciFlow.VolumeDichotomy.PotentialNormal
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! Quantitative radial curvature control from the soliton Codazzi identity. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- Lowering the public soliton commutator identifies the radial Rm slot. -/
theorem soliton_rm_gradient_eq_ricci_derivative_difference
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (h : gradientRicciSoliton g f σ) (x : M) (X Y Z : TangentSpace I x) :
    metricRm04 g x ![X,Y,Z,gradFun g f x] =
      iterCov g 2 (metricRicci g) 1 x ![X,Y,Z] -
        iterCov g 2 (metricRicci g) 1 x ![Y,X,Z] := by
  let cov := LeviCivita g
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞ := by
    simpa [cov, LeviCivita] using
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g)
  let Rm13 := CovariantDerivative.rm13Section (I := I) (M := M) cov hcov
  let Rm04 := metricRm04 g
  have hc := gradientRicciSoliton_nablaRic_comm h x X Y Z
  have hRm13 : rm13RealizesConnection cov Rm13 := rm13Section_realizes cov hcov
  have hRm04 : rm04RealizesConnection g cov Rm04 := by
    simpa [Rm04, metricRm04, cov, LeviCivita, metricCov] using
      (rm04Section_realizes g cov hcov)
  have hlower := (rm04LowersRm13At_of_realizes g cov Rm13 Rm04 hRm13 hRm04 x)
    X Y Z (gradFun g f x)
  have hdu : duSec f f.contMDiff x =
      dualToCotangent ((tangentFlatLinear g x) (gradFun g f x)) :=
    differential1FormFun_eq_metric_dual_gradientFun g f x
  rw [hdu] at hc
  have hc' := hc.trans hlower.symm
  have hv3 (A B C : TangentSpace I x) : vec3 A B C = ![A,B,C] := by
    funext k; fin_cases k <;> rfl
  have hv4 (A B C D : TangentSpace I x) : vec4 A B C D = ![A,B,C,D] := by
    funext k; fin_cases k <;> rfl
  simp only [hv3, hv4] at hc'
  simpa [iterCov, covStep, cov, LeviCivita, Rm04] using hc'.symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- A unit component of the genuine first covariant Ricci derivative is
controlled by a dimensional multiple of the genuine first Rm derivative. -/
theorem ricci_derivative_unit_component_abs_le
    (g : SmoothRiemannianMetric I M) (x : M) (X Y Z : TangentSpace I x)
    (hX : g.inner x X X = 1) (hY : g.inner x Y Y = 1) (hZ : g.inner x Z Z = 1) :
    |iterCov g 2 (metricRicci g) 1 x ![X,Y,Z]| ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ)^5) * curvDerivNorm 1 g x := by
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) := by
    simpa only [metricRicci, metricRm04, metricCov] using
      (levi_civita_ricci_section_eq_riemann_trace g)
  have hnorm : normSq0S g x 3 (iterCov g 2 (metricRicci g) 1 x) ≤
      (Module.finrank ℝ E : ℝ)^5 * normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x) := by
    rw [hRic]
    exact iterRic_normSq_le g (metricRm04 g) 1 x
  have hsqrt := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)^5)] at hsqrt
  have hjet : Real.sqrt (normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x)) =
      curvDerivNorm 1 g x := by
    rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  rw [hjet] at hsqrt
  have hb := abs_apply_le_norm0S g x 3 (iterCov g 2 (metricRicci g) 1 x) ![X,Y,Z]
  have hu (k : Fin 3) : g.inner x (![X,Y,Z] k) (![X,Y,Z] k) = 1 := by
    fin_cases k <;> assumption
  have hb' : |iterCov g 2 (metricRicci g) 1 x ![X,Y,Z]| ≤
      Real.sqrt (normSq0S g x 3 (iterCov g 2 (metricRicci g) 1 x)) := by
    simpa only [hu, Real.sqrt_one, Finset.prod_const_one, mul_one] using hb
  exact hb'.trans hsqrt

omit [SigmaCompactSpace M] in
/-- Quantitative radial Rm control from soliton commutation and first curvature jets. -/
theorem soliton_rm_potential_normal_abs_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (h : gradientRicciSoliton g f σ) (x : M) (X Y Z : TangentSpace I x)
    (hX : g.inner x X X = 1) (hY : g.inner x Y Y = 1) (hZ : g.inner x Z Z = 1) :
    |metricRm04 g x ![X,Y,Z,potentialUnitNormal g f x]| ≤
      (Real.sqrt (normGradSqFun g f x))⁻¹ *
        (2 * Real.sqrt ((Module.finrank ℝ E : ℝ)^5) * curvDerivNorm 1 g x) := by
  have hslot : metricRm04 g x ![X,Y,Z,potentialUnitNormal g f x] =
      (Real.sqrt (normGradSqFun g f x))⁻¹ *
        metricRm04 g x ![X,Y,Z,gradFun g f x] := by
    have he := (metricRm04 g x).map_update_smul
      (![X,Y,Z,gradFun g f x]) (3 : Fin 4) (Real.sqrt (normGradSqFun g f x))⁻¹
      (gradFun g f x)
    have hL : Function.update (![X,Y,Z,gradFun g f x]) (3 : Fin 4)
        ((Real.sqrt (normGradSqFun g f x))⁻¹ • gradFun g f x) =
        ![X,Y,Z,potentialUnitNormal g f x] := by
      funext k; fin_cases k <;> simp [potentialUnitNormal]
    have hR : Function.update (![X,Y,Z,gradFun g f x]) (3 : Fin 4)
        (gradFun g f x) = ![X,Y,Z,gradFun g f x] := by
      funext k; fin_cases k <;> simp
    simpa only [hL, hR, smul_eq_mul] using he
  rw [hslot, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    soliton_rm_gradient_eq_ricci_derivative_difference h]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h1 := ricci_derivative_unit_component_abs_le g x X Y Z hX hY hZ
  have h2 := ricci_derivative_unit_component_abs_le g x Y X Z hY hX hZ
  exact (abs_sub _ _).trans (by linarith)

end RicciFlow.VolumeDichotomy
