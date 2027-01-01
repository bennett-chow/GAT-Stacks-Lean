/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorCylinderSwitch
import RicciFlow.VolumeDichotomy.SignedScalarSwitch

/-! # Paying the differentiated scalar multiplier on the cylindrical switching band -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- At sufficiently large potential on the scalar band from two to four, a small ordered
curvature ratio makes the scalar gradient small and bounds the scalar weight below. -/
def SignedScalarSwitchingBand (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ ((μ 1 + μ 2) / μ 0 ≤ t →
          normGradSqFun g (metricScalarAt g) x < ε ∧
          ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T x)

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Use the ordered switching-band estimate to control the scalar multiplier derivatives. -/
theorem original_signed_scalar_derivative_absorption_of_switching_band
    (margin : SignedScalarSwitchingBand g f)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ ((μ 1+μ 2)/μ 0 ≤ t →
          ∀ T p D h₁ h₂ : ℝ, 4 ≤ T → p ≤ 1 → 1/2 ≤ D → h₁ ≤ 0 →
            h₂ ≤ (1+p)*|h₁|/metricScalarAt g x →
          let Z := normGradSqFun g (metricScalarAt g) x
          D*(h₁*scalarWeightH g f T x + h₂*Z) + C*Real.sqrt Z*|h₁| ≤ -|h₁|/16) := by
  let r := 1/(16*(C+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hc : C*r ≤ 1/16 := by
    dsimp only [r]
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 16*(C+1))]
    linarith
  obtain ⟨t,F,ht,hF,hx⟩ := margin
    (lt_min (by norm_num : (0:ℝ) < 1/4) (sq_pos_of_pos hr))
  refine ⟨t,F,ht,hF,?_⟩
  intro x hfx hS hS'
  obtain ⟨v,μ,hv,hon,hd,hu,hz,hsmall⟩ := hx x hfx hS hS'
  refine ⟨v,μ,hv,hon,hd,hu,hz,?_⟩
  intro hratio T p D h₁ h₂ hT hp hD hh₁ hh₂ Z
  obtain ⟨hZ,hH⟩ := hsmall hratio
  have hpos : 0 ≤ Z := normGradSqFun_nonneg g (metricScalarAt g) x
  have hZ₁ : Z ≤ 1/4 := hZ.le.trans (min_le_left _ _)
  have hZ₂ : Z ≤ r^2 := hZ.le.trans (min_le_right _ _)
  have hroot := (Real.sqrt_le_sqrt hZ₂).trans_eq (Real.sqrt_sq hr.le)
  have hcost := (mul_le_mul_of_nonneg_left hroot hC).trans hc
  have hratio' : (1+p)*Z/metricScalarAt g x ≤ (1/2)/2 := by
    apply (div_le_iff₀ (by linarith : 0 < metricScalarAt g x)).mpr
    linarith only [mul_le_mul_of_nonneg_right (show 1+p ≤ 2 by linarith) hpos,hZ₁,hS]
  have hneg := scalar_switch_derivative_margin hpos hh₁ hh₂ (hH T hT) hratio'
  have hcalc := mul_le_mul_of_nonneg_left hneg (by linarith : 0 ≤ D)
  have hrem := mul_le_mul_of_nonneg_right hcost (abs_nonneg h₁)
  nlinarith only [hcalc,hrem,mul_le_mul_of_nonneg_right hD (abs_nonneg h₁)]

/-- On the switching band one fixed ratio threshold pays the differentiated scalar
multiplier cost with an explicit remaining negative margin, uniformly in T and p.
The prefactor lower bound 1/2 follows from L=(1−ρ)S/2 for ρ≤1/2. -/
theorem original_signed_scalar_derivative_absorption_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
        v 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ ∧
        μ 1 ≤ μ 2 ∧ μ 2 ≤ μ 0 ∧ ((μ 1+μ 2)/μ 0 ≤ t →
          ∀ T p D h₁ h₂ : ℝ, 4 ≤ T → p ≤ 1 → 1/2 ≤ D → h₁ ≤ 0 →
            h₂ ≤ (1+p)*|h₁|/metricScalarAt g x →
          let Z := normGradSqFun g (metricScalarAt g) x
          D*(h₁*scalarWeightH g f T x + h₂*Z) + C*Real.sqrt Z*|h₁| ≤ -|h₁|/16) := by
  exact original_signed_scalar_derivative_absorption_of_switching_band
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hC

end RicciFlow.VolumeDichotomy
