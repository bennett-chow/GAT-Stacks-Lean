/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedOuterScalarCost

/-! # The scalar multiplier on the outer switching region -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For each positive ratio threshold, one exponent p₀>0 controls the whole
outer switching region at once. It precedes the joining parameter N, the scale ρ,
the point, the Gaussian temperature and the multiplier data. -/
theorem original_signed_outer_scalar_cost_absorbed_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {t : ℝ} (ht : 0 < t) :
    ∃ d p₀ F : ℝ, 0 < d ∧ 0 < p₀ ∧ 11 ≤ F ∧ ∀ x, F ≤ f x →
      2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      ∀ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x)) (μ : Fin 3 → ℝ),
      v 0 = potentialUnitNormal g f x →
      (∀ i j, g.inner x (v i) (v j) = if i=j then 1 else 0) →
      pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μ →
      μ 1 ≤ μ 2 → μ 2 ≤ μ 0 → t ≤ (μ 1+μ 2)/μ 0 →
      ∀ T p ρ h dh ddh : ℝ, 4 ≤ T → 0 ≤ p → p ≤ p₀ → 0 ≤ ρ → ρ ≤ 1/2 →
        0 ≤ h → dh ≤ 0 → |dh| ≤ p*h/metricScalarAt g x →
        ddh ≤ (1+p)*|dh|/metricScalarAt g x →
        h*(1-ρ)*calibrationOperator g f (halfScalarWeight g) x +
          (1-ρ)*(metricScalarAt g x/2)*(dh*scalarWeightH g f T x +
          ddh*normGradSqFun g (metricScalarAt g) x) ≤ -(d/4)*h := by
  obtain ⟨B,hB,hbound⟩ := original_signed_switch_cost_bounds_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude
  obtain ⟨m,hm,hgaps⟩ := original_signed_scalar_switch_gaps_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  let d := m^2*t
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨p₀,hp₀,hcost⟩ := signed_outer_derivative_cost_absorbed hB hd
  obtain ⟨F,hF,hgap⟩ := hgaps t 1 ht one_pos
  refine ⟨d,p₀,F,hd,hp₀,hF,?_⟩
  intro x hx hS hS' v μ hv hON hdiag hu hz hratio T p ρ h dh ddh hT hp hp' hρ hρ' hh hdh hs hdd
  obtain ⟨hZ,hH⟩ := hbound x hS hS'
  have hq := (hgap x hx (by linarith) v μ hv hON hdiag hu hz).1 hratio
  exact hcost p hp hp' _ _ _ _ _ _ _ _ hS hS' (hH T hT)
    (normGradSqFun_nonneg g (metricScalarAt g) x) hZ hh hdh hs hdd hq hρ hρ'

end RicciFlow.VolumeDichotomy
