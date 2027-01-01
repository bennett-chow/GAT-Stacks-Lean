/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the three terms of the weak current test.
-/
import ChartDdc
import ChartFrame
import RegularCurrent
import ChartCurrent

/-! # Local integrals of the current

The background and moving terms use the same wedge pairing.
The potential term uses the complex Hessian of the same test.
Only the choice of Haar measure contributes a constant.
-/

noncomputable section
open Set Filter MeasureTheory Bundle IsManifold Manifold
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V] {m : ℕ}
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "IC" => 𝓘(ℂ, E)

omit [FiniteDimensional ℂ E] in
private theorem chart_wedge_zero (b : Module.Basis (Fin (m + 2)) ℝ E)
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) : chartWedge b α 0 = 0 := by
  have h : chartWedge b α ((0 : ℝ) • (0 : E [⋀^Fin m]→L[ℝ] ℝ)) = 0 := by
    unfold chartWedge
    rw [ContinuousAlternatingMap.wedge_smul, ContinuousAlternatingMap.domDomCongr_smul,
      zero_smul]
    rfl
  rwa [zero_smul] at h

/-- A two-form tested against the extension reads as a wedge coefficient
in the model. The support allows integration over the entire model. -/
theorem chart_pair_form (b : Module.Basis (Fin (m + 2)) ℝ E)
    {c : OpenPartialHomeomorph V E} {K : Set E} (hs : K ⊆ c.target)
    {σ : Form E V m} {τ : Form E E m} (hτ : VanishesOff τ K)
    (h : ∀ z ∈ c.target, chartPullback c σ z = τ z) (A : Form E V 2) :
    chartTopIntegral c b (castForm (Nat.add_comm 2 m) (wedge A σ)) =
      |b.det (modelBasisFin b)| *
        ∫ z, chartWedge b (chartTwoForm A c.symm z) (τ z) ∂modelHaar := by
  rw [← integral_addHaar_model b]
  refine (setIntegral_congr_fun c.open_target.measurableSet ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  · intro z hz
    rw [chartTopCoefficient_eq_chartPullback, chartPullback_castForm_wedge, h z hz]
    rfl
  intro z hz
  exact (congrArg (chartWedge b (chartTwoForm A c.symm z)) (hτ z fun hK => hz (hs hK))).trans
    (chart_wedge_zero b _)

/-- Read the initial potential term in the same coordinates and measure. -/
theorem chart_pair_potential (b : Module.Basis (Fin (m + 2)) ℝ E)
    {c : OpenPartialHomeomorph V E} (hc : c ∈ maximalAtlas IC ∞ V)
    {K : Set E} (hK : IsCompact K) (hs : K ⊆ c.target)
    {σ : Form E V m} {τ : Form E E m} (hτ : VanishesOff τ K)
    (h : ∀ z ∈ c.target, chartPullback c σ z = τ z) (u : V → ℝ) :
    weightedChartIntegral c b u (formDdc jPullbackSmooth σ) =
      |b.det (modelBasisFin b)| *
        ∫ z, u (c.symm z) * formDdc jPullbackSmooth τ z b ∂modelHaar := by
  rw [← integral_addHaar_model b]
  refine (setIntegral_congr_fun c.open_target.measurableSet ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
  · intro z hz
    exact congrArg (fun L : E [⋀^Fin (m + 2)]→L[ℝ] ℝ => u (c.symm z) * L b)
      (test_ddc_in_chart hc h z hz)
  intro z hz
  have hz' : z ∉ K := fun hK' => hz (hs hK')
  have hzero : VanishesOff (formDdc jPullbackSmooth τ) K :=
    vanishesOff_exteriorDerivative hK (vanishesOff_formDc jPullbackSmooth hK hτ)
  rw [hzero z hz', show (0 : TangentSpace 𝓘(ℝ, E) z [⋀^Fin (m + 2)]→L[ℝ] ℝ) b = 0 from rfl,
    mul_zero]

end MMPCheck
end
