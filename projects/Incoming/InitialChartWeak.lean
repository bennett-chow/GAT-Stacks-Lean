/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace.
-/
import InitialChartMetric
import ScalarCurrent

/-! # Local weak attainment of the initial current

Test the coefficient of the metric on each constant real direction in
the preferred holomorphic chart. The initial potential is only paired
with derivatives of smooth compactly supported tests.
-/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The weak limit of ω(t) on the regular chart is A + ddᶜu. No value of
the evolving potential occurs in this hypothesis. The factor one half
comes from ddᶜu(v,Jv) in real coordinates. -/
def InitialWeakCurrent (g : ℝ → SmoothRiemannianMetric II M)
    (A : DifferentialForm II M 2) (u : M → ℝ) : Prop :=
  ∀ (x : M) (v : E) (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ (chartAt E x).target →
    Tendsto (fun t => ∫ y, initialChartMetric (g t) x v y * η y ∂modelHaar)
      (𝓝[>] 0) (𝓝 ((∫ y, scalarChartDiagonal A x v y * η y ∂modelHaar) +
        (∫ y, u ((chartAt E x).symm y) * scalarPlane v (Complex.I • v) η y ∂modelHaar) / 2))

/-- Subtract the fixed background and restrict all integrals to the
compact subchart containing the support of the test. -/
theorem initial_current_compact {g : ℝ → SmoothRiemannianMetric II M}
    {A : DifferentialForm II M 2} {u : M → ℝ} (h : InitialWeakCurrent g A u)
    (x : M) {L : Set E} (hL : IsCompact L) (hsub : L ⊆ (chartAt E x).target)
    (v : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ interior L) :
    Tendsto (fun t => ∫ y in L, 2 * (initialChartMetric (g t) x v y -
        scalarChartDiagonal A x v y) * η y ∂modelHaar)
      (𝓝[>] 0) (𝓝 (∫ y in L, u ((chartAt E x).symm y) *
        scalarPlane v (Complex.I • v) η y ∂modelHaar)) := by
  have hs' := hs.trans interior_subset
  have hc : HasCompactSupport η := hL.of_isClosed_subset (isClosed_tsupport η) hs'
  have hw := h x v η hη hc (hs'.trans hsub)
  have he (f : E → ℝ) : (∫ y in L, f y * η y ∂modelHaar) = ∫ y, f y * η y ∂modelHaar := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun hmem => hy (hs' hmem)), mul_zero]
  have he' (f : E → ℝ) :
      (∫ y in L, f y * scalarPlane v (Complex.I • v) η y ∂modelHaar) =
       ∫ y, f y * scalarPlane v (Complex.I • v) η y ∂modelHaar := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [scalarPlane_zero_off v (Complex.I • v) (fun hmem => hy (hs' hmem)), mul_zero]
  have hlim := (hw.sub_const (∫ y, scalarChartDiagonal A x v y * η y ∂modelHaar)).const_mul 2
  rw [add_sub_cancel_left, mul_div_cancel₀ _ two_ne_zero] at hlim
  rw [he']
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  have h₁ : IntegrableOn (fun y => initialChartMetric (g t) x v y * η y) L modelHaar :=
    (((initial_metric_continuous (g t) x v).mono hsub).mul
      hη.continuous.continuousOn).integrableOn_compact hL
  have h₂ : IntegrableOn (fun y => scalarChartDiagonal A x v y * η y) L modelHaar :=
    (((scalar_chart_diagonal_continuous A x v).mono hsub).mul
      hη.continuous.continuousOn).integrableOn_compact hL
  simp only [mul_assoc (2 : ℝ), sub_mul]
  rw [integral_const_mul, integral_sub h₁ h₂, he, he]

end MMPCheck
end
