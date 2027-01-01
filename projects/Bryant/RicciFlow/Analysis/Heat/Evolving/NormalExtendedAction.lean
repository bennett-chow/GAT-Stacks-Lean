/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The actual pointwise parametrix action on the closed triangle

Only the diagonal is set to identity. Its actual finite chart observations
are the already checked extended chart action, and the single endpoint
change does not alter the actual time integral.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The original pointwise action with only the diagonal value replaced by identity. -/
def NormalParametrixAtlas.extendedAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s t : ℝ) (φ : M → ℝ) : M → ℝ :=
  if s = t then φ else normalParametrixOperator g d.coefficients d.domain d.radius N s t φ

/-- The actual identity extension retains finite spatial regularity on the
closed triangle, with no additional input derivative. -/
theorem NormalParametrixAtlas.contMDiff_extendedAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {s t : ℝ} (ht : t ∈ J) (hst : s ≤ t) :
    ContMDiff I 𝓘(ℝ, ℝ) m (d.extendedAction b g Q N s t φ) := by
  by_cases he : s = t
  · simpa only [extendedAction, ite_eq_left he] using hφ
  · have hj := d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ.continuous
    have hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) :=
      contMDiff_parameter_slice (V := ℝ) (m := m)
        (f := fun u x => normalParametrixOperator g d.coefficients d.domain d.radius N s u φ x)
        (hj.of_le (by simp)) ⟨ht, lt_of_le_of_ne hst he⟩
    simpa only [extendedAction, ite_eq_right he] using hU

/-- Observing the actual scalar extension gives exactly the existing extended
chart action, with no changed core or fabricated jet field. -/
theorem NormalParametrixAtlas.observation_extendedAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {s t : ℝ} (ht : t ∈ J) (hst : s ≤ t)
    (hA : ContMDiff I 𝓘(ℝ, ℝ) m (d.extendedAction b g Q N s t φ)) :
    finiteChartJetObservation d.cores m (d.extendedAction b g Q N s t φ) hA =
      d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, t) := by
  by_cases he : s = t
  · subst t
    rw [d.extendedOperatorChartJet_diag]
    exact finiteChartJetObservation_congr d.cores m hA hφ (by simp only [extendedAction, ite_true])
  · have hj := d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ.continuous
    have hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) :=
      contMDiff_parameter_slice (V := ℝ) (m := m)
        (f := fun u x => normalParametrixOperator g d.coefficients d.domain d.radius N s u φ x)
        (hj.of_le (by simp)) ⟨ht, lt_of_le_of_ne hst he⟩
    rw [d.extendedOperatorChartJet_pos b g Q hJ N m φ hφ ht (lt_of_le_of_ne hst he) hU]
    exact finiteChartJetObservation_congr d.cores m hA hU (by
      simp only [extendedAction, ite_eq_right he])

omit [I.Boundaryless] in
/-- The endpoint identity extension does not change the original actual time
integral, for arbitrary inputs and even reversed or coinciding integration endpoints. -/
theorem NormalParametrixAtlas.intervalIntegral_extendedAction
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s t : ℝ) (f : ℝ → M → ℝ) (x : M) :
    (∫ r in s..t, d.extendedAction b g Q N r t (f r) x) =
      ∫ r in s..t, normalParametrixOperator g d.coefficients d.domain d.radius N r t (f r) x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with r hr _
  simp only [extendedAction, ite_eq_right hr]

end HeatParametrix
