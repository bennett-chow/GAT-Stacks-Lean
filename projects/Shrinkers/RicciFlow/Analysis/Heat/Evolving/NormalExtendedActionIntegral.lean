/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalExtendedAction
import RicciFlow.Analysis.IntegralKernel.ContinuousKernelAction

/-!
# Actual compact-input integrals commute with the parametrix action

Integrating the original correction in its earlier pole against the fixed
original slice volume produces a genuine finite-smooth forcing. Continuous
initial data require no spatial derivatives. Causality gives the zero initial
forcing and continuous actual spatial observations on the original closed slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

omit [I.Boundaryless] in
/-- The actual identity-extended parametrix commutes with a continuous
weighted integral over a compact input parameter, including its diagonal.
Actual product integrability is supplied by the continuous compact kernels. -/
theorem NormalParametrixAtlas.extendedAction_integral
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {s t : ℝ} (ht : t ∈ J) (hst : s ≤ t)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] (f : P → M → ℝ) (φ : P → ℝ)
    (hf : Continuous (Function.uncurry f)) (hφ : Continuous φ) (x : M) :
    d.extendedAction b g Q N s t (fun v => ∫ y, φ y * f y v ∂μ) x =
      ∫ y, φ y * d.extendedAction b g Q N s t (f y) x ∂μ := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  by_cases he : s = t
  · simp only [extendedAction, ite_eq_left he]
  · have hlt : s < t := lt_of_le_of_ne hst he
    let k : M → ℝ := fun v => normalParametrix g d.coefficients d.domain d.radius N s (t, v, x)
    have hk : Continuous k := by
      have h := (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
        d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
        d.cutoff_zero).continuousOn
      exact h.comp_continuous (continuous_const.prodMk
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (fun v => ⟨hlt, d.full_base _ ht v⟩)
    simp only [extendedAction, ite_eq_right he, normalParametrixOperator]
    exact integral_continuous_kernel_action_swap μ
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) k
      (fun w : M × P => f w.2 w.1) φ hk (hf.comp continuous_swap) hφ

end HeatParametrix
