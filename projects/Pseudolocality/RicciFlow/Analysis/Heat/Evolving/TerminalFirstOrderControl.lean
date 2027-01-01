/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TerminalFirstOrderGaussian
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback

/-! # One nonnegative control for all first-order terminal densities -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual density, absolute entropy, Fisher density and gradient norm,
combined without cancellation in the same moving metric. -/
def terminalFirstOrderControl (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (p : M) (T τ : ℝ) (x : M) : ℝ :=
  let u := terminalDensity K p T τ
  let Q := (g (T - τ)).inner x (gradientFun (g (T - τ)) u x)
    (gradientFun (g (T - τ)) u x)
  u x + |terminalPotential (Module.finrank ℝ E) K p T τ x * u x| + Q / u x + Real.sqrt Q

/-- At a positive density value, every absolute first-order term is bounded
by the same nonnegative control. -/
theorem terminal_first_order_control_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M) (T τ : ℝ)
    (x : M) (hp : 0 < terminalDensity K p T τ x) :
    let u := terminalDensity K p T τ
    let Q := (g (T - τ)).inner x (gradientFun (g (T - τ)) u x)
      (gradientFun (g (T - τ)) u x)
    0 ≤ terminalFirstOrderControl g K p T τ x ∧
      |u x| ≤ terminalFirstOrderControl g K p T τ x ∧
      |terminalPotential (Module.finrank ℝ E) K p T τ x * u x| ≤
        terminalFirstOrderControl g K p T τ x ∧
      |Q / u x| ≤ terminalFirstOrderControl g K p T τ x ∧
      |Real.sqrt Q| ≤ terminalFirstOrderControl g K p T τ x := by
  dsimp only
  have hQ := metric_inner_self_nonneg (g (T - τ)) x
    (gradientFun (g (T - τ)) (terminalDensity K p T τ) x)
  have hE := div_nonneg hQ hp.le
  have hG := Real.sqrt_nonneg ((g (T - τ)).inner x
    (gradientFun (g (T - τ)) (terminalDensity K p T τ) x)
    (gradientFun (g (T - τ)) (terminalDensity K p T τ) x))
  have hF := abs_nonneg (terminalPotential (Module.finrank ℝ E) K p T τ x *
    terminalDensity K p T τ x)
  simp only [terminalFirstOrderControl, abs_of_pos hp, abs_of_nonneg hE, abs_of_nonneg hG]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Smooth positive density gives a continuous actual first-order control.
There is no uniform positive lower-bound assumption. -/
theorem terminal_first_order_control_continuous [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M) (T : ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ))
    (hp : ∀ x, 0 < terminalDensity K p T τ x) :
    Continuous (terminalFirstOrderControl g K p T τ) := by
  have hf := (RicciFlow.Analysis.Entropy.contMDiff_perelmanPotential hu hp hτ
    (Module.finrank ℝ E)).continuous
  have hQ := normGradSqFun_continuous (g (T - τ)) hu
  exact ((hu.continuous.add (hf.mul hu.continuous).abs).add
    (hQ.div hu.continuous (fun x => (hp x).ne'))).add (Real.continuous_sqrt.comp hQ)

/-- Integrability of the nonnegative control gives genuine integrability of
all four actual components before any real integral identities are used. -/
theorem terminal_first_order_components_integrable [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (p : M) (T : ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ))
    (hp : ∀ x, 0 < terminalDensity K p T τ x) (μ : Measure M)
    (hi : Integrable (terminalFirstOrderControl g K p T τ) μ) :
    let u := terminalDensity K p T τ
    let Q := fun x => (g (T - τ)).inner x (gradientFun (g (T - τ)) u x)
      (gradientFun (g (T - τ)) u x)
    Integrable u μ ∧
      Integrable (fun x => terminalPotential (Module.finrank ℝ E) K p T τ x * u x) μ ∧
      Integrable (fun x => Q x / u x) μ ∧ Integrable (fun x => Real.sqrt (Q x)) μ := by
  have hf := (RicciFlow.Analysis.Entropy.contMDiff_perelmanPotential hu hp hτ
    (Module.finrank ℝ E)).continuous
  have hQ := normGradSqFun_continuous (g (T - τ)) hu
  have hE := hQ.div hu.continuous (fun x => (hp x).ne')
  have hG := Real.continuous_sqrt.comp hQ
  have hb := fun x => (terminal_first_order_control_bounds g K p T τ x (hp x)).2
  refine ⟨hi.mono' hu.continuous.aestronglyMeasurable ?_,
    hi.mono' (hf.mul hu.continuous).aestronglyMeasurable ?_,
    hi.mono' hE.aestronglyMeasurable ?_, hi.mono' hG.aestronglyMeasurable ?_⟩
  · exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using (hb x).1)
  · exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using (hb x).2.1)
  · exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using (hb x).2.2.1)
  · exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using (hb x).2.2.2)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
