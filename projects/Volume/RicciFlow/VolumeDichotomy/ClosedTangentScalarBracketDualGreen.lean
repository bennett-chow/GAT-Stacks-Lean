/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSourceGreen

/-! # The exact additional gradient term for an adjoint multiplier

Multiplying the scalar source by a dual test changes weighted integration
by parts. The additional gradient of that test is retained explicitly.
All terms use the same actual closed kernel and conjugate measure.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The spatial Green identity with a genuine signed multiplier. Its
gradient contributes an explicit additional term. Integrability is derived
from the original compact source and kernel, rather than assumed. -/
theorem closedTangent_source_defect_weighted_green_multiplier
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (e u v : M → ℝ) (he : ContMDiff I 𝓘(ℝ) ∞ e)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    let ν := conjugateKernelMeasure g K T p s
    let f := kernelPotential g K s T p
    let A (x : M) := v x*(g s).inner x (gradientFun (g s) e x) (gradientFun (g s) u x)
    let B (x : M) := e x*(v x*((g s).inner x (gradientFun (g s) f x)
      (gradientFun (g s) u x)-sliceLaplacian g s u x)-
        (g s).inner x (gradientFun (g s) v x) (gradientFun (g s) u x))
    Integrable A ν ∧ Integrable B ν ∧ (∫ x, A x ∂ν) = ∫ x, B x ∂ν := by
  intro ν f A B
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  let C (x : M) := e x*(g s).inner x (gradientFun (g s) v x) (gradientFun (g s) u x)
  let D (x : M) := (v x*e x)*((g s).inner x (gradientFun (g s) f x)
    (gradientFun (g s) u x)-sliceLaplacian g s u x)
  have hAc : Continuous A :=
    hv.continuous.mul (WithBoundary.continuous_g_inner_gradFun_gradFun (g s) he hu)
  have hAi : Integrable A ν :=
    hAc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCc : Continuous C :=
    he.continuous.mul (WithBoundary.continuous_g_inner_gradFun_gradFun (g s) hv hu)
  have hCi : Integrable C ν :=
    hCc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := closedTangent_source_defect_weighted_green hK has hsT hTb p
    (fun x => v x*e x) u (hv.mul he) hu
  have hDi : Integrable D ν := hh.2.1
  have heq : (fun x => (g s).inner x (gradientFun (g s) (fun y => v y*e y) x)
      (gradientFun (g s) u x)) = fun x => A x+C x := by
    funext x
    rw [gradientFun_mul (g s) (hv.mdifferentiable (by simp) x) (he.mdifferentiable (by simp) x)]
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
    rfl
  have hsum : (∫ x, A x ∂ν)+(∫ x, C x ∂ν) = ∫ x, D x ∂ν := by
    have h := hh.2.2
    rw [heq,integral_add hAi hCi] at h
    exact h
  have hBC : ∀ x, D x-C x = B x := by intro x; dsimp only [D,C,B]; ring
  have hBi : Integrable B ν := (hDi.sub hCi).congr (Eventually.of_forall hBC)
  refine ⟨hAi,hBi,?_⟩
  calc
    (∫ x, A x ∂ν) = (∫ x, D x ∂ν)-(∫ x, C x ∂ν) := by linarith only [hsum]
    _ = ∫ x, D x-C x ∂ν := (integral_sub hDi hCi).symm
    _ = ∫ x, B x ∂ν := integral_congr_ae (Eventually.of_forall hBC)

end RicciFlow.VolumeDichotomy
