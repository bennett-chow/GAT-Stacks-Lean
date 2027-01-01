/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowDifferential
import RicciFlow.Geometry.Manifold.OrderedFlowNormalization

/-! # Original-model coframe pullbacks of actual ordered flows -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [Fintype κ]
  (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
  (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
  (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
  (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
  (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
  (hf : ∀ i, ∀ y ∈ (f i).source,
    (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
      (omega y).toContinuousLinearMap)
  (B : E →L[ℝ] E →L[ℝ] E)
  (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
    fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
  (b : Module.Basis κ ℝ E)
  (hcomplete : ∀ i, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
    IsMIntegralCurve γ (fun z => (omega z).symm (b i)))

include hcover htheta hinverse hf hMC

set_option backward.isDefEq.respectTransparency false in
/-- Native-model ordered-flow parameter differentials have the same
actual coframe coefficients at every initial point. -/
theorem coframe_orderedFlow_native_mfderiv_eq (p q : M) (x : E) :
    let C := fun y z => orderedFlow (fun i w => (omega w).symm (b i)) hcomplete
      Finset.univ.toList (b.equivFunL y) z
    (omega (C x p)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, E) I (fun y => C y p) x) =
    (omega (C x q)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, E) I (fun y => C y q) x) := by
  classical
  generalize ha : b.equivFunL = a
  dsimp only
  ext w
  have hp := coframe_orderedFlow_comp_mfderiv f hcover theta htheta omega hinverse hf
    B hMC b hcomplete Finset.univ.toList a (fun _ => p) isOpen_univ
    a.contDiff.contDiffOn contMDiffOn_const (mem_univ x) w
  have hq := coframe_orderedFlow_comp_mfderiv f hcover theta htheta omega hinverse hf
    B hMC b hcomplete Finset.univ.toList a (fun _ => q) isOpen_univ
    a.contDiff.contDiffOn contMDiffOn_const (mem_univ x) w
  simp only [mfderiv_const, zero_apply, map_zero] at hp hq
  exact hp.trans hq.symm

end LocalCoframe
