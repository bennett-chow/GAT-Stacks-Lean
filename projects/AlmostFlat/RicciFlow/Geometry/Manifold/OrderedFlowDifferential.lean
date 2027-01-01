/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFlowDifferential
import RicciFlow.Analysis.ODE.OrderedFlow

/-! # Varying-time and varying-initial-point ordered-flow differentials -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [Fintype κ]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered-flow differential with varying times and initial
point. The ordered recursion starts from the actual initial-map pullback,
so it applies to genuine compositions of flow families. -/
theorem coframe_orderedFlow_comp_mfderiv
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
    (v : κ → E)
    (hcomplete : ∀ i, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
      IsMIntegralCurve γ (fun z => (omega z).symm (v i)))
    (l : List κ) (τ : P → κ → ℝ) (k : P → M)
    {U : Set P} (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ U)
    (hk : ContMDiffOn 𝓘(ℝ, P) I ∞ k U) {x : P} (hx : x ∈ U) (w : P) :
    omega (orderedFlow (fun i z => (omega z).symm (v i)) hcomplete l (τ x) (k x))
      (mfderiv 𝓘(ℝ, P) I
        (fun y => orderedFlow (fun i z => (omega z).symm (v i)) hcomplete l (τ y) (k y))
        x w) =
      l.foldr (fun i a => (fderiv ℝ (fun y => τ y i) x w) • v i +
        NormedSpace.exp (τ x i • -(B (v i))) a)
        (omega (k x) (mfderiv 𝓘(ℝ, P) I k x w)) := by
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (v i)
  have hV (i : κ) :=
    contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf (v i)
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hkl : ContMDiffOn 𝓘(ℝ, P) I ∞
        (fun y => orderedFlow V hcomplete l (τ y) (k y)) U :=
      (contMDiff_orderedFlow_joint V hV hcomplete l).comp_contMDiffOn
        (hτ.contMDiffOn.prodMk hk)
    have hτi : ContDiffOn ℝ ∞ (fun y => τ y i) U :=
      (contDiff_apply ℝ ℝ i).comp_contDiffOn hτ
    have hd := coframe_flow_comp_mfderiv f hcover theta htheta omega hinverse hf B hMC
      (v i) (hcomplete i) (fun y => τ y i)
      (fun y => orderedFlow V hcomplete l (τ y) (k y)) hU hτi hkl hx w
    change omega (orderedFlow V hcomplete (i :: l) (τ x) (k x))
      (mfderiv 𝓘(ℝ, P) I
        (fun y => orderedFlow V hcomplete (i :: l) (τ y) (k y)) x w) = _
    rw [List.foldr_cons]
    exact hd.trans (congrArg (fun z => (fderiv ℝ (fun y => τ y i) x w) • v i +
      NormedSpace.exp (τ x i • -(B (v i))) z) ih)

end LocalCoframe
