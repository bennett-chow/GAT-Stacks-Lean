/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeFlowDifferential
import RicciFlow.Analysis.ODE.OrderedFlow

/-! # The actual differential of ordered inverse-coframe flows

The resulting coframe differential is independent of the initial point.
Its formula keeps the flow order and the negative adjoint sign explicit.
-/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [Fintype κ]
private local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered-flow differential is a recursively ordered sum of
transported columns. Its coframe coefficients depend only on the times and
the original constant coefficients, and not on the initial point. -/
theorem coframe_orderedFlow_mfderiv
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
    (l : List κ) (p : M) (t w : κ → ℝ) :
    omega (orderedFlow (fun i z => (omega z).symm (v i)) hcomplete l t p)
      (mfderiv 𝓘(ℝ, κ → ℝ) I
        (fun s => orderedFlow (fun i z => (omega z).symm (v i)) hcomplete l s p) t w) =
      l.foldr (fun i a => w i • v i + NormedSpace.exp (t i • -(B (v i))) a) 0 := by
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (v i)
  have hV (i : κ) :=
    contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf (v i)
  induction l with
  | nil =>
    simp only [orderedFlow, mfderiv_const, List.foldr_nil]
    exact (omega p).map_zero
  | cons i l ih =>
    have hk : ContMDiff 𝓘(ℝ, κ → ℝ) I ∞
        (fun s => orderedFlow V hcomplete l s p) :=
      (contMDiff_orderedFlow_joint V hV hcomplete l).comp
        (contMDiff_id.prodMk contMDiff_const)
    have hd := coframe_flow_comp_mfderiv f hcover theta htheta omega hinverse hf B hMC
      (v i) (hcomplete i) (fun s : κ → ℝ => s i)
      (fun s => orderedFlow V hcomplete l s p) isOpen_univ
      (contDiff_apply ℝ ℝ i).contDiffOn hk.contMDiffOn (mem_univ t) w
    have hproj : fderiv ℝ (fun s : κ → ℝ => s i) t w = w i := by
      exact congrArg (fun A : (κ → ℝ) →L[ℝ] ℝ => A w)
        (ContinuousLinearMap.proj i).hasFDerivAt.fderiv
    rw [hproj] at hd
    change omega (orderedFlow V hcomplete (i :: l) t p)
      (mfderiv 𝓘(ℝ, κ → ℝ) I (fun s => orderedFlow V hcomplete (i :: l) s p) t w) = _
    rw [List.foldr_cons]
    exact hd.trans (congrArg (fun z => w i • v i + NormedSpace.exp (t i • -(B (v i))) z) ih)

end LocalCoframe
