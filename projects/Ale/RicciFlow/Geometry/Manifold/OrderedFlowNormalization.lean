/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowCoordinates

/-! # Exact original-model normalization of ordered-flow coordinates -/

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
/-- Reparameterizing the actual basis flows by the basis coordinate
isomorphism makes their zero differential exactly the original inverse
coframe, in the original coefficient norm. -/
theorem coframe_orderedFlow_native_mfderiv_zero (p : M) (w : E) :
    omega p (mfderiv 𝓘(ℝ, E) I
      (fun s => orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
        Finset.univ.toList (b.equivFunL s) p) 0 w) = w := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  have hV (i : κ) :=
    contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf (b i)
  let a := b.equivFunL
  have hflow : ContMDiff 𝓘(ℝ, κ → ℝ) I ∞
      (fun s => orderedFlow V hcomplete Finset.univ.toList s p) :=
    (contMDiff_orderedFlow_joint V hV hcomplete Finset.univ.toList).comp
      (f := fun s : κ → ℝ => (s, p)) (contMDiff_id.prodMk contMDiff_const)
  have ha : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, κ → ℝ) a 0 a.toContinuousLinearMap :=
    a.hasFDerivAt.hasMFDerivAt
  have hchain := mfderiv_comp (f := (a : E → κ → ℝ)) (0 : E)
    (hflow.mdifferentiableAt (by simp)) ha.mdifferentiableAt
  rw [map_zero, ha.mfderiv] at hchain
  have h := congrArg (fun A : E →L[ℝ] F => omega p (A w)) hchain
  change omega p (mfderiv 𝓘(ℝ, E) I
    (fun s => orderedFlow V hcomplete Finset.univ.toList (a s) p) 0 w) =
      omega p (mfderiv 𝓘(ℝ, κ → ℝ) I
        (fun s => orderedFlow V hcomplete Finset.univ.toList s p) 0 (a w)) at h
  rw [coframe_orderedFlow_basis_mfderiv_zero f hcover theta htheta omega hinverse hf
    B hMC b hcomplete] at h
  exact h.trans (b.equivFun.symm_apply_apply w)

end LocalCoframe
