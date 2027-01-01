/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedCoframeFlow
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # Actual local ordered-flow coordinates for a complete Lie coframe -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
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

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- At zero times, the true ordered-flow differential is the original
basis synthesis map after applying the actual coframe. -/
theorem coframe_orderedFlow_basis_mfderiv_zero (p : M) (w : κ → ℝ) :
    omega p (mfderiv 𝓘(ℝ, κ → ℝ) I
      (fun s => orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
        Finset.univ.toList s p) 0 w) = b.equivFun.symm w := by
  classical
  have h := coframe_orderedFlow_mfderiv f hcover theta htheta omega hinverse hf B hMC
    b hcomplete Finset.univ.toList p 0 w
  rw [orderedFlow_zero] at h
  simp only [Pi.zero_apply, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self] at h
  have hfold (l : List κ) :
      l.foldr (fun i a => w i • b i + a) 0 = (l.map (fun i => w i • b i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
  rw [hfold, Finset.sum_map_toList, ← b.equivFun_symm_apply] at h
  exact h

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual ordered flows along a coefficient basis form a smooth local
coordinate chart at every initial point. Invertibility comes from the
computed differential; a local chart is not supplied as an assumption. -/
theorem isLocalDiffeomorphAt_orderedFlow_basis_zero (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, κ → ℝ) I ∞
      (fun s => orderedFlow (fun i z => (omega z).symm (b i)) hcomplete
        Finset.univ.toList s p) 0 := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  let C : (κ → ℝ) → M := fun s => orderedFlow V hcomplete Finset.univ.toList s p
  have hV (i : κ) :=
    contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf (b i)
  have hC : ContMDiff 𝓘(ℝ, κ → ℝ) I ∞ C :=
    (contMDiff_orderedFlow_joint V hV hcomplete Finset.univ.toList).comp
      (contMDiff_id.prodMk contMDiff_const)
  let A : (κ → ℝ) ≃L[ℝ] F := b.equivFun.symm.toContinuousLinearEquiv.trans (omega p).symm
  have hd : mfderiv 𝓘(ℝ, κ → ℝ) I C 0 = A.toContinuousLinearMap := by
    ext w
    apply (omega p).injective
    change omega p (mfderiv 𝓘(ℝ, κ → ℝ) I C 0 w) =
      omega p ((omega p).symm (b.equivFun.symm w))
    rw [(omega p).apply_symm_apply]
    exact coframe_orderedFlow_basis_mfderiv_zero f hcover theta htheta omega hinverse hf
      B hMC b hcomplete p w
  apply isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv C
    (hC.contMDiffOn (s := univ)) isOpen_univ 0 (mem_univ _) A
  have h := (hC.mdifferentiableAt (x := (0 : κ → ℝ)) (by simp)).hasMFDerivAt
  rwa [hd] at h

end LocalCoframe
