/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowCovering
import RicciFlow.Geometry.Manifold.OrderedFlowCoframePullback
import RicciFlow.Geometry.Manifold.TransformationParameterTangent
import RicciFlow.Geometry.Manifold.InverseEvaluationCoframe
import RicciFlow.Geometry.LieGroup.CoframeBracketIdentification
import RicciFlow.Geometry.Manifold.CoframeVectorField

/-! # The actual integrating group and its normalized coframe covering -/

noncomputable section
open Set Manifold DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {Q E F H M ι κ : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] [Fintype κ]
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
/-- Complete coframe flows on a connected manifold construct an actual
connected Hausdorff Lie group in the original coefficient norm. Inverse
evaluation is a smooth covering, pulls the negative original coframe back
to the canonical left Maurer--Cartan form, and identifies the canonical
bracket as the negative original bilinear map. -/
theorem exists_orderedFlow_coframe_lieGroup (p₀ : M) :
    let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
    let hV := fun i => contMDiff_inverse_coframe_of_charts
      f hcover theta htheta omega hinverse hf (b i)
    let G := orderedFlowSubgroup V hV hcomplete Finset.univ.toList
    ∃ t : TopologicalSpace G,
      let _ := t
      ∃ c : ChartedSpace E G,
        let _ := c
        ∃ hLie : LieGroup 𝓘(ℝ, E) ∞ G,
          let _ := hLie
          T2Space G ∧ ConnectedSpace G ∧
          IsCoveringMap (fun g : G => ((g⁻¹ : G) : M ≃ₜ M) p₀) ∧
          IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (fun g : G => ((g⁻¹ : G) : M ≃ₜ M) p₀) ∧
          (∀ g : G, ∀ w : TangentSpace 𝓘(ℝ, E) g,
            -omega (((g⁻¹ : G) : M ≃ₜ M) p₀)
              (mfderiv 𝓘(ℝ, E) I (fun h : G => ((h⁻¹ : G) : M ≃ₜ M) p₀) g w) =
                LieGroup.maurerCartan g w) ∧
          ∀ u v : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅u, v⁆ = -B u v := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  let hV := fun i => contMDiff_inverse_coframe_of_charts
    f hcover theta htheta omega hinverse hf (b i)
  let l : List κ := Finset.univ.toList
  let G := orderedFlowSubgroup V hV hcomplete l
  let Φ : E → G := fun x => ⟨orderedFlowHomeomorph V hV hcomplete l (b.equivFunL x),
    orderedFlowHomeomorph_mem_orderedFlowSubgroup V hV hcomplete l (b.equivFunL x)⟩
  obtain ⟨e, he, hsource, C, hchart, hrest⟩ := exists_orderedFlow_covering_lieGroup
    f hcover theta htheta omega hinverse hf B hMC b hcomplete p₀
  let _ : TopologicalSpace G := C.toTopologicalSpace
  let _ : ChartedSpace E G := C.toChartedSpace
  obtain ⟨hLie, hHausdorff, hconnected, hcovering, -, hlocal, hΦ, haction⟩ := hrest
  let _ := hLie
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine ⟨C.toTopologicalSpace, C.toChartedSpace, hLie, hHausdorff, hconnected, ?_⟩
  have hzero : Φ 0 = 1 := by
    apply Subtype.ext
    change orderedFlowHomeomorph V hV hcomplete l (b.equivFunL 0) = 1
    rw [map_zero, orderedFlowHomeomorph_zero]
  have hG : G ≤ Homeomorph.coframeAffineSubgroup omega :=
    orderedFlowSubgroup_le_coframeAffineSubgroup f hcover theta htheta omega hinverse hf
      B hMC b hcomplete l
  have heval (p : M) : ContMDiff 𝓘(ℝ, E) I ∞ (fun g : G => (g : M ≃ₜ M) p) :=
    haction.comp (f := fun g : G => (g, p)) (contMDiff_id.prodMk contMDiff_const)
  have hΦeval (p : M) : ContMDiff 𝓘(ℝ, E) I ∞ (fun s => (Φ s : M ≃ₜ M) p) :=
    (heval p).comp hΦ
  have hfun (p : M) : (fun s => (Φ s : M ≃ₜ M) p) =
      (fun s => orderedFlow V hcomplete l (b.equivFunL s) p) :=
    funext (fun s => orderedFlowHomeomorph_apply V hV hcomplete l (b.equivFunL s) p)
  have hpull (p : M) (x : E) :
      (omega ((Φ x : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I (fun s => (Φ s : M ≃ₜ M) p) x) =
      (omega ((Φ x : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I (fun s => (Φ s : M ≃ₜ M) p₀) x) := by
    rw [hfun p, hfun p₀, congrFun (hfun p) x, congrFun (hfun p₀) x]
    exact coframe_orderedFlow_native_mfderiv_eq f hcover theta htheta omega hinverse hf
      B hMC b hcomplete p p₀ x
  have hcoeff := coframe_evaluation_mfderiv_eq omega G hG Φ p₀ hΦeval hpull
    e.toPartialEquiv he hchart
  have hdΦ := Homeomorph.mfderiv_parameter_zero_of_evaluationCharts G Φ p₀
    e.toPartialEquiv he hchart hzero hsource
  have hchain := mfderiv_comp (f := Φ) (g := fun g : G => (g : M ≃ₜ M) p₀) (0 : E)
    ((heval p₀).mdifferentiableAt (by simp)) (hΦ.mdifferentiableAt (by simp))
  rw [hzero, hdΦ] at hchain
  change mfderiv 𝓘(ℝ, E) I (fun s => (Φ s : M ≃ₜ M) p₀) 0 =
    (mfderiv 𝓘(ℝ, E) I (fun g : G => (g : M ≃ₜ M) p₀) 1).comp
      (ContinuousLinearMap.id ℝ E) at hchain
  rw [ContinuousLinearMap.comp_id] at hchain
  have hnorm (v : E) : omega p₀
      (mfderiv 𝓘(ℝ, E) I (fun g : G => (g : M ≃ₜ M) p₀) 1 v) = v := by
    rw [← hchain, hfun p₀]
    exact coframe_orderedFlow_native_mfderiv_zero f hcover theta htheta omega hinverse hf
      B hMC b hcomplete p₀ v
  let invD : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) G G ∞ := {
    toEquiv := Equiv.inv G
    contMDiff_toFun := contMDiff_inv _ _
    contMDiff_invFun := contMDiff_inv _ _ }
  have hcovInv : IsCoveringMap (fun g : G => ((g⁻¹ : G) : M ≃ₜ M) p₀) :=
    hcovering.comp_homeomorph invD.toHomeomorph
  have hlocalInv : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞
      (fun g : G => ((g⁻¹ : G) : M ≃ₜ M) p₀) := by
    intro g
    exact (invD.isLocalDiffeomorph g).comp (K := I) (P := M) (hlocal (g⁻¹))
  have hform := Homeomorph.neg_coframe_inverse_evaluation_eq_maurerCartan omega G p₀
    heval hcoeff hnorm
  refine ⟨hcovInv, hlocalInv, hform, ?_⟩
  let _ : FiniteDimensional ℝ E := Module.Finite.of_basis b
  apply LieGroup.bracket_eq_neg_of_coframe_pullback omega
    (fun v => contMDiff_inverse_coframe_of_charts f hcover theta htheta omega hinverse hf v) B ?_
    (fun g : G => ((g⁻¹ : G) : M ≃ₜ M) p₀) hlocalInv hform
  intro u v x
  obtain ⟨i, hi⟩ := hcover x
  exact mlieBracket_inverse_coframe_of_chart (f i) theta htheta omega (hinverse i)
    (hf i) B (hMC i) u v hi

end LocalCoframe
