/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowLieGroup
import RicciFlow.Geometry.Manifold.OrderedFlowTransitive
import RicciFlow.Topology.GroupAction.OrbitCovering

/-! # The genuine connected flow group, orbit covering and discrete stabilizer -/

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

/-- The actual group of complete coframe flow transformations is a connected
Hausdorff Lie group on the original coefficient model. Evaluation is an
actual smooth covering with the original discrete stabilizer. -/
theorem exists_orderedFlow_covering_lieGroup (p₀ : M) :
    let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
    let hV := fun i => contMDiff_inverse_coframe_of_charts
      f hcover theta htheta omega hinverse hf (b i)
    let l : List κ := Finset.univ.toList
    let G := orderedFlowSubgroup V hV hcomplete l
    let Φ : E → G := fun x => ⟨orderedFlowHomeomorph V hV hcomplete l (b.equivFunL x),
      orderedFlowHomeomorph_mem_orderedFlowSubgroup V hV hcomplete l (b.equivFunL x)⟩
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
      (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t),
      0 ∈ e.source ∧ ∃ C : ChartedSpaceCore E G,
      (∀ g, C.chartAt g = Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he g) ∧
      (letI : TopologicalSpace G := C.toTopologicalSpace
       letI : ChartedSpace E G := C.toChartedSpace
       LieGroup 𝓘(ℝ, E) ∞ G ∧ T2Space G ∧ ConnectedSpace G ∧
         IsCoveringMap (fun g : G => (g : M ≃ₜ M) p₀) ∧
         DiscreteTopology (MulAction.stabilizer G p₀) ∧
         IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (fun g : G => (g : M ≃ₜ M) p₀) ∧
         ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ ∧
         ContMDiff (𝓘(ℝ, E).prod I) I ∞
           (fun q : G × M => (q.1 : M ≃ₜ M) q.2)) := by
  classical
  let V : κ → ∀ y : M, TangentSpace I y := fun i y => (omega y).symm (b i)
  let hV := fun i => contMDiff_inverse_coframe_of_charts
    f hcover theta htheta omega hinverse hf (b i)
  let l : List κ := Finset.univ.toList
  let G := orderedFlowSubgroup V hV hcomplete l
  obtain ⟨e, he, hzero, C, hchart, hrest⟩ := exists_orderedFlow_lieGroup
    f hcover theta htheta omega hinverse hf B hMC b hcomplete p₀
  refine ⟨e, he, hzero, C, hchart, ?_⟩
  let _ : TopologicalSpace G := C.toTopologicalSpace
  let _ : ChartedSpace E G := C.toChartedSpace
  obtain ⟨hLie, hHausdorff, hconnected, hlocal, hΦ, haction⟩ := hrest
  let _ := hLie
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ : MulAction.IsPretransitive G M :=
    isPretransitive_orderedFlowSubgroup f hcover theta htheta omega hinverse hf B hMC b hcomplete
  have hsurj : Function.Surjective (fun g : G => (g : M ≃ₜ M) p₀) :=
    fun p => MulAction.IsPretransitive.exists_smul_eq p₀ p
  obtain ⟨hcovering, hdiscrete⟩ := MulAction.isCoveringMap_orbit_of_isLocalHomeomorph p₀
    hlocal.isLocalHomeomorph hsurj
  exact ⟨hLie, hHausdorff, hconnected, hcovering, hdiscrete, hlocal, hΦ, haction⟩

end LocalCoframe
