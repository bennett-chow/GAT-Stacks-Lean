/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.ReferenceWeightedParameter
import RicciFlow.Analysis.Elliptic.WeightedSpectralInverse
import RicciFlow.Analysis.Operator.ParameterSolution

/-! Local parameter regularity of actual solutions of a varying weighted
Poisson equation, using invertibility only at the base parameter. -/

noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [Nonempty M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual solution family is smooth at a base parameter in every
Sobolev norm defined by that parameter's metric. The weight and right-hand
side have joint smooth extensions, but the equation and its solution need
only be defined smoothly in the spatial variable on the relative parameter
set. No parameter regularity of the solution or inverse is assumed. -/
theorem contDiffWithinAt_smoothScalarToHs_of_weightedPoisson
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {U S : Set V} (hU : IsOpen U) (hSU : S ⊆ U)
    (r : V → ℝ) (hr : ContDiffOn ℝ ∞ r U) (hrJ : MapsTo r U J)
    (f b u : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ))
    (hb : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => b z.1 z.2) (U ×ˢ univ))
    (heq : ∀ z ∈ S, positiveWeightedLaplacianLinear (g (r z)) (f z) (u z) +
      (∫ x, expNegDensity (f z) x * u z x ∂riemannianVolumeMeasure I M (g (r z))) • 1 = b z)
    {p : V} (hp : p ∈ S)
    (hmass : (∫ x, expNegDensity (f p) x ∂riemannianVolumeMeasure I M (g (r p))) = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : H1Compl (g (r p)), weightedMean (g (r p)) (expNegDensity (f p)) v = 0 →
      weightedL2Form (g (r p)) (expNegDensity (f p)) v v ≤
        C * weightedDirichletForm (g (r p)) (expNegDensity (f p)) v v)
    (k : ℕ) :
    ContDiffWithinAt ℝ ∞ (fun z => smoothScalarToHs (g (r p)) ((k + 2 : ℕ) : ℝ) (u z)) S p := by
  let q := g (r p)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (expNegDensity (f p)).contMDiff.continuous.continuousOn
  let e := weightedPoissonHsEquiv q (f p) k hmass (Real.exp_pos (-f p x))
    (fun y => hx (mem_univ y)) hC hP
  have hi : (referenceWeightedPoissonHsOperator q (g (r p)) (f p) k).IsInvertible := by
    change (referenceWeightedPoissonHsOperator q q (f p) k).IsInvertible
    rw [referenceWeightedPoissonHsOperator_self]
    exact ⟨e, rfl⟩
  have hOp := contDiffOn_referenceWeightedPoissonHsOperator q g hJ hg hU r hr hrJ f hf k
  have hA := hOp.contDiffAt (hU.mem_nhds (hSU hp))
  have hB := (contDiffOn_smoothScalarToHs q hU b hb k).contDiffAt
    (hU.mem_nhds (hSU hp))
  apply ContinuousLinearMap.IsInvertible.contDiffWithinAt_solution
    (A := fun z => referenceWeightedPoissonHsOperator q (g (r z)) (f z) k)
    hi hA.contDiffWithinAt hB.contDiffWithinAt hp
  intro z hz
  rw [referenceWeightedPoissonHsOperator_smooth, heq z hz]

/-- The same geometric equation gives all mixed parameter-target derivatives,
including relative regularity at boundary parameters. -/
theorem contMDiffWithinAt_of_weightedPoisson
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {U S : Set V} (hU : IsOpen U) (hSU : S ⊆ U)
    (r : V → ℝ) (hr : ContDiffOn ℝ ∞ r U) (hrJ : MapsTo r U J)
    (f b u : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ))
    (hb : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => b z.1 z.2) (U ×ˢ univ))
    (heq : ∀ z ∈ S, positiveWeightedLaplacianLinear (g (r z)) (f z) (u z) +
      (∫ x, expNegDensity (f z) x * u z x ∂riemannianVolumeMeasure I M (g (r z))) • 1 = b z)
    {p : V} (hp : p ∈ S)
    (hmass : (∫ x, expNegDensity (f p) x ∂riemannianVolumeMeasure I M (g (r p))) = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : H1Compl (g (r p)), weightedMean (g (r p)) (expNegDensity (f p)) v = 0 →
      weightedL2Form (g (r p)) (expNegDensity (f p)) v v ≤
        C * weightedDirichletForm (g (r p)) (expNegDensity (f p)) v v)
    (y : M) :
    ContMDiffWithinAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => u z.1 z.2) (S ×ˢ univ) (p, y) := by
  apply contMDiffWithinAt_uncurry_of_smoothScalarToHs (g (r p)) S u p y
  intro k
  have h := contDiffWithinAt_smoothScalarToHs_of_weightedPoisson g hJ hg hU hSU
    r hr hrJ f b u hf hb heq hp hmass hC hP k
  let Jk : TensorHs (g (r p)) 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ]
      TensorHs (g (r p)) 0 0 (k : ℝ) :=
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
  apply (Jk.contDiff.contDiffAt.comp_contDiffWithinAt p h).congr
  · intro z _
    exact (tensorHsInclusion_smoothScalarToHs (g (r p)) _ (u z)).symm
  · exact (tensorHsInclusion_smoothScalarToHs (g (r p)) _ (u p)).symm

end RicciFlow.Analysis
