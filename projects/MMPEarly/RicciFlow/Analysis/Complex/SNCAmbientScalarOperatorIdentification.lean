/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.SNCAmbientScalarH1Removability
import RicciFlow.Analysis.Complex.GeometricSNCCutoffH1
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import RicciFlow.Analysis.Sobolev.ScalarOpenRelativeOperator

/-!
# Scalar operator identification across an SNC divisor

The native geometric restriction equivalences preserve the original weak equation,
positive operator graph/domain, and every positive shifted variational resolvent.
The metric is smooth on the ambient manifold and restricted to the regular locus.
-/
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Bundle Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
namespace DifferentialGeometry.ComplexDifferential.SNCAmbientScalarOperatorIdentification
universe u v

section Transport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [I.Boundaryless] [T2Space X]
  [SigmaCompactSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I X) (U : TopologicalSpace.Opens X)
  [SigmaCompactSpace U]
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
variable (R1 : TensorH1Compl g 0 0 ≃ₗᵢ[ℝ] TensorH1Compl (g.restrictOpen U) 0 0)
  (R2 : Lp ℝ 2 (riemannianVolumeMeasure I X g) ≃ₗᵢ[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
  (hsquare : ∀ a, scalarH1ToL2 (g.restrictOpen U) (R1 a) = R2 (scalarH1ToL2 g a))
  (henergy : ∀ a b, scalarMinimalEnergy (g.restrictOpen U) (R1 a) (R1 b) =
    scalarMinimalEnergy g a b)
include R1 R2 hsquare henergy

/-- Scalar and energy isometries preserve the original all-H¹ weak Laplacian equation. -/
theorem weak_laplacian_transport (a : TensorH1Compl g 0 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    HasScalarWeakLaplacian g a f ↔ HasScalarWeakLaplacian (g.restrictOpen U) (R1 a) (R2 f) := by
  rw [hasScalarWeakLaplacian_iff_energy, hasScalarWeakLaplacian_iff_energy]
  constructor
  · intro hf b
    obtain ⟨c, rfl⟩ := R1.surjective b
    rw [henergy, hsquare, R2.inner_map_map]
    exact hf c
  · intro hf b
    have H := hf (R1 b)
    rw [henergy, hsquare, R2.inner_map_map] at H
    exact H

/-- The same scalar and energy isometries preserve the positive native operator graph. -/
theorem positive_graph_transport (w v : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    (w, v) ∈ (scalarWeakLaplacianOperator g).graph ↔
    (R2 w, R2 v) ∈ (scalarWeakLaplacianOperator (g.restrictOpen U)).graph := by
  rw [mem_scalarWeakLaplacianOperator_graph_iff, mem_scalarWeakLaplacianOperator_graph_iff]
  constructor
  · rintro ⟨a, ha, hf⟩
    refine ⟨R1 a, (hsquare a).trans (congrArg R2 ha), ?_⟩
    simpa only [map_neg] using (weak_laplacian_transport g U R1 R2 hsquare henergy a (-v)).mp hf
  · rintro ⟨aU, ha, hf⟩
    obtain ⟨a, rfl⟩ := R1.surjective aU
    refine ⟨a, R2.injective ((hsquare a).symm.trans ha), ?_⟩
    apply (weak_laplacian_transport g U R1 R2 hsquare henergy a (-v)).mpr
    simpa only [map_neg] using hf

private theorem domain_transport (w : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    w ∈ (scalarWeakLaplacianOperator g).domain ↔
    R2 w ∈ (scalarWeakLaplacianOperator (g.restrictOpen U)).domain := by
  constructor
  · intro hw
    exact LinearPMap.mem_domain_of_mem_graph
      ((positive_graph_transport g U R1 R2 hsquare henergy w _).mp
      ((scalarWeakLaplacianOperator g).mem_graph ⟨w, hw⟩))
  · intro hw
    have hg := (scalarWeakLaplacianOperator (g.restrictOpen U)).mem_graph ⟨R2 w, hw⟩
    have hback := (positive_graph_transport g U R1 R2 hsquare henergy w
      (R2.symm (scalarWeakLaplacianOperator (g.restrictOpen U) ⟨R2 w, hw⟩))).mpr
      (by simpa only [R2.apply_symm_apply] using hg)
    exact LinearPMap.mem_domain_of_mem_graph hback

private theorem solution_transport (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    R1 (scalarVariationalSolution g r hr f) =
      scalarVariationalSolution (g.restrictOpen U) r hr (R2 f) := by
  apply (scalarVariationalSolution_eq_iff (g.restrictOpen U) r hr (R2 f) _).mpr
  intro b
  obtain ⟨c, rfl⟩ := R1.surjective b
  rw [henergy, hsquare, hsquare, R2.inner_map_map, R2.inner_map_map]
  exact scalarVariationalSolution_spec g r hr f c

private theorem resolvent_transport (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I X g)) :
    R2 (scalarResolvent g r hr f) = scalarResolvent (g.restrictOpen U) r hr (R2 f) := by
  change R2 (scalarH1ToL2 g (scalarVariationalSolution g r hr f)) =
    scalarH1ToL2 (g.restrictOpen U) (scalarVariationalSolution (g.restrictOpen U) r hr (R2 f))
  rw [← hsquare, solution_transport g U R1 R2 hsquare henergy]
end Transport

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

/-- Actual original geometric operator identification across the SNC divisor. -/
def OperatorContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : Prop :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  letI : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  let gU := g.restrictOpen U
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g
  let μU := riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) U gU
  ∃ (R1 : TensorH1Compl g 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gU 0 0)
    (R2 : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μU),
    (∀ a, R1.symm a = scalarOpenH1Isometry g U a) ∧
    (∀ w, R2.symm w = scalarOpenL2Isometry g U w) ∧
    (∀ a f, HasScalarWeakLaplacian g a f ↔
      HasScalarWeakLaplacian gU (R1 a) (R2 f)) ∧
    (∀ w v : Lp ℝ 2 μ,
      (w, v) ∈ (scalarWeakLaplacianOperator g).graph ↔
      (R2 w, R2 v) ∈ (scalarWeakLaplacianOperator gU).graph) ∧
    (∀ w : Lp ℝ 2 μ,
      w ∈ (scalarWeakLaplacianOperator g).domain ↔
      R2 w ∈ (scalarWeakLaplacianOperator gU).domain) ∧
    (∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 μ),
      R2 (scalarResolvent g r hr f) = scalarResolvent gU r hr (R2 f)) ∧
    (∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 μ),
      R1 (scalarVariationalSolution g r hr f) =
        scalarVariationalSolution gU r hr (R2 f))

/-- Geometry supplies removability; no operator equality, capacity or lift is assumed. -/
def FullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : Prop :=
  IsHermitian h → (∀ x : M, Nonempty (LocalSNCChartAt σ x)) →
  ∀ g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M, OperatorContract h σ g

/-- Entire original context, explicitly quantified once to prevent dropped antecedents. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
    (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
    (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)), FullProp h σ

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Geometric removability transports the actual weak equation, positive graph,
domain, and both named positive-rate solution operators with the same pair. -/
theorem operatorContract (h : LineMetric (E := Model (n + 2)) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) : OperatorContract h σ g := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  let U := sectionDomain h σ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, Model (n + 2)) U.isOpen)
  obtain ⟨_, R1, R2, hR1, hR2, _, hsquare, henergy, _⟩ :=
    SNCAmbientScalarH1Removability.removability h hh σ hσ g
  exact ⟨R1, R2, hR1, hR2, weak_laplacian_transport g U R1 R2 hsquare henergy,
    positive_graph_transport g U R1 R2 hsquare henergy,
    domain_transport g U R1 R2 hsquare henergy,
    resolvent_transport g U R1 R2 hsquare henergy,
    solution_transport g U R1 R2 hsquare henergy⟩

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The entire geometric operator family follows from the original SNC hypotheses. -/
theorem fullProp (h : LineMetric (E := Model (n + 2)) (V := V))
    (σ : HolSection (E := Model (n + 2)) (V := V)) : FullProp h σ := by
  intro hh hσ g
  exact operatorContract h hh σ hσ g

/-- The complete original context-quantified native contract. -/
theorem nativeContract : NativeContract.{u,v} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ h σ
  exact fullProp h σ

end DifferentialGeometry.ComplexDifferential.SNCAmbientScalarOperatorIdentification
