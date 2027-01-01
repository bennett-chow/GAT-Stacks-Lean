import IndexTheory.Index.SpinorQuadraticCompletedCalculus4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.CoulombH4SameSubsequence4
open Filter
open scoped ContDiff Topology
private local instance subspaceModule {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : Module ℝ R := Submodule.module' R
private local instance subspaceNormedSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : NormedSpace ℝ R := Submodule.normedSpace R
private theorem chosen_recovery {S X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Submodule ℝ Z) (e : S → X) (b : S → S → Z)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] X →L[ℝ] R,
      (∀ s t, (T (e s) (e t) : Z) = b s t) ∧ ‖T‖ ≤ K ∧ ∀ x y, T x y = T y x)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T3 : R →L[ℝ] Y) (a0 : Y)
    (u : ℕ → X) (a : ℕ → Y)
    (heq : ∀ n, a n = a0 + T3 (h.choose_spec.2.choose (u n) (u n)))
    (φ : ℕ → ℕ) (w : X)
    (hu : Tendsto (fun n => u (φ n)) atTop (nhds w)) :
    Tendsto (fun n => a (φ n)) atTop (nhds (a0 + T3 (h.choose_spec.2.choose w w))) := by
  let B := h.choose_spec.2.choose
  have hq : Continuous (fun x => B x x) :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  have hg : Continuous (fun x => a0 + T3 (B x x)) :=
    continuous_const.add (T3.continuous.comp hq)
  exact ((hg.tendsto w).comp hu).congr (fun n => (heq (φ n)).symm)

private theorem chosen_recovery_project {S X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Submodule ℝ Z) (e : S → X) (b : S → S → Z)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] X →L[ℝ] R,
      (∀ s t, (T (e s) (e t) : Z) = b s t) ∧ ‖T‖ ≤ K ∧ ∀ x y, T x y = T y x)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Type*} [TopologicalSpace W] (L : Y → W) (hL : Continuous L)
    (T3 : R →L[ℝ] Y) (a0 : Y)
    (u : ℕ → X) (a : ℕ → Y)
    (heq : ∀ n, a n = a0 + T3 (h.choose_spec.2.choose (u n) (u n)))
    (φ : ℕ → ℕ) (w : X)
    (hu : Tendsto (fun n => u (φ n)) atTop (nhds w)) :
    Tendsto (fun n => a (φ n)) atTop (nhds (a0 + T3 (h.choose_spec.2.choose w w))) ∧
      Tendsto (fun n => L (a (φ n))) atTop
        (nhds (L (a0 + T3 (h.choose_spec.2.choose w w)))) := by
  have hlim := chosen_recovery R e b h T3 a0 u a heq φ w hu
  exact ⟨hlim,(hL.tendsto _).comp hlim⟩

open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Along the SAME supplied original positive-H4 subsequence, the exact
coefficient identity and a supplied bounded real-linear T3 imply strong
coefficient convergence. The target is an arbitrary real normed space;
the actual imaginary-H4 target is exercised by the genuine consumer. No
subsequence selection, inverse construction, weak gain or kernel premise. -/
abbrev positive_Coulomb_same_given_subsequence :=
  @chosen_recovery (PositiveSmoothL2 C g) _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.inputRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputRealNormedSpace g ρ a b ha hb)
    (HermitianSectionH3ClosedRange.allChartRange (F := MetricComplexTwoForm4.C6)
      (V := (MetricComplexTwoForm4.complexCore C).Fiber) I g ρ a b ha hb
      MetricTwoFormRange4.imaginarySelfDual)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (fun s t => QuadraticH3Completion4.smoothPolarizationH3 g q hm hq ρ a b ha hb s t)
    (QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb)
/-- The same conditional coefficient limit and any actual continuous projection. -/
abbrev positive_Coulomb_same_given_subsequence_project :=
  @chosen_recovery_project (PositiveSmoothL2 C g) _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.inputRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputRealNormedSpace g ρ a b ha hb)
    (HermitianSectionH3ClosedRange.allChartRange (F := MetricComplexTwoForm4.C6)
      (V := (MetricComplexTwoForm4.complexCore C).Fiber) I g ρ a b ha hb
      MetricTwoFormRange4.imaginarySelfDual)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (fun s t => QuadraticH3Completion4.smoothPolarizationH3 g q hm hq ρ a b ha hb s t)
    (QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb)
end IndexTheory.Index.Spin4.CoulombH4SameSubsequence4
