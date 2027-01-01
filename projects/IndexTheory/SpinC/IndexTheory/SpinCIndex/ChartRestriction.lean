import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Open chart restriction and the actual source-valued inverse

Restrict a smooth partial diffeomorphism to an open source subset without
changing either map. Every source neighborhood of zero contains a positive
ball. The source-valued inverse agrees with the actual inverse on the target,
is smooth there, and satisfies both inverse laws. Its value outside the target
is zero and carries no smoothness claim. These are the precise domain inputs
needed by radial transport and coframe construction.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Restrict only the source/target domains, preserving both actual maps. -/
def restrictChart (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (U : Set D) (hU : IsOpen U) : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞ where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.restrOpen U hU).open_source
  open_target := (Φ.toOpenPartialHomeomorph.restrOpen U hU).open_target
  contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := Φ.symm.contMDiffOn.mono inter_subset_left

/-- The restricted source is the stated intersection. -/
theorem restrictChart_source (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (U : Set D) (hU : IsOpen U) : (restrictChart Φ U hU).source = Φ.source ∩ U := rfl

/-- The forward map is unchanged by restriction. -/
theorem restrictChart_apply (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (U : Set D) (hU : IsOpen U) : (restrictChart Φ U hU : D → M) = Φ := rfl

/-- The inverse map is unchanged by restriction. -/
theorem restrictChart_symm_apply (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (U : Set D) (hU : IsOpen U) : ((restrictChart Φ U hU).symm : M → D) = Φ.symm := rfl

/-- An actual source neighborhood of zero admits a positive-ball restriction. -/
theorem exists_ball_chart_restriction (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source) :
    ∃ r : ℝ, 0 < r ∧ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞,
      Ψ.source = Metric.ball 0 r ∧ (Ψ : D → M) = Φ ∧ (Ψ.symm : M → D) = Φ.symm := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds h₀)
  refine ⟨r, hr, restrictChart Φ (Metric.ball 0 r) Metric.isOpen_ball, ?_, rfl, rfl⟩
  exact inter_eq_right.mpr hsub

/-- The actual source-valued inverse, totalized by zero outside the chart target. -/
def chartSourceInverse (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source) (y : M) : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens D) := by
  classical
  exact if hy : y ∈ Φ.target then ⟨Φ.symm y, Φ.map_target hy⟩ else ⟨0, h₀⟩

/-- On the target this is the original inverse map. -/
theorem chartSourceInverse_apply (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source) {y : M} (hy : y ∈ Φ.target) :
    (chartSourceInverse Φ h₀ y : D) = Φ.symm y := by
  simp only [chartSourceInverse, dite_eq_left hy]

/-- The source-valued inverse is a right inverse on the actual target. -/
theorem chartSourceInverse_right (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source) {y : M} (hy : y ∈ Φ.target) :
    Φ (chartSourceInverse Φ h₀ y : D) = y := by
  rw [chartSourceInverse_apply Φ h₀ hy]
  exact Φ.right_inv hy

/-- The source-valued inverse is a left inverse on the actual open source. -/
theorem chartSourceInverse_left (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source)
    (z : (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens D)) :
    chartSourceInverse Φ h₀ (Φ (z : D)) = z := by
  apply Subtype.ext
  rw [chartSourceInverse_apply Φ h₀ (Φ.map_source z.property)]
  exact Φ.left_inv z.property

/-- Smoothness holds into the open source manifold on the actual target. -/
theorem chartSourceInverse_contMDiffOn (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (h₀ : (0 : D) ∈ Φ.source) :
    ContMDiffOn I 𝓘(ℝ, D) ∞ (chartSourceInverse Φ h₀) Φ.target := by
  have hval : ContMDiffOn I 𝓘(ℝ, D) ∞
      (fun y => (chartSourceInverse Φ h₀ y : D)) Φ.target :=
    Φ.symm.contMDiffOn.congr (fun y hy => chartSourceInverse_apply Φ h₀ hy)
  intro y hy
  exact (ContMDiffWithinAt.subtypeVal_comp_iff
    ⟨Φ.source, Φ.open_source⟩ (chartSourceInverse Φ h₀) Φ.target y).mp (hval y hy)

end IndexTheory.SpinCIndex
