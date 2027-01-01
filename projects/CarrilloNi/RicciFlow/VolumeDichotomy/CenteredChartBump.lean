/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredFlowChart
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Actual partial charts and central bumps from the centered smooth chart -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
  [ChartedSpace E D] [ChartedSpace E M]

/-- An injective local diffeomorphism is realized as a genuine partial
comparison with its entire original domain as source. -/
def embeddingPartialDiffeomorph (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hinj : Injective f) (p : D) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) D M ∞ :=
  let e := DifferentialGeometry.Topology.diffeomorphRangeOfInjective hf hinj
  e.toPartialDiffeomorph.trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph 𝓘(ℝ, E) hf.image ⟨e p⟩)

@[simp]
theorem embeddingPartialDiffeomorph_apply (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hinj : Injective f) (p x : D) :
    embeddingPartialDiffeomorph f hf hinj p x = f x := rfl

@[simp]
theorem embeddingPartialDiffeomorph_source (f : D → M)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hinj : Injective f) (p : D) :
    (embeddingPartialDiffeomorph f hf hinj p).source = univ := by
  ext x
  change (x ∈ (univ : Set D) ∧
    DifferentialGeometry.Topology.diffeomorphRangeOfInjective hf hinj x ∈
      (univ : Set hf.image)) ↔ x ∈ univ
  simp

section Bump
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D] [T2Space D]

/-- A concrete smooth bump is supported in a smaller reference metric ball
inside a larger compact ball. All radii and the bump are chosen before any
outer or inner approximation index or heat-kernel pole time. -/
theorem exists_central_metric_bump (g : SmoothRiemannianMetric 𝓘(ℝ, E) D) (p : D) :
    ∃ R r : ℝ, 0 < r ∧ r < R ∧ IsCompact (riemannianClosedBallOf g p R) ∧
      ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) p,
        tsupport χ ⊆ riemannianClosedBallOf g p r := by
  obtain ⟨R,hR,hcompact,_⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds g p (U := univ)
      (Filter.univ_mem)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hopen : IsOpen (riemannianBallOf g p r) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
      continuous_const
  have hp : p ∈ riemannianBallOf g p r := by
    change riemannianEDistOf g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (hopen.mem_nhds hp)
  refine ⟨R,r,hr,by dsimp [r]; linarith,hcompact,χ,?_⟩
  intro x hx
  have hb : riemannianEDistOf g p x < ENNReal.ofReal r := hχ hx
  exact hb.le

end Bump
end RicciFlow.VolumeDichotomy
