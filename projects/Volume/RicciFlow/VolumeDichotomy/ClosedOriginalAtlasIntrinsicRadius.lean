/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusOnOverlaps
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius

/-! # One physical curvature radius on the common ancient atlas -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Two chart coordinates for the same spacetime point have the same original
radius. The compact overlap and the common physical offset are constructed
internally from the equality of the two points. -/
theorem originalAncientChartRadius_eq_at_same_point (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (s : A.lim.times) (t : B.lim.times)
    (x : A.lim.Carrier) (y : B.lim.Carrier)
    (same : A.lim.toSpaceTime (x, s) = B.lim.toSpaceTime (y, t)) :
    P.originalAncientChartRadius σ A s x = P.originalAncientChartRadius σ B t y := by
  classical
  have ts : (s : ℝ) = (t : ℝ) := congrArg (fun w => (w.time : ℝ)) same
  obtain ⟨b, ha⟩ := s
  obtain ⟨b', hb⟩ := t
  change b = b' at ts
  subst b'
  let pa (x : A.lim.Carrier) := A.lim.toSpaceTime (x, ⟨b, ha⟩)
  have cpa : Continuous pa :=
    A.lim.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let : LocallyCompactSpace A.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin A.lim.dim)) A.lim.Carrier
  obtain ⟨S, hS, inside, within⟩ := exists_compact_subset
    (B.lim.isOpen_range_toSpaceTime.preimage cpa)
    (show x ∈ pa ⁻¹' range B.lim.toSpaceTime from ⟨(y, ⟨b, hb⟩), same.symm⟩)
  let U : Opens A.lim.Carrier := ⟨interior S, isOpen_interior⟩
  let V : Opens B.lim.Carrier := ⊤
  let : Nonempty U := ⟨⟨x, inside⟩⟩
  let : Nonempty V := ⟨⟨y, Set.mem_univ _⟩⟩
  have cover (z : A.lim.Carrier) (hz : z ∈ S) :
      ∃ w ∈ V, A.lim.toSpaceTime (z, ⟨b, ha⟩) = B.lim.toSpaceTime (w, ⟨b, hb⟩) := by
    obtain ⟨⟨w, b₁⟩, eq⟩ := within hz
    have time : b₁ = ⟨b, hb⟩ := Subtype.ext (congrArg (fun z => (z.time : ℝ)) eq)
    subst b₁
    exact ⟨w, Set.mem_univ _, eq.symm⟩
  obtain ⟨η, _, matchPoint, o, htA, htB, φ, _, radius⟩ :=
    P.original_radius_independent_on_strict_past_overlap σ A B b ha hb U V S hS
      interior_subset cover
  let p : U := ⟨x, inside⟩
  have fix : (η p).val = y := congrArg Prod.fst
    (B.lim.injective_toSpaceTime ((matchPoint p).symm.trans same))
  rw [P.originalAncientChartRadius_eq_on_admitted_tail σ A b x o htA,
    P.originalAncientChartRadius_eq_on_admitted_tail σ B b y o htB, ← fix]
  exact radius p

/-- On any family of prescribed charts there is a single extended radius that
agrees with the physical original row formula on every chart. It is zero off
the union of their images. -/
theorem exists_original_radius_on_ancient_atlas (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    ∃ R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞,
      (∀ i (p : (K i).lim.Carrier) t, R ((K i).lim.toSpaceTime (p,t)) =
        P.originalAncientChartRadius σ (K i) t p) ∧
      ∀ z, (∀ i, z ∉ range (K i).lim.toSpaceTime) → R z = 0 := by
  classical
  let values (z : (P.originalOpenPairs none).flow.SpaceTime) : Set ℝ≥0∞ :=
    {v | ∃ i p t, (K i).lim.toSpaceTime (p,t) = z ∧ v = P.originalAncientChartRadius σ (K i) t p}
  refine ⟨fun z => sSup (values z), ?_, ?_⟩
  · intro i p t
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨j, q, u, eq, rfl⟩
      exact (P.originalAncientChartRadius_eq_at_same_point σ (K j) (K i) u t q p eq).le
    · exact le_sSup (show P.originalAncientChartRadius σ (K i) t p ∈
        values ((K i).lim.toSpaceTime (p,t)) from ⟨i, p, t, rfl, rfl⟩)
  · intro z outside
    have empty : values z = ∅ := eq_empty_iff_forall_notMem.mpr <| by
      rintro v ⟨i, p, t, eq, _⟩
      exact outside i ⟨(p,t), eq⟩
    simp only [empty, sSup_empty, bot_eq_zero]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
