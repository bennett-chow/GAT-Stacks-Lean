/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Lp.Product

/-! # Spacetime zero extension in the original Riemannian volumes -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set Function DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Raw zero extension along the original open-submanifold inclusion in spacetime. -/
def scalarOpenSpacetime {Ω : Type*} (U : TopologicalSpace.Opens M)
    (f : Ω × U → ℝ) : Ω × M → ℝ :=
  (Prod.map (id : Ω → Ω) (Subtype.val : U → M)).extend f 0

omit [T2Space M] [SigmaCompactSpace M] in
private lemma spacetime_slice {Ω : Type*} (U : TopologicalSpace.Opens M)
    (f : Ω × U → ℝ) (r : Ω) (x : M) :
    scalarOpenSpacetime U f (r, x) =
      (Subtype.val : U → M).extend (fun y => f (r, y)) 0 x := by
  classical
  by_cases hx : x ∈ U
  · let y : U := ⟨x, hx⟩
    change (Prod.map (id : Ω → Ω) (Subtype.val : U → M)).extend f 0
      (Prod.map id Subtype.val (r, y)) =
      (Subtype.val : U → M).extend (fun z => f (r, z)) 0 (Subtype.val y)
    rw [(Function.injective_id.prodMap Subtype.val_injective).extend_apply,
      Subtype.val_injective.extend_apply]
  · have hp : ¬∃ p : Ω × U, Prod.map (id : Ω → Ω) Subtype.val p = (r, x) := by
      rintro ⟨p, hp⟩
      have hpx : (p.2 : M) = x := congrArg Prod.snd hp
      exact hx (hpx ▸ p.2.property)
    have hs : ¬∃ y : U, (y : M) = x := by
      rintro ⟨y, rfl⟩
      exact hx y.property
    exact (Function.extend_apply' (f := Prod.map (id : Ω → Ω) Subtype.val)
      f (0 : Ω × M → ℝ) (r, x) hp).trans
      (Function.extend_apply' (f := (Subtype.val : U → M))
        (fun y => f (r, y)) (0 : M → ℝ) x hs).symm

omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M q ≪ riemannianVolumeMeasure I M h := by
  rw [riemannianVolumeMeasure_eq_withDensity h q]
  exact withDensity_absolutelyContinuous _ _

/-- Preserve physical moving-volume slices in one global reference measure after extension. -/
theorem scalarOpenSpacetime_physical
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q : SmoothRiemannianMetric I M) (g : Ω → SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ (G : Lp ℝ 2 (μ.prod (riemannianVolumeMeasure I U (q.restrictOpen U))))
      (N : ∀ r, Lp ℝ 2 (riemannianVolumeMeasure I U ((g r).restrictOpen U))),
      (∀ᵐ r ∂μ, (fun x => G (r, x)) =ᵐ[
        riemannianVolumeMeasure I U ((g r).restrictOpen U)] N r) →
      StronglyMeasurable (scalarOpenSpacetime U G) ∧
        ∀ᵐ r ∂μ, (scalarOpenL2Isometry (g r) U (N r) : M → ℝ)
          =ᵐ[riemannianVolumeMeasure I M q] fun x => scalarOpenSpacetime U G (r, x) := by
  intro _σU G N hslice
  have he : MeasurableEmbedding (Prod.map (id : Ω → Ω) (Subtype.val : U → M)) :=
    MeasurableEmbedding.id.prodMap U.isOpenEmbedding'.measurableEmbedding
  refine ⟨he.stronglyMeasurable_extend (Lp.stronglyMeasurable G) stronglyMeasurable_const, ?_⟩
  filter_upwards [hslice] with r hr
  have hh := scalarOpenL2Isometry_coe_of_ae (g r) U (N r) (fun x => G (r, x)) hr.symm
  apply (volume_ac q (g r)).ae_eq
  filter_upwards [hh] with x hx
  exact hx.trans (spacetime_slice U G r x).symm

end DifferentialGeometry.Integral.L2
end
