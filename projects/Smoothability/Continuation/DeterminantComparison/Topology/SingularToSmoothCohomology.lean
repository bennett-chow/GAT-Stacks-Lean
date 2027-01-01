import Continuation.DeterminantComparison.Topology.SSetCohomology
import Continuation.DeterminantComparison.Topology.SmoothSingularCochains
import Continuation.DeterminantComparison.Topology.LinearDescent
import Continuation.DeterminantThom.Calibration.SmoothContinuousSimplex

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- Restriction of continuous singular cochains to smooth singular simplices:
`f ↦ (σ ↦ f σ)`, where a smooth simplex is regarded as a continuous one. -/
def singularToSmoothCochain (k : ℕ) :
    SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k →ₗ[ℝ] SmoothCochain I M k :=
  LinearMap.funLeft ℝ ℝ SmoothSimplex.toSingularSimplex

theorem singularToSmoothCochain_apply (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) (σ : SmoothSimplex I M k) :
    singularToSmoothCochain I M k f σ = f σ.toSingularSimplex :=
  rfl

/-- Restriction to smooth simplices is a cochain map. -/
theorem smoothCoboundary_singularToSmoothCochain (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) :
    smoothCoboundary k (singularToSmoothCochain I M k f) =
      singularToSmoothCochain I M (k + 1) (ssetCoboundary _ k f) := by
  funext σ
  rw [smoothCoboundary_apply, singularToSmoothCochain_apply, ssetCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularToSmoothCochain_apply, SmoothSimplex.toSingularSimplex_face]

variable (I M) in
/-- Restriction of cocycles. -/
def singularToSmoothCocycle (k : ℕ) :
    (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  (singularToSmoothCochain I M k).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [smoothCoboundary_singularToSmoothCochain, hf, map_zero]

theorem singularToSmoothCocycle_coe (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker) :
    (singularToSmoothCocycle I M k α : SmoothCochain I M k) =
      singularToSmoothCochain I M k α :=
  rfl

private theorem smoothCocycleClass_singularToSmoothCocycle_eq_zero (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker)
    (hα : ssetCocycleClass k α = 0) :
    smoothCocycleClass k (singularToSmoothCocycle I M k α) = 0 := by
  cases k with
  | zero =>
    have h0 : α = 0 := ssetCocycleClass_zero_injective (hα.trans (map_zero _).symm)
    rw [h0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff k α 0).1 (by rw [hα, map_zero])
    have hα' : singularToSmoothCocycle I M (k + 1) α =
        ⟨smoothCoboundary k (singularToSmoothCochain I M k γ),
          LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [singularToSmoothCocycle_coe]
      change _ = smoothCoboundary k (singularToSmoothCochain I M k γ)
      rw [smoothCoboundary_singularToSmoothCochain, ← hγ, ZeroMemClass.coe_zero, sub_zero]
    rw [hα']
    exact smoothCocycleClass_coboundary k _

variable (I M) in
/-- The restriction map from continuous singular cohomology to smooth singular cohomology. -/
def singularToSmoothCohomology (k : ℕ) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k →ₗ[ℝ] smoothSingularCohomology I M k :=
  descSurjective (ssetCocycleClass k) (ssetCocycleClass_surjective k)
    ((smoothCocycleClass k).comp (singularToSmoothCocycle I M k))
    (smoothCocycleClass_singularToSmoothCocycle_eq_zero k)

theorem singularToSmoothCohomology_ssetCocycleClass (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker) :
    singularToSmoothCohomology I M k (ssetCocycleClass k α) =
      smoothCocycleClass k (singularToSmoothCocycle I M k α) := by
  rw [singularToSmoothCohomology, descSurjective_apply, LinearMap.comp_apply]

end IndexTheory.DeRham
