import DifferentialGeometry.Geometry.Metric.UniversalCover.Flat
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Normalizing the constant coefficient matrix in global flat coordinates. -/

noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- A global chart whose metric coefficients equal one fixed positive scalar
product can be linearly normalized to an actual Euclidean isometric diffeomorphism. -/
theorem exists_euclidean_diffeomorph_of_constant_inner_chart (g : SmoothRiemannianMetric I M)
    (p : M) (F : Diffeomorph 𝓘(ℝ, E) I E M ∞)
    (hF : ∀ (z : E) (a b : TangentSpace 𝓘(ℝ, E) z),
      g.inner (F z) (mfderiv 𝓘(ℝ, E) I F z a) (mfderiv 𝓘(ℝ, E) I F z b) =
        g.inner p (show TangentSpace I p from (show E from a))
          (show TangentSpace I p from (show E from b))) :
    ∃ J : Diffeomorph 𝓘(ℝ, Euc (Module.finrank ℝ E)) I (Euc (Module.finrank ℝ E)) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _ := by
  let P := TangentSpace I p
  let : NormedAddCommGroup P := (g.toRiemannianMetric.toCore p).toNormedAddCommGroupOfTopology
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let : InnerProductSpace ℝ P := .ofCoreOfTopology (g.toRiemannianMetric.toCore p)
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let C : P ≃L[ℝ] E := tangentSpaceModelContinuousLinearEquiv (I := I) p
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr C.toLinearEquiv.finrank_eq)
  let L : (Euc (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] P := b.repr.symm
  let A := L.toContinuousLinearEquiv.trans C
  let J := A.toDiffeomorph.trans F
  refine ⟨J, SmoothRiemannianMetric.ext_inner fun z v w => ?_⟩
  rw [Diffeomorph.pullbackMetricCross_inner]
  have hder (a : TangentSpace 𝓘(ℝ, Euc (Module.finrank ℝ E)) z) :
      mfderiv 𝓘(ℝ, Euc (Module.finrank ℝ E)) I J z a = mfderiv 𝓘(ℝ, E) I F (A z) (A a) := by
    change mfderiv _ _ ((F : E → M) ∘ (A : (Euc (Module.finrank ℝ E)) → E)) z a = _
    rw [mfderiv_comp_apply z ((F.mdifferentiable (by simp)) (A z))
      ((A.toDiffeomorph.mdifferentiable (by simp)) z) a]
    congr 1
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun y => A y) z a = A a
    rw [A.hasFDerivAt.fderiv]
    rfl
  rw [hder, hder]
  change g.inner (F (A z)) _ _ = _
  rw [hF (A z) (A v) (A w)]
  exact L.inner_map_map v w

end DifferentialGeometry
