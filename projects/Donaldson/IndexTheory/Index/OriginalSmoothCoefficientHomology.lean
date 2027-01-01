import IndexTheory.Index.RealSingularCoefficientHomology
import IndexTheory.DeRham.SmoothContinuousComparison
import Mathlib.Tactic.Linter

/-! The natural smooth-real image of EVERY supplied original integral class.
Reuse the owner's actual smooth/continuous equivalence, composing its inverse
with the constructed original coefficient map. No replacement class is chosen
by an integration or orientation property. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalSmoothCoefficientHomology

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open IndexTheory.DeRham RealSingularCoefficientHomology RealSingularCoefficientChains
open scoped Manifold ContDiff

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- The definition is independent of metric, orientation, fundamental-class
conditions, integration and Chern data. -/
def smoothCoefficientHomology (n : ℕ) :
    integralSingularHomology n M →ₗ[ℤ] smoothSingularHomology I M n :=
  (((LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) n)
    (smoothToSingularHomologyMap_bijective_of_compactSpace I n)).symm.toLinearMap).restrictScalars ℤ).comp
      (coefficientHomology n)

/-- Forgetting smoothness recovers exactly the coefficient-changed supplied class. -/
theorem smoothCoefficientHomology_recovery (n : ℕ)
    (u : integralSingularHomology n M) :
    smoothToSingularHomologyMap n (smoothCoefficientHomology I n u) =
      coefficientHomology n u :=
  (LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) n)
    (smoothToSingularHomologyMap_bijective_of_compactSpace I n)).apply_symm_apply _

/-- The recovered continuous class is represented by the SAME coefficient-changed
original cycle, not a class specified only by its pairings. -/
theorem smoothCoefficientHomology_class (n : ℕ)
    (c : LinearMap.ker ((integralSingularChains M).sc n).g.hom) :
    smoothToSingularHomologyMap n
      (smoothCoefficientHomology I n
        (moduleHomologyClass ((integralSingularChains M).sc n) c)) =
      moduleHomologyClass ((realChains M).sc n) (coefficientCycle n c) := by
  rw [smoothCoefficientHomology_recovery, coefficientHomology_class]

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [CompactSpace N]

/-- Naturality holds for genuine smooth maps, even between different
finite-dimensional manifold models. -/
theorem smoothCoefficientHomology_natural (f : M → N) (hf : ContMDiff I J ∞ f)
    (n : ℕ) (u : integralSingularHomology n M) :
    smoothHomologyMap f hf n (smoothCoefficientHomology I n u) =
      smoothCoefficientHomology J n
        (integralSingularHomologyMap n (⟨f, hf.continuous⟩ : C(M, N)) u) := by
  apply (smoothToSingularHomologyMap_bijective_of_compactSpace (M := N) J n).injective
  rw [smoothToSingularHomologyMap_natural, smoothCoefficientHomology_recovery,
    smoothCoefficientHomology_recovery]
  exact coefficientHomology_natural (⟨f, hf.continuous⟩ : C(M, N)) n u

end IndexTheory.Index.OriginalSmoothCoefficientHomology

#lint- only unusedArguments simpNF checkType synTaut
