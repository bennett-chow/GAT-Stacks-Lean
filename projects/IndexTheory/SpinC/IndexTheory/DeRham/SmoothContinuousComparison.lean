import IndexTheory.DeRham.SmoothContinuousMayerVietoris
import IndexTheory.DeRham.SmoothContinuousInduction

/-! # Smooth and continuous singular homology agree

For every compact, and more generally every σ-compact Hausdorff, smooth manifold without boundary
modelled on a finite-dimensional real space, forgetting smoothness of singular simplices induces an
isomorphism from smooth singular homology to ordinary continuous singular homology with real
coefficients, in every degree.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The Mayer–Vietoris step holds on every manifold. -/
theorem smoothToSingularMayerVietorisStep (N : Type) [TopologicalSpace N] [ChartedSpace H N] :
    SmoothToSingularMayerVietorisStep I N :=
  fun U V hU hV hUV => smoothToSingularHomologyMap_bijective_sup U V hU hV hUV

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]

/-- **Smooth and continuous singular homology agree on a compact manifold.** -/
theorem smoothToSingularHomologyMap_bijective_of_compactSpace [CompactSpace M] (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) :=
  smoothToSingularHomologyMap_bijective_of_compactSpace_of_mayerVietoris I
    (smoothToSingularMayerVietorisStep 𝓘(ℝ, E) E) (smoothToSingularMayerVietorisStep I M) k

/-- **Smooth and continuous singular homology agree on a σ-compact Hausdorff manifold.** -/
theorem smoothToSingularHomologyMap_bijective [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) :=
  smoothToSingularHomologyMap_bijective_of_sigmaCompactSpace_of_mayerVietoris I
    (smoothToSingularMayerVietorisStep 𝓘(ℝ, E) E) (smoothToSingularMayerVietorisStep I M) k

end IndexTheory.DeRham
