import IndexTheory.DeRham.DeRhamTheoremSigmaCompact
import IndexTheory.DeRham.SmoothContinuousComparison
import IndexTheory.DeRham.SingularToSmoothCohomology

/-! # De Rham and real singular cohomology agree on σ-compact manifolds -/

open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

noncomputable section

namespace IndexTheory.DeRham

section SingularComparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Smooth and continuous real singular cohomology agree** on a σ-compact Hausdorff
boundaryless manifold: restriction of continuous singular cochains to smooth simplices is a
bijection in cohomology. (Kronecker duality turns it into the dual of the homology comparison.) -/
theorem singularToSmoothCohomology_bijective_of_sigmaCompact (k : ℕ) :
    Function.Bijective (singularToSmoothCohomology I M k) := by
  have hb := smoothToSingularHomologyMap_bijective (M := M) I k
  have hdual : Function.Bijective
      (LinearMap.dualMap (smoothToSingularHomologyMap (I := I) (M := M) k)) :=
    (LinearEquiv.ofBijective _ hb).dualMap.bijective
  have hc : (kroneckerPairing I M k) ∘ (singularToSmoothCohomology I M k) =
      (LinearMap.dualMap (smoothToSingularHomologyMap (I := I) (M := M) k)) ∘
        (ssetKroneckerPairing (TopCat.toSSet.obj (TopCat.of M)) k) :=
    funext fun x => LinearMap.ext fun h => kroneckerPairing_singularToSmoothCohomology k x h
  rw [← (kroneckerPairingEquiv (I := I) (M := M) k).bijective.of_comp_iff']
  change Function.Bijective ((kroneckerPairing I M k) ∘ (singularToSmoothCohomology I M k))
  rw [hc]
  exact hdual.comp (ssetKroneckerPairingEquiv (X := TopCat.toSSet.obj (TopCat.of M)) k).bijective

/-- The comparison `H^k_sing(M; ℝ) ≃ H^k_smooth(M; ℝ)` on a σ-compact boundaryless manifold. -/
def singularToSmoothCohomologyEquivSigmaCompact (k : ℕ) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective _ (singularToSmoothCohomology_bijective_of_sigmaCompact I k)

/-- **The de Rham isomorphism with real singular cohomology** for a σ-compact Hausdorff
boundaryless manifold: `H^k_dR(M) ≃ H^k(M; ℝ)` (continuous singular cochains). -/
def deRhamSingularEquivSigmaCompact (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k :=
  (deRhamEquivOfSigmaCompact I k).trans (singularToSmoothCohomologyEquivSigmaCompact I k).symm

/-- The de Rham–singular isomorphism followed by restriction to smooth simplices is the
integration map `deRhamHom`. -/
theorem singularToSmoothCohomology_deRhamSingularEquivSigmaCompact (k : ℕ)
    (c : deRhamCohomology (IM := I) (M := M) k) :
    singularToSmoothCohomology I M k (deRhamSingularEquivSigmaCompact I k c) = deRhamHom k c := by
  change singularToSmoothCohomologyEquivSigmaCompact I k ((singularToSmoothCohomologyEquivSigmaCompact I k).symm
    (deRhamEquivOfSigmaCompact I k c)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end SingularComparison

end IndexTheory.DeRham
