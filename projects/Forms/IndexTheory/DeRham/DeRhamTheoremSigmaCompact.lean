import IndexTheory.DeRham.DeRhamTheorem
import IndexTheory.DeRham.SmoothContinuousInduction

/-!
# The de Rham theorem for sigma-compact manifolds

The de Rham homomorphism to smooth singular cohomology is bijective in every degree on every
σ-compact Hausdorff boundaryless manifold modelled on a finite-dimensional space, by the countable
chart-union induction with the Mayer–Vietoris and disjoint-union steps. In particular every open
subset of such a manifold, e.g. the interior of a compact manifold with boundary, satisfies the
de Rham theorem.
-/
open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

noncomputable section

namespace IndexTheory.DeRham

universe u

section SigmaCompact

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Open subsets of a chart domain are de Rham. -/
theorem isDeRhamIso_chart_of_boundaryless (x : M) (U : Opens M)
    (hU : (U : Set M) ⊆ (chartAt H x).source) : IsDeRhamIso I U :=
  isDeRhamIso_of_subset_chartAt I
    (isDeRhamIso_opens_normedSpace (mayerVietorisStep (I := 𝓘(ℝ, E)) (N := E))
      (disjointUnionStep 𝓘(ℝ, E))) x U hU

variable [T2Space M] [SigmaCompactSpace M]

/-- A finite union of chart-contained open sets of a σ-compact manifold is de Rham. -/
theorem isDeRhamIso_of_isFinChartUnion (V : Opens M) (hV : IsFinChartUnion (H := H) V) :
    IsDeRhamIso I V := by
  obtain ⟨s, hs, rfl⟩ := hV
  rw [Finset.sup_eq_iSup]
  exact isDeRhamIso_biSup_of_subset_chartAt I (isDeRhamIso_chart_of_boundaryless I)
    (mayerVietorisStep (I := I) (N := M)) s id hs

/-- A sequence of finite chart unions, meeting only when adjacent, has de Rham union. -/
theorem isDeRhamIso_iSup_seq (U : ℕ → Opens M) (hU : ∀ n, IsFinChartUnion (H := H) (U n))
    (hsep : ∀ n m, n + 2 ≤ m → Disjoint (U n) (U m)) : IsDeRhamIso I (⨆ n, U n : Opens M) := by
  have hMV : MayerVietorisStep I M := mayerVietorisStep (I := I) (N := M)
  have hP : ∀ n, IsDeRhamIso I (U n) := fun n => isDeRhamIso_of_isFinChartUnion I _ (hU n)
  have hP' : ∀ n, IsDeRhamIso I (U n ⊓ U (n + 1) : Opens M) :=
    fun n => isDeRhamIso_of_isFinChartUnion I _ ((hU n).inf (hU (n + 1)))
  exact prop_iSup_of_disjoint_of_two_le (P := fun V : Opens M => IsDeRhamIso I V)
    (fun A B hA hB hAB => hMV A B hA hB hAB)
    (fun W hW hWi => disjointUnionStep I W hW hWi) U hsep hP hP'

/-- **The de Rham theorem for a σ-compact manifold.** For a σ-compact Hausdorff boundaryless
manifold modelled on a finite-dimensional real normed space (compact or not, e.g. the interior
of a compact manifold with boundary), integration over smooth singular simplices induces a
bijection `H^k_dR(M) → H^k_smooth(M; ℝ)` in every degree. -/
theorem isDeRhamIso_of_sigmaCompactSpace : IsDeRhamIso I M := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hU, hsep, hcov⟩ := exists_seq_isFinChartUnion (H := H) (M := M)
  have h : IsDeRhamIso I (⊤ : Opens M) := (isDeRhamIso_iSup_seq I U hU hsep).of_opens_eq hcov
  exact h.of_diffeomorph (topDiffeomorph I)

/-- The de Rham theorem in every degree for a σ-compact boundaryless manifold. -/
theorem deRhamTheorem_of_sigmaCompactSpace (k : ℕ) :
    Function.Bijective (deRhamHom (I := I) (M := M) k) :=
  isDeRhamIso_of_sigmaCompactSpace I k

/-- The de Rham isomorphism `H^k_dR(M) ≃ H^k_smooth(M; ℝ)` for a σ-compact boundaryless
manifold. -/
def deRhamEquivOfSigmaCompact (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k ≃ₗ[ℝ] smoothSingularCohomology I M k :=
  LinearEquiv.ofBijective (deRhamHom k) (deRhamTheorem_of_sigmaCompactSpace I k)

theorem deRhamEquivOfSigmaCompact_apply (k : ℕ) (c : deRhamCohomology (IM := I) (M := M) k) :
    deRhamEquivOfSigmaCompact I k c = deRhamHom k c := rfl

end SigmaCompact

section OpenSubsets

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Every open subset of a σ-compact manifold is de Rham** (e.g. the interior of a compact
smooth domain). -/
theorem isDeRhamIso_opens (U : Opens M) : IsDeRhamIso I U := by
  have : SigmaCompactSpace U := sigmaCompactSpace_opens I U
  exact isDeRhamIso_of_sigmaCompactSpace I

end OpenSubsets

end IndexTheory.DeRham
