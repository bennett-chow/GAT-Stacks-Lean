import IndexTheory.Index.ComplexProjectiveCellHomology
import DifferentialGeometry.Topology.Simplex.OpenCell
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Mathlib.Tactic.Linter

/-!
# Integral relative homology of complex projective space modulo a hyperplane

For a nontrivial finite-dimensional complex normed space `E`, the actual integral
singular homology of `(ℙ(E × ℂ), ℙ(E))` vanishes in every degree other than
`dim_ℝ E = 2 dim_ℂ E`, and in that degree it is infinite cyclic. The computation goes
through the attached simplex, its open cell, the open Euclidean ball and the pinned
Euclidean local homology; it uses the same integral relative homology as the
Donaldson cap-power obstruction.

No absolute homology of projective space, fundamental class or cap product is
computed here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveRelativeHomology
open Metric Topology CategoryTheory
open Convexity.StdSimplex DifferentialGeometry.Simplex DifferentialGeometry.Topology
open IndexTheory.Index.ComplexProjectiveDiskAttachment IndexTheory.Index.ComplexProjectiveCellHomology

/-- The barycenter as a point of the open cell. -/
def openBarycenter (n : ℕ) : openCell (Fin (n + 1)) :=
  ⟨coordinateBarycenter, barycenter_mem_openCell⟩

theorem punctured_openCell_eq (n : ℕ) :
    {x : openCell (Fin (n + 1)) | x.val ∈ punctured (Fin (n + 1))} =
      ({openBarycenter n}ᶜ : Set (openCell (Fin (n + 1)))) := by
  ext x
  change x.val ≠ coordinateBarycenter ↔ x ≠ openBarycenter n
  exact not_congr (Subtype.ext_iff (a1 := x) (a2 := openBarycenter n)).symm

/-- Relative integral homology of the simplex modulo its boundary is the local
homology of its open cell at the barycenter. -/
def simplexLocalIso (n k : ℕ) :
    integralLocalHomology k (openBarycenter n) ≅
      integralRelativeHomology k (boundary (Fin (n + 1))) :=
  eqToIso (congrArg (fun A : Set (openCell (Fin (n + 1))) => integralRelativeHomology k A)
      (punctured_openCell_eq n).symm) ≪≫
    openCellRelativeHomologyIso integralSingularCoefficients k

/-- The open cell is locally the Euclidean space `ℝⁿ` at the barycenter. -/
def openCellEuclideanIso (n k : ℕ) :
    integralLocalHomology k (openBarycenter n) ≅
      integralLocalHomology k ((stdSimplexOpenBallHomeomorph n (openBarycenter n) :
        ball (0 : Fin n → ℝ) 1) : Fin n → ℝ) :=
  integralLocalHomologyHomeomorphIso k (stdSimplexOpenBallHomeomorph n) (openBarycenter n) ≪≫
    integralLocalHomologyNeighborhoodIso k _ (ball (0 : Fin n → ℝ) 1) isOpen_ball
      (stdSimplexOpenBallHomeomorph n (openBarycenter n)).prop

/-- The simplex relative homology vanishes outside its dimension, when `n ≥ 2`. -/
theorem simplexRelative_subsingleton (n k : ℕ) (hn : 2 ≤ n) (hk : k ≠ n) :
    Subsingleton (integralRelativeHomology k (boundary (Fin (n + 1)))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e : (Fin (j + 2) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (j + 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (j + 2) => ℝ)).symm.toHomeomorph
  let p : Fin (j + 2) → ℝ := ((stdSimplexOpenBallHomeomorph (j + 2) (openBarycenter (j + 2)) :
      ball (0 : Fin (j + 2) → ℝ) 1) : Fin (j + 2) → ℝ)
  have := integralEuclideanLocal_subsingleton (EuclideanSpace ℝ (Fin (j + 2))) j k
    finrank_euclideanSpace_fin hk (e p)
  exact ((simplexLocalIso (j + 2) k).symm ≪≫ openCellEuclideanIso (j + 2) k ≪≫
    integralLocalHomologyHomeomorphIso k e p).toLinearEquiv.injective.subsingleton

/-- The simplex relative homology in its own dimension is infinite cyclic. -/
theorem simplexRelative_generator (n : ℕ) :
    ∃ c : integralRelativeHomology n (boundary (Fin (n + 1))),
      Function.Bijective (fun z : ℤ => z • c) := by
  have key : ∃ c : integralLocalHomology (Module.finrank ℝ (Fin n → ℝ))
      ((stdSimplexOpenBallHomeomorph n (openBarycenter n) : ball (0 : Fin n → ℝ) 1) :
        Fin n → ℝ), Function.Bijective (fun z : ℤ => z • c) :=
    exists_integralLocalHomology_generator _
  rw [Module.finrank_fin_fun] at key
  obtain ⟨c, hc⟩ := key
  let e := ((simplexLocalIso n n).symm ≪≫ openCellEuclideanIso n n).toLinearEquiv
  refine ⟨e.symm c, ?_⟩
  simpa only [Function.comp_def, map_zsmul] using e.symm.bijective.comp hc

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The integral relative homology of `(ℙ(E × ℂ), ℙ(E))` is that of the attached simplex. -/
def projectiveRelativeIso (k : ℕ) :
    integralRelativeHomology k (boundary (Fin (cellDim E + 1))) ≅
      integralRelativeHomology k (Set.range (hyperplaneMap E)) :=
  relativeHomologyIso E integralSingularCoefficients k

theorem two_le_cellDim [Nontrivial E] : 2 ≤ cellDim E := by
  have := Module.finrank_pos (R := ℂ) (M := E)
  rw [cellDim_eq]
  omega

/-- The relative homology of `(ℙ(E × ℂ), ℙ(E))` vanishes in every degree other than
`dim_ℝ E`. -/
theorem projectiveRelative_subsingleton [Nontrivial E] (k : ℕ) (hk : k ≠ cellDim E) :
    Subsingleton (integralRelativeHomology k (Set.range (hyperplaneMap E))) := by
  have := simplexRelative_subsingleton (cellDim E) k (two_le_cellDim E) hk
  exact (projectiveRelativeIso E k).symm.toLinearEquiv.injective.subsingleton

/-- In degree `dim_ℝ E` the relative homology of `(ℙ(E × ℂ), ℙ(E))` is infinite cyclic. -/
theorem projectiveRelative_generator :
    ∃ c : integralRelativeHomology (cellDim E) (Set.range (hyperplaneMap E)),
      Function.Bijective (fun z : ℤ => z • c) := by
  obtain ⟨c, hc⟩ := simplexRelative_generator (cellDim E)
  let e := (projectiveRelativeIso E (cellDim E)).toLinearEquiv
  refine ⟨e c, ?_⟩
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hc

end IndexTheory.Index.ComplexProjectiveRelativeHomology
#lint- only unusedArguments simpNF checkType synTaut
