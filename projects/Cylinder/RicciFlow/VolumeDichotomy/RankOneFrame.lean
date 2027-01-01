import RicciFlow.VolumeDichotomy.SimpleTopLine
import DifferentialGeometry.Analysis.InnerProductSpace.SpectralRank

/-! # Choosing one fixed orthonormal eigenframe at a rank-one limit -/
noncomputable section
open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Eucl := EuclideanSpace ℝ (Fin 3)

/-- Coefficients of an operator in a single fixed orthonormal frame. -/
def sectionMatrixInBasis (b : OrthonormalBasis (Fin 3) ℝ Eucl) (A : Mat) : Mat :=
  Matrix.of fun i j => inner ℝ (b i) (A.toEuclideanLin (b j))

private theorem sectionMatrixInBasis_continuous (b : OrthonormalBasis (Fin 3) ℝ Eucl) :
    Continuous (sectionMatrixInBasis b) := by
  let L : Mat →ₗ[ℝ] Mat :=
    { toFun := sectionMatrixInBasis b
      map_add' := by
        intro A B
        ext i j
        simp [sectionMatrixInBasis, map_add, inner_add_right]
      map_smul' := by
        intro c A
        ext i j
        simp [sectionMatrixInBasis, map_smul, real_inner_smul_right] }
  exact L.continuous_of_finiteDimensional

/-- A positive semidefinite rank-one limit selects a *single* adapted frame.
Every matrix of the sequence is expressed in that same basis. -/
theorem exists_fixed_frame_of_rankOne_limit {A : Mat} (hA : A.PosSemidef)
    (hr : A.rank = 1) {B : ℕ → Mat} (hB : Tendsto B atTop (𝓝 A)) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ Eucl) (a : ℝ), 0 < a ∧
      sectionMatrixInBasis b A = rankOneDiagonal a ∧
      Tendsto (fun n => sectionMatrixInBasis b (B n)) atTop (𝓝 (rankOneDiagonal a)) := by
  let L := A.toEuclideanLin
  have hs : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hd : Module.finrank ℝ Eucl = 3 := by simp
  let b := hs.eigenvectorBasis hd
  let ev := hs.eigenvalues hd
  have hp : L.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hdim : Module.finrank ℝ L.range = 1 := by
    exact (Matrix.rank_eq_finrank_range_toLin A
      (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3))).symm.trans hr
  obtain ⟨h₀, htail⟩ := hp.eigenvalues_of_finrank_range_eq_one hd hdim
  have hdiag : sectionMatrixInBasis b A = rankOneDiagonal (ev 0) := by
    ext i j
    change inner ℝ (b i) (L (b j)) = _
    rw [show L (b j) = ev j • b j from hs.apply_eigenvectorBasis hd j,
      real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    fin_cases i <;> fin_cases j <;> simp [rankOneDiagonal, Matrix.diagonal, ev, htail]
  refine ⟨b, ev 0, h₀, hdiag, ?_⟩
  rw [← hdiag]
  exact (sectionMatrixInBasis_continuous b).continuousAt.tendsto.comp hB

end RicciFlow.VolumeDichotomy
