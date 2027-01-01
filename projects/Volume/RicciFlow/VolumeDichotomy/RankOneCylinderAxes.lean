/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NormalizedCylinderJets
import RicciFlow.VolumeDichotomy.SectionalLimitTrace
import RicciFlow.VolumeDichotomy.RankOneFrame

/-! # Classification of the limiting sectional matrices at scalar one -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Filter DifferentialGeometry DifferentialGeometry.Analysis.Convex
open scoped Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private def cylinderConjugation (U B : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := U * B * Uᵀ

/-- A positive semidefinite rank-one matrix with trace one half lies on the
compact orbit of the normalized round cylinder. The axis is unoriented. -/
theorem mem_normalizedCylinderSectionalMatrices_of_rank_one
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (hr : A.rank = 1)
    (ht : A.trace = 1 / 2) : A ∈ normalizedCylinderSectionalMatrices := by
  obtain ⟨b, a, ha, hd, -⟩ := exists_fixed_frame_of_rankOne_limit hA hr
    (B := fun _ => A) tendsto_const_nhds
  let U : Matrix (Fin 3) (Fin 3) ℝ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix b.toBasis
  have hU : Uᵀ * U = 1 := by
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hU' : U * Uᵀ = 1 := by
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hinv : ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
      cylinderConjugation U (cylinderConjugation Uᵀ B) = B := by
    intro B
    change U * (Uᵀ * B * Uᵀᵀ) * Uᵀ = B
    rw [transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
      Matrix.mul_assoc, hU', Matrix.mul_one]
  have hcenter : cylinderConjugation Uᵀ A = rankOneDiagonal a := by
    rw [← hd]
    ext i j
    change (Uᵀ * A * Uᵀᵀ) i j = _
    rw [transpose_transpose]
    simp only [sectionMatrixInBasis, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, U, EuclideanSpace.basisFun_toBasis, Module.Basis.toMatrix_apply]
    simp [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have he := (hinv A).symm.trans (congrArg (cylinderConjugation U) hcenter)
  change A = U * rankOneDiagonal a * Uᵀ at he
  have htr : A.trace = a := by
    rw [he,Matrix.trace_mul_comm _ Uᵀ,← Matrix.mul_assoc,hU,Matrix.one_mul]
    simp [rankOneDiagonal,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
  have hav : a = 1 / 2 := htr.symm.trans ht
  refine ⟨b 0,mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one 0),?_⟩
  rw [he,hav]
  ext i j
  simp [normalizedCylinderSectionalMatrix,rankOneDiagonal,Matrix.mul_apply,Fin.sum_univ_three,
    Matrix.diagonal_apply,Matrix.transpose_apply,U,EuclideanSpace.basisFun_toBasis,
    Module.Basis.toMatrix_apply,Matrix.vecMulVec_apply]
  ring_nf
  simp

open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff _root_.Topology
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual rank-one limit on the zero-AVR model represents one of the
normalized cylindrical operators in the original choice of frame. -/
theorem rank_one_horizontal_limit_mem_normalizedCylinderSectionalMatrices
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f)
    (hr : B.rank = 1) :
    B ∈ normalizedCylinderSectionalMatrices := by
  obtain ⟨ht,hpos⟩ := horizontalSectionalLimit_trace_and_posSemidef hn hdim hzero κ
    hcompare hreg hexclude hvol hB
  exact mem_normalizedCylinderSectionalMatrices_of_rank_one hpos hr ht

end RicciFlow.VolumeDichotomy
