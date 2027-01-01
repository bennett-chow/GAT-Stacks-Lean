/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.BilinearCoordinates
import RicciFlow.Analysis.InnerProductSpace.HilbertSchmidtOperator
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearNorm

/-! # The actual coframe coefficient norm controls its bilinear operator norm

All three slots are transported by the actual metric coframe. The explicit
ordered coefficient norm equals its Hilbert–Schmidt norm and therefore bounds
the ordinary operator norm on fixed Euclidean coordinates.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

private theorem inverse_basis (x : M) (i : ι) :
    (metricFrameCoordinates g X hframe horth x).symm (EuclideanSpace.basisFun ι ℝ i) =
      X i x := by
  rw [metricFrameCoordinates_symm_apply]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The actual coefficient map preserves the full ordered tensor norm
as an explicit Hilbert–Schmidt norm. -/
theorem bilinearHilbertSchmidtNorm_metricFrameBilinearCoordinates (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    (metricFrameBilinearCoordinates g X hframe horth x T).bilinearHilbertSchmidtNorm =
      orderedBilinearNorm (g.inner x) (fun i => X i x) T := by
  rw [bilinearHilbertSchmidtNorm_eq_sqrt_coeff_sum (EuclideanSpace.basisFun ι ℝ)
    (EuclideanSpace.basisFun ι ℝ) (EuclideanSpace.basisFun ι ℝ)]
  simp only [orderedBilinearNorm, metricFrameBilinearCoordinates_apply, inverse_basis]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply,
    dotProduct, PiLp.single_apply, metricFrameCoordinates_apply]

/-- No output or input dimension factor is lost in passing from the
actual ordered metric coefficient norm to the Euclidean operator norm. -/
theorem norm_metricFrameBilinearCoordinates_le_orderedBilinearNorm (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    ‖metricFrameBilinearCoordinates g X hframe horth x T‖ ≤
      orderedBilinearNorm (g.inner x) (fun i => X i x) T := by
  rw [← bilinearHilbertSchmidtNorm_metricFrameBilinearCoordinates g X hframe horth]
  exact norm_le_bilinearHilbertSchmidtNorm _

end DifferentialGeometry
