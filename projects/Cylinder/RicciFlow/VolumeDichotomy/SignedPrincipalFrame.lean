import RicciFlow.VolumeDichotomy.IntrinsicProjectionCoordinates
import RicciFlow.VolumeDichotomy.CenteredAmbientRicciLimit
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry

/-! # Existence of a principal horizontal frame for each prescribed unit normal -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold Matrix DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private theorem principal_bilinear_change
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Y Z : Fin 3 → V) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hZ : ∀ i, Z i = ∑ k, U i k • Y k) (i j : Fin 3) :
    C (Z i) (Z j) = (U * Matrix.of (fun a b => C (Y a) (Y b)) * Uᵀ) i j := by
  rw [hZ i,hZ j]
  simp [Matrix.mul_apply,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.smul_apply]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem intrinsicHorizontalCurvatureForm_eq_hodge_in_basis
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 3) :
    intrinsicHorizontalCurvatureForm g x (b 0) (b i.succ) (b j.succ) =
      pointwiseHorizontalHodgeMatrix g x (fun k => b k.succ) i j := by
  rw [intrinsicHorizontalCurvatureForm_apply,hb]
  simpa only [Fin.succ_inj] using
    (pointwiseHorizontalHodgeMatrix_eq_horizontalRicci g x b hb i j).symm

/-- Pointwise principal frames exist even at multiple eigenvalues. Only their center values
are diagonalized. Covariant derivatives can then use smooth horizontal extensions. -/
theorem exists_horizontal_principal_four_basis (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (n : TangentSpace I x) (hn : g.inner x n n = 1) :
    ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (μ : Fin 3 → ℝ),
      b 0 = n ∧ (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ := by
  classical
  obtain ⟨c,hc,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x) hdim n hn
  change ∀ i j, g.inner x (c i) (c j) = if i = j then 1 else 0 at hON
  let Y := fun i : Fin 3 => c i.succ
  let A := pointwiseHorizontalHodgeMatrix g x Y
  have hA : A.IsHermitian := pointwiseHorizontalHodgeMatrix_isHermitian g x Y
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hA.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
  have hUU : U * Uᵀ = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd : U*A*Uᵀ = Matrix.diagonal hA.eigenvalues := by
    simpa [U,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  let Z := fun i : Fin 3 => ∑ k, U i k • Y k
  let v : Fin 4 → TangentSpace I x := Fin.cons (c 0) Z
  have hZ (i j : Fin 3) : g.inner x (Z i) (Z j) = if i = j then 1 else 0 := by
    change _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [← hUU]
    simp [Z,Y,Matrix.mul_apply,map_smul,_root_.add_apply,_root_.smul_apply,hON,Fin.sum_univ_three]
  have hcZ (j : Fin 3) : g.inner x (c 0) (Z j) = 0 := by
    simp [Z,Y,map_smul,hON,Ne.symm (Fin.succ_ne_zero _)]
  have hv (i j : Fin 4) : g.inner x (v i) (v j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
    · simpa [v] using hON 0 0
    · simpa [v,Ne.symm (Fin.succ_ne_zero q)] using hcZ q
    · rw [g.symm]; simpa [v] using hcZ p
    · simpa [v] using hZ p q
  obtain ⟨b,hb⟩ := basis_of_orthonormal_four_frame g x hdim v hv
  have hbON (i j : Fin 4) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    rw [hb,hb,hv]
  refine ⟨b,hA.eigenvalues,(hb 0).trans hc,hbON,?_⟩
  let C := intrinsicHorizontalCurvatureForm g x (c 0)
  have hC : Matrix.of (fun i j => C (Y i) (Y j)) = A := by
    ext i j
    exact intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x c hON i j
  ext i j
  rw [← intrinsicHorizontalCurvatureForm_eq_hodge_in_basis g x b hbON,hb,hb,hb]
  change C (Z i) (Z j) = _
  rw [principal_bilinear_change C Y Z U (fun _ => rfl),hC,hd]

end RicciFlow.VolumeDichotomy
