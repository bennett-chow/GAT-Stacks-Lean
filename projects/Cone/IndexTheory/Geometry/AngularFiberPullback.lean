import IndexTheory.Geometry.UnitSphereFiberFrame
import IndexTheory.Geometry.AngularNumeratorZero
import IndexTheory.Geometry.AngularNumeratorOne
import IndexTheory.Integration.EuclideanVolumeForm

/-! # Angular numerators in a positive orthonormal fiber frame -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- The curvature numerator restricts to zero on every orthonormal fiber parametrization. -/
theorem oneNumerator_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (oneNumerator g o) = 0 := by
  let f := fiberParametrizationOfBasis g x b hb
  have hπ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (X : TangentSpace (𝓡 3) v) :
      mfderiv SModel I (projection g) (f v) (mfderiv (𝓡 3) SModel f v X) = 0 := by
    have h := mfderiv_comp_apply v
      ((projection g).contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) v) X
    have hc : (projection g) ∘ f = fun _ => x := rfl
    rw [hc, mfderiv_const, zero_apply] at h
    exact h.symm
  apply ContMDiffSection.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro X
  let D := mfderiv (𝓡 3) SModel f v
  have hX : (fun i => D (X i)) = ![D (X 0), D (X 1), D (X 2)] := by
    funext i; fin_cases i <;> rfl
  change oneNumerator g o (f v) (fun i => D (X i)) = 0
  rw [hX, oneNumerator_apply]
  have hz (A B C : TangentSpace (𝓡 3) v) :
      volumeCurvatureTensor g o x ![vec (f v), tautologicalCovariantDerivative g (f v) (D A),
        mfderiv SModel I (projection g) (f v) (D B),
        mfderiv SModel I (projection g) (f v) (D C)] = 0 := by
    apply ContinuousMultilinearMap.map_coord_zero _ 2
    exact hπ v B
  change volumeCurvatureTensor g o x _ + volumeCurvatureTensor g o x _ +
    volumeCurvatureTensor g o x _ = 0
  exact (congrArg₂ (fun a b : ℝ => a + b)
    (congrArg₂ (fun a b : ℝ => a + b) (hz (X 0) (X 1) (X 2)) (hz (X 1) (X 2) (X 0)))
    (hz (X 2) (X 0) (X 1))).trans (by norm_num)

omit [I.Boundaryless] [T2Space M] in
/-- A positive metric frame pulls the actual volume form back to the standard determinant. -/
private theorem volumeForm_frame (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    let L := ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
    (metricVolumeFormAt g o x).compContinuousLinearMap L =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet := by
  dsimp only
  let L := ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hL : (fun i => L (e i)) = b := by
    funext i
    change b.equivFun.symm (fun j => (EuclideanSpace.basisFun (Fin 4) ℝ i) j) = b i
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    exact b.equivFun.symm_apply_eq.mpr (by ext j; simp [eq_comm])
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [((metricVolumeFormAt g o x).compContinuousLinearMap L).toAlternatingMap.eq_smul_basis_det e]
  change metricVolumeFormAt g o x (fun i => L (e i)) • e.det = e.det
  rw [hL, metricVolumeFormAt_apply_basis g o x b hb ho, one_smul]

/-- In any positive orthonormal metric frame, Φ₀ is six times the standard radial form. -/
theorem zeroNumerator_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (zeroNumerator g o) =
      (6 : ℝ) • DifferentialForm.pullback
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet) := by
  let f := fiberParametrizationOfBasis g x b hb
  let L := ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
  have hθ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (X : TangentSpace (𝓡 3) v) :
      tautologicalCovariantDerivative g (f v) (mfderiv (𝓡 3) SModel f v X) =
        L (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          EuclideanSpace ℝ (Fin 4)) v X) := by
    rw [tautologicalCovariantDerivative_fiberParametrizationOfBasis]
    have hc := mvfderiv_comp_apply v
      (L.toContinuousLinearMap.mdifferentiableAt)
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) v) X
    have hd : mvfderiv (𝓡 4) L v.val = (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] TangentSpace I x) := by
      exact L.toContinuousLinearMap.mfderiv_eq
    exact hc.trans (congrArg (fun A => A (mfderiv (𝓡 3) (𝓡 4)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v X)) hd)
  apply ContMDiffSection.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro X
  change zeroNumerator g o (f v) (fun i => mfderiv (𝓡 3) SModel f v (X i)) = _
  rw [zeroNumerator_apply]
  simp only [hθ]
  have hval := congrArg (fun A => A (Fin.cons v.val (fun i =>
      mfderiv (𝓡 3) (𝓡 4) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) v (X i)))) (volumeForm_frame g o x b hb ho)
  have hvec : (Fin.cons (vec (f v)) (fun i => L (mfderiv (𝓡 3) (𝓡 4)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v (X i)))) =
      (fun i => L ((Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin 4)) v.val (fun j => mfderiv (𝓡 3) (𝓡 4)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v (X j))) i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change 6 * metricVolumeFormAt g o x (Fin.cons (vec (f v)) _) = _
  rw [hvec]
  exact congrArg (fun r : ℝ => 6 * r) hval

end IndexTheory.AngularForm
