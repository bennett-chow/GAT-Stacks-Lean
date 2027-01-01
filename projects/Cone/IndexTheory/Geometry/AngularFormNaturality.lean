import IndexTheory.Geometry.UnitSphereLocalIsometry
import IndexTheory.Geometry.UnitTangentNormalizationNaturality
import IndexTheory.Geometry.VolumeCurvatureNaturality
import IndexTheory.Geometry.AngularBoundaryExpression4

/-! # Naturality of the constructed Chern angular form -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm

private theorem boundaryExpression_map
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (volE : E [⋀^Fin 4]→L[ℝ] ℝ) (volF : F [⋀^Fin 4]→L[ℝ] ℝ)
    (curvE : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (curvF : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)
    (hvol : ∀ v, volF (L ∘ v) = volE v)
    (hcurv : ∀ v, curvF (L ∘ v) = curvE v)
    (u : E) (theta proj : Fin 3 → E) :
    boundaryExpression volF curvF (L u) (L ∘ theta) (L ∘ proj) =
      boundaryExpression volE curvE u theta proj := by
  have hv := hvol (Matrix.vecCons u theta)
  have h₀ := hcurv ![u,theta 0,proj 1,proj 2]
  have h₁ := hcurv ![u,theta 1,proj 2,proj 0]
  have h₂ := hcurv ![u,theta 2,proj 0,proj 1]
  have hvec : L ∘ Matrix.vecCons u theta = Matrix.vecCons (L u) (L ∘ theta) := by
    funext i
    fin_cases i <;> rfl
  have hmap (a b c d : E) : L ∘ ![a,b,c,d] = ![L a,L b,L c,L d] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hv
  rw [hmap] at h₀ h₁ h₂
  simp only [boundaryExpression, Function.comp_apply]
  rw [hv, h₀, h₁, h₂]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The actual constructed angular form is natural under an oriented local
isometry, using the actual tangent map restricted to the unit tangent bundle. -/
theorem pullback_four_localPullMetric
    (g : SmoothRiemannianMetric I N) {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p)
    (oM : ManifoldOrientation I M 4) (oN : ManifoldOrientation I N 4)
    (hpos : ∀ x, Orientation.map (Fin 4)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (p x)) :
    let T := mapLocalIsometry (localPullMetric g p hp) g hp (localPullMetric_inner g p hp)
    DifferentialForm.pullback T T.contMDiff (four g oN) =
      four (localPullMetric g p hp) oM := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [oM.dimension_eq]; norm_num)
  let gM := localPullMetric g p hp
  let hm := localPullMetric_inner g p hp
  let T := mapLocalIsometry gM g hp hm
  dsimp only
  apply ContMDiffSection.ext
  intro z
  apply ContinuousAlternatingMap.ext
  intro X
  change four g oN (T z) (fun i => mfderiv SModel SModel T z (X i)) = four gM oM z X
  rw [four_apply_boundaryExpression, four_apply_boundaryExpression]
  let L : TangentSpace I (base z) →L[ℝ] TangentSpace I (p (base z)) := mfderiv I I p (base z)
  have htheta : (fun i => tautologicalCovariantDerivative g (T z)
      (mfderiv SModel SModel T z (X i))) =
      L ∘ (fun i => tautologicalCovariantDerivative gM z (X i)) := by
    funext i
    exact (tautologicalCovariantDerivative_mapLocalIsometry gM g hp hm z (X i)).symm
  have hproj : (fun i => mfderiv SModel I (projection g) (T z)
      (mfderiv SModel SModel T z (X i))) =
      L ∘ (fun i => mfderiv SModel I (projection gM) z (X i)) := by
    funext i
    exact (mfderiv_projection_mapLocalIsometry gM g hp hm z (X i)).symm
  rw [htheta, hproj]
  change boundaryExpression (metricVolumeFormAt g oN (p (base z)))
    (volumeCurvatureTensor g oN (p (base z))) (L (vec z))
    (L ∘ (fun i => tautologicalCovariantDerivative gM z (X i)))
    (L ∘ (fun i => mfderiv SModel I (projection gM) z (X i))) = _
  apply boundaryExpression_map L
  · intro v
    have hv := metricVolumeFormAt_map gM g oM oN (base z) (p (base z))
      (hp.mfderivToContinuousLinearEquiv (by simp) (base z))
      (fun a b => (hm (base z) a b).symm) (hpos (base z))
    exact congrArg (fun A : TangentSpace I (base z) [⋀^Fin 4]→L[ℝ] ℝ => A v) hv
  · intro v
    exact (volumeCurvatureTensor_localPullMetric g hp oM oN hpos (base z) v).symm

end IndexTheory.AngularForm

namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {A B P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace B] {K : ModelWithCorners ℝ A B}
  [TopologicalSpace P] [ChartedSpace B P] [IsManifold K ∞ P]

/-- The angular pullback of an actual normalized nonzero field is unchanged
when that field is mapped by an oriented local isometry. -/
theorem pullback_four_normalizeAlong_localPullMetric
    (g : SmoothRiemannianMetric I N) {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p)
    (oM : ManifoldOrientation I M 4) (oN : ManifoldOrientation I N 4)
    (hpos : ∀ x, Orientation.map (Fin 4)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (p x))
    (q : C^∞⟮K, P; I, M⟯) (V : (x : P) → TangentSpace I (q x))
    (hV : ContMDiff K I.tangent ∞ (fun x => (⟨q x,V x⟩ : TangentBundle I M)))
    (hne : ∀ x, V x ≠ 0) :
    let u := normalizeAlong (localPullMetric g p hp) q V hV hne
    let T := mapLocalIsometry (localPullMetric g p hp) g hp (localPullMetric_inner g p hp)
    DifferentialForm.pullback (T.comp u) (T.comp u).contMDiff (four g oN) =
      DifferentialForm.pullback u u.contMDiff (four (localPullMetric g p hp) oM) := by
  let u := normalizeAlong (localPullMetric g p hp) q V hV hne
  let T := mapLocalIsometry (localPullMetric g p hp) g hp (localPullMetric_inner g p hp)
  exact (DifferentialForm.pullback_comp u u.contMDiff T T.contMDiff (four g oN)).trans
    (congrArg (DifferentialForm.pullback u u.contMDiff)
      (pullback_four_localPullMetric g hp oM oN hpos))

end IndexTheory.AngularForm
