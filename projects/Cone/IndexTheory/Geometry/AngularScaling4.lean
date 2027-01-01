import IndexTheory.Geometry.VolumeCurvatureScaling4
import IndexTheory.Geometry.UnitTangentNormalizationScaling

/-! # Invariance of the actual normalized angular pullback under metric scaling -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff BigOperators Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
namespace IndexTheory.AngularForm
private theorem boundaryExpression_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : E [⋀^Fin 4]→L[ℝ] ℝ)
    (curv : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (u : E) (theta projection : Fin 3 → E) (c a : ℝ) (ha : c*a^2 = 1) :
    boundaryExpression (c^2 • vol) (c • curv) (a • u)
      (fun i => a • theta i) projection = boundaryExpression vol curv u theta projection := by
  have hv : vol (Matrix.vecCons (a • u) (fun i => a • theta i)) =
      a^4 * vol (Matrix.vecCons u theta) := by
    have h := vol.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ
      (fun _ : Fin 4 => a) (Matrix.vecCons u theta)
    have he : (fun i : Fin 4 => a • Matrix.vecCons u theta i) =
        Matrix.vecCons (a • u) (fun i => a • theta i) := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    have hev (v : Fin 4 → E) : vol.toContinuousMultilinearMap.toMultilinearMap v = vol v := rfl
    simpa only [hev,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h
  have hk (v w z : E) : curv ![a • u,a • v,w,z] = a^2 * curv ![u,v,w,z] := by
    have h := curv.toMultilinearMap.map_smul_univ ![a,a,1,1] ![u,v,w,z]
    have he : (fun i : Fin 4 => ![a,a,1,1] i • ![u,v,w,z] i) = ![a • u,a • v,w,z] := by
      funext i
      fin_cases i <;> simp
    rw [he] at h
    simpa [Fin.prod_univ_succ,pow_two,mul_assoc,smul_eq_mul] using h
  unfold boundaryExpression
  simp only [ContinuousAlternatingMap.smul_apply,smul_apply,
    smul_eq_mul,hv,hk]
  have h4 : c^2*a^4 = 1 := by
    calc
      _ = (c*a^2)^2 := by ring
      _ = 1 := by rw [ha]; norm_num
  calc
    _ = (1 / (12 * Real.pi^2)) * (6 * (c^2*a^4) * vol (Matrix.vecCons u theta)) +
        (1 / (8 * Real.pi^2)) * ((c*a^2) *
          (curv ![u,theta 0,projection 1,projection 2] +
           curv ![u,theta 1,projection 2,projection 0] +
           curv ![u,theta 2,projection 0,projection 1])) := by ring
    _ = _ := by rw [ha,h4]; ring

variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]
section Four
variable {M₄ : Type} [TopologicalSpace M₄] [ChartedSpace Euclidean4 M₄]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M₄] [T2Space M₄] [IsManifold J ∞ P]

/-- The angular form pulled back by the actual normalization of the same
nonvanishing field is invariant under positive constant metric scaling.
No compact filling, boundary assumption or extension of the metric is needed. -/
theorem pullback_normalizeAlong_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) M₄)
    (o : ManifoldOrientation 𝓘(ℝ,Euclidean4) M₄ 4)
    (q : C^∞⟮J,P;𝓘(ℝ,Euclidean4),M₄⟯)
    (V : (p : P) → TangentSpace 𝓘(ℝ,Euclidean4) (q p))
    (hV : ContMDiff J 𝓘(ℝ,Euclidean4).tangent ∞
      (fun p => (⟨q p,V p⟩ : TangentBundle 𝓘(ℝ,Euclidean4) M₄)))
    (hne : ∀ p, V p ≠ 0) :
    let u := normalizeAlong g q V hV hne
    let u' := normalizeAlong (scaleMetric c hc g) q V hV hne
    DifferentialForm.pullback u' u'.contMDiff (four (scaleMetric c hc g) o) =
      DifferentialForm.pullback u u.contMDiff (four g o) := by
  dsimp only
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro X
  let a := (Real.sqrt c)⁻¹
  let u := normalizeAlong g q V hV hne
  let u' := normalizeAlong (scaleMetric c hc g) q V hV hne
  let vol := metricVolumeFormAt g o (q p)
  let curv := volumeCurvatureTensor g o (q p)
  let v := (Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p
  let θ := fun i => tautologicalCovariantDerivative g (u p)
    (mfderiv J _ u p (X i))
  let dq := fun i => mfderiv J 𝓘(ℝ,Euclidean4) q p (X i)
  have ha : c*a^2 = 1 := by
    dsimp [a]
    rw [inv_pow,Real.sq_sqrt hc.le,mul_inv_cancel₀ hc.ne']
  calc
    _ = boundaryExpression (metricVolumeFormAt (scaleMetric c hc g) o (q p))
        (volumeCurvatureTensor (scaleMetric c hc g) o (q p))
        ((Real.sqrt ((scaleMetric c hc g).inner (q p) (V p) (V p)))⁻¹ • V p)
        (fun i => tautologicalCovariantDerivative (scaleMetric c hc g) (u' p)
          (mfderiv J _ u' p (X i))) dq :=
      pullback_normalizeAlong_apply_boundaryExpression (scaleMetric c hc g) o q V hV hne p X
    _ = boundaryExpression (c^2 • vol) (c • curv) (a • v) (fun i => a • θ i) dq := by
      congr 1
      · exact metricVolumeFormAt_scaleMetric_four c hc g o (q p)
      · exact volumeCurvatureTensor_scaleMetric c hc g o (q p)
      · exact vec_normalizeAlong_scaleMetric c hc g q V hV hne p
      · funext i
        exact tautologicalCovariantDerivative_normalizeAlong_scaleMetric c hc g q V hV hne p (X i)
    _ = boundaryExpression vol curv v θ dq := boundaryExpression_scale vol curv v θ dq c a ha
    _ = _ := (pullback_normalizeAlong_apply_boundaryExpression g o q V hV hne p X).symm

end Four
end IndexTheory.AngularForm
