import IndexTheory.Geometry.MetricNormalizationFirstJet
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling

/-! # The actual normalized field and covariant derivative under metric scaling -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open IndexTheory.AngularForm
namespace DifferentialGeometry.MetricUnitTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

omit [T2Space M] in
/-- The same vector field normalized for a scaled metric has the expected
inverse square-root weight, at the identical base point. -/
theorem vec_normalizeAlong_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮J,P;I,M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) :
    vec (normalizeAlong (scaleMetric c hc g) q V hV hne p) =
      (Real.sqrt c)⁻¹ • vec (normalizeAlong g q V hV hne p) := by
  change (Real.sqrt ((scaleMetric c hc g).inner (q p) (V p) (V p)))⁻¹ • V p =
    (Real.sqrt c)⁻¹ • ((Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p)
  rw [scaleMetric_inner,Real.sqrt_mul hc.le,mul_inv_rev,mul_comm,smul_smul]

/-- The actual covariant derivative of the normalized field has the same
inverse square-root weight under constant scaling. -/
theorem tautologicalCovariantDerivative_normalizeAlong_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮J,P;I,M⟯) (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) (X : TangentSpace J p) :
    let u := normalizeAlong g q V hV hne
    let u' := normalizeAlong (scaleMetric c hc g) q V hV hne
    tautologicalCovariantDerivative (scaleMetric c hc g) (u' p) (mfderiv J SModel u' p X) =
      (Real.sqrt c)⁻¹ • tautologicalCovariantDerivative g (u p) (mfderiv J SModel u p X) := by
  let e := trivializationAt E (TangentSpace I) (q p)
  have he : q p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (q p)
  let u := normalizeAlong g q V hV hne
  let Z := fun y => (Real.sqrt (g.inner (q y) (V y) (V y)))⁻¹ • V y
  let z := fun y => e.continuousLinearMapAt ℝ (q y) (Z y)
  have hz : MDifferentiableAt J 𝓘(ℝ,E) z p := by
    have ht := ((inclusion g).contMDiff.comp u.contMDiff) p
    have ht' := ((e.contMDiffAt_iff (IB := I) (e.mem_source.mpr he)).mp ht).2
    apply (ht'.mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [q.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds he)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z y)
  have heq : (fun y => e.continuousLinearMapAt ℝ (q y)
      ((Real.sqrt ((scaleMetric c hc g).inner (q y) (V y) (V y)))⁻¹ • V y)) =
      fun y => (Real.sqrt c)⁻¹ • z y := by
    funext y
    change e.continuousLinearMapAt ℝ (q y)
      (vec (normalizeAlong (scaleMetric c hc g) q V hV hne y)) = _
    rw [vec_normalizeAlong_scaleMetric]
    change e.continuousLinearMapAt ℝ (q y) ((Real.sqrt c)⁻¹ • Z y) = _
    exact map_smul _ _ _
  dsimp only
  rw [tautologicalCovariantDerivative_normalizeAlong_coord (scaleMetric c hc g) q V hV hne e p he,
    tautologicalCovariantDerivative_normalizeAlong_coord g q V hV hne e p he]
  rw [heq]
  simp only [lcConn_scaleMetric,scaleMetric_inner,Real.sqrt_mul hc.le,mul_inv_rev]
  have hv : (Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ * (Real.sqrt c)⁻¹ =
      (Real.sqrt c)⁻¹ * (Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ := mul_comm _ _
  rw [hv]
  simp only [← smul_smul,map_smul]
  rw [mvfderiv_fun_smul mdifferentiableAt_const hz]
  simp only [mvfderiv_const,ContinuousLinearMap.zero_smulRight,add_zero,
    smul_apply,← smul_add,map_smul]
  simp only [z,Z,map_smul]
  rfl


end DifferentialGeometry.MetricUnitTangent
