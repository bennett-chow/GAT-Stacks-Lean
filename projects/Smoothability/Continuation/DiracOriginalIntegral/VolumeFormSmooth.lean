import Continuation.DiracOriginalIntegral.OrientationLaws
import Continuation.DiracOriginalIntegral.FormComparison
import Continuation.DeterminantOrientation.Donor.MetricVolumeFiber
import Continuation.DiracCurvatureIntegral.GramVolume
import Continuation.DiracCurvatureIntegral.SignBasis
import Continuation.DiracCurvatureSmooth.TopFormRegularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! Smoothness of the original oriented metric volume form, including degree zero. -/
noncomputable section
open Bundle Filter Set Module DifferentialGeometry Riemannian.Tensor
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original continuous metric-volume form has exactly the original orientation's
alternating volume form for the same metric. -/
theorem metricVolumeFormAt_toAlternatingMap {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let _ : Fact (finrank ℝ (TangentSpace I x) = n) :=
      ⟨(show finrank ℝ (TangentSpace I x) = finrank ℝ E from rfl).trans o.dimension_eq⟩
    (metricVolumeFormAt g o x).toAlternatingMap = (o.orientation x).volumeForm := by
  have hn := o.dimension_eq
  subst n
  rfl

private theorem volume_basisAt (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (finrank ℝ E)) {a x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricVolumeFormAt g o x
      ((trivializationAt E (TangentSpace I) a).basisAt (finBasis ℝ E) hx) =
      (Orientation.signBasis (o.inChart a x hx) (finBasis ℝ E) : ℝ) *
        TauCeti.chartVolumeDensity (I := I) a x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  let e := trivializationAt E (TangentSpace I) a
  let b := e.basisAt (finBasis ℝ E) hx
  have hb : b.map (e.linearEquivAt ℝ x hx) = finBasis ℝ E := by
    ext i
    simp only [b, Trivialization.basisAt, Basis.map_apply]
    exact (e.linearEquivAt ℝ x hx).apply_symm_apply _
  have hs := Orientation.signBasis_map (o.orientation x) b (e.linearEquivAt ℝ x hx)
  rw [hb] at hs
  have hgram : chartGramMatrix (I := I) a x = Matrix.gram ℝ b := by
    ext i j
    simp only [chartGramMatrix_apply,
      chartLocalFrame_apply_of_mem_chart_source a
        (show x ∈ (chartAt H a).source by
          simpa only [TangentBundle.trivializationAt_baseSet] using hx),
      Matrix.gram_apply]
    rfl
  change (metricVolumeFormAt g o x).toAlternatingMap b = _
  rw [metricVolumeFormAt_toAlternatingMap,
    Orientation.volumeForm_apply_basis_eq_signBasis_mul_sqrt_det_gram,
    ← hs, TauCeti.chartVolumeDensity_def, hgram]
  rfl

/-- Smoothness of the original metric-volume values as a section of the original
alternating bundle. The statement includes dimension zero and either orientation. -/
theorem metricVolumeFormAt_contMDiff {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x (metricVolumeFormAt g o x)) := by
  have hn := o.dimension_eq
  subst n
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  apply (TauCeti.contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply (ContinuousAlternatingMap.contMDiffAt_iff_apply_basis (finBasis ℝ E)).mpr
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨U, hU, hxU, hUt, ho⟩ := o.locally_constant x x hx
  have hd := (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := ∞) x).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  have hs : ContMDiffAt I 𝓘(ℝ) ∞ (fun y =>
      (Orientation.signBasis (o.inChart x x hx) (finBasis ℝ E) : ℝ) *
        TauCeti.chartVolumeDensity (I := I) x y) x := contMDiffAt_const.mul hd
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with y hy
  change ContinuousAlternatingMap.inCoordinates (𝕜 := ℝ)
    (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) E ℝ x y x y
    (metricVolumeFormAt g o y) (finBasis ℝ E) = _
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [Bundle.Trivial.eq_trivialization M ℝ
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x),
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  have heval : (fun i => e.symmL ℝ y (finBasis ℝ E i)) =
      e.basisAt (finBasis ℝ E) (hUt hy) := by
    funext i
    rw [Trivialization.basisAt, Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply, ← e.symmL_apply (R := ℝ) (hUt hy)]
  change metricVolumeFormAt g o y (fun i => e.symmL ℝ y (finBasis ℝ E i)) = _
  rw [heval, volume_basisAt]
  have horient : o.inChart x y (hUt hy) = o.inChart x x hx := ho y hy
  rw [horient]

/-- The original smooth metric volume form, with its exact pointwise values.
The receiving smoothness proof also covers dimension zero. -/
def metricVolumeForm {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) : DifferentialForm I M n :=
  ⟨metricVolumeFormAt g o, metricVolumeFormAt_contMDiff g o⟩

@[simp]
theorem metricVolumeForm_apply {n : ℕ} (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (x : M) :
    metricVolumeForm g o x = metricVolumeFormAt g o x := rfl

/-- Every oriented positive-dimensional tangent space has a positively oriented
basis orthonormal for the specified metric. -/
theorem exists_pos_metricOrthonormalBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) (hn : 0 < n) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      b.orientation = o.orientation x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hdim : finrank ℝ (TangentSpace I x) = n := o.dimension_eq
  let b := (o.orientation x).finOrthonormalBasis hn hdim
  refine ⟨b.toBasis, ?_, (o.orientation x).finOrthonormalBasis_orientation hn hdim⟩
  intro i j
  change inner ℝ (b i) (b j) = _
  exact b.inner_eq_ite i j


end IndexTheory
