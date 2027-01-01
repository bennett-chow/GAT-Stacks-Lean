import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OriginalProfile

/-! # Original minimizing radial segments and their sharp mass comparison -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A common measurable contraction through fraction a of the full smooth radial segments.
Both endpoint distances are exact. -/
theorem exists_original_minimizing_contraction (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let d := fun p z => (riemannianEDistOf g p z).toReal
    let B := riemannianBallOf g o
    let μ := riemannianVolumeMeasure I M g
    ∃ P : M → M, (∀ x, d o (P x) = a * d o x ∧ d (P x) x = (1 - a) * d o x) ∧
      AEMeasurable P μ ∧ ∀ R (e : M → ℝ≥0∞), Measurable e →
        (∫⁻ x in B R, e (P x) ∂μ) ≤ ENNReal.ofReal (a⁻¹ ^ Module.finrank ℝ E *
          Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ∫⁻ z in B (a * R), e z ∂μ := by
  intro d B μ
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z u v; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  have he : IsMetricNorm g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hd (x z : M) : d x z = dist x z := by
    change (riemannianEDistOf g x z).toReal = _
    rw [riemannianEDistOf_eq_riemannianEDist g he, ← IsRiemannianManifold.out (I := I),
      edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  let P := fun x => minJoin g he o x a
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    rw [hd, hd, hd]
    have h₀ := dist_center_minJoin_eq g he o x ⟨ha.le, ha₁⟩
    have h₁ := (lipschitzWith_minJoin g he o x).dist_le_mul a 1
    simp only [minJoin_one, coe_nndist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha₁),
      neg_sub] at h₁
    exact ⟨h₀, by dsimp [P]; linarith [dist_triangle o (minJoin g he o x a) x]⟩
  · obtain ⟨Φ, hΦ, heq⟩ := exists_measurable_radial_minJoin g he o
    exact (hΦ.comp (measurable_id.prodMk (measurable_const (a := a)))).aemeasurable.congr
      (heq.mono fun _ hx => hx a)
  · intro R e he'
    exact lintegral_minJoin_fraction_le g he hn o hq ha ha₁ (ricciBoundedBelowOn_of_global hRic)
      e he'

end DifferentialGeometry
