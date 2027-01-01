module

public import Continuation.DiracCurvatureIntegral.ChartDensity
public import Continuation.DiracCurvatureIntegral.BochnerCoordinates
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm

/-! Intrinsic top-form integration equals integration of its metric volume coefficient. -/
public section
noncomputable section
open Bundle MeasureTheory Set
open scoped Manifold
namespace TauCeti
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem signed_coefficient_integrable
    (l : Manifold.OrientationLift I M (Fin (Module.finrank ℝ E)))
    {φ : RoughForm I M ℝ (Module.finrank ℝ E)} (hi : IntegrableTopForm φ) (α : M) :
    Integrable (φ.signedInChartAt (Module.finBasis ℝ E) α (fun x => l.signAt α x))
      (Module.finBasis ℝ E).addHaar := by
  apply (φ.integrable_signedInChartAt_iff_unsigned (Module.finBasis ℝ E) α
    (fun x => l.signAt α x) ?_ (Module.finBasis ℝ E).addHaar).mpr
      (((integrableTopForm_iff φ).mp hi).2.2 (Module.finBasis ℝ E) α)
  apply continuousOn_iff_continuous_domRestrict.mp
  simpa only [extChartAt_source] using l.continuousOn_signAt α

omit [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem metric_coefficient_on_chart
    (l : Manifold.OrientationLift I M (Fin (Module.finrank ℝ E)))
    (φ : RoughForm I M ℝ (Module.finrank ℝ E)) (f : M → ℝ)
    (hφ : ∀ x, let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
      (φ x).toAlternatingMap = f x • (l.orientationAt x).volumeForm)
    {α : M} {s : Set M} (hs : s ⊆ (extChartAt I α).source) :
    EqOn (fun y => chartVolumeDensity (I := I) α ((extChartAt I α).symm y) *
      f ((extChartAt I α).symm y))
      (fun y => (Orientation.signBasis l.modelOrientation (Module.finBasis ℝ E) : ℝ) *
        φ.signedInChartAt (Module.finBasis ℝ E) α (fun x => l.signAt α x) y)
      ((extChartAt I α) '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [(extChartAt I α).left_inv (hs hx)]
  exact (φ.signedInChartAt_eq_density_mul_of_eq_smul_volumeForm l
    (by simpa only [extChartAt_source] using hs hx) (f x) (hφ x)).symm

private theorem metric_coefficient_piece_integrable [LindelofSpace M]
    (l : Manifold.OrientationLift I M (Fin (Module.finrank ℝ E)))
    {φ : RoughForm I M ℝ (Module.finrank ℝ E)} (hi : IntegrableTopForm φ) (f : M → ℝ)
    (hφ : ∀ x, let _ : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
      (φ x).toAlternatingMap = f x • (l.orientationAt x).volumeForm)
    {α : M} {s : Set M} (hs : s ⊆ (extChartAt I α).source)
    (hm : IsChartMeasurable I s) : IntegrableOn f s (riemannianVolume I M) := by
  have hsm : MeasurableSet s := by
    simpa only [Set.preimage_id, Set.univ_inter] using
      hm.measurableSet_inter_preimage continuous_id.continuousOn MeasurableSet.univ α hs
  apply (integrableOn_riemannianVolume_iff_of_subset
    (by simpa only [extChartAt_source] using hs) hsm f).mpr
  simp only [smul_eq_mul]
  exact (integrableOn_congr_fun (metric_coefficient_on_chart l φ f hφ hs)
    (hm.image_extChartAt α hs)).mpr
      ((signed_coefficient_integrable l hi α).const_mul _).integrableOn

/-- An intrinsically integrable top form has an integrable coefficient relative to
the original Riemannian volume form on a compact manifold. -/
theorem IntegrableTopForm.integrable_of_eq_smul_volumeForm [CompactSpace M] {n : ℕ}
    {φ : RoughForm I M ℝ n} (hi : IntegrableTopForm φ)
    (o : Manifold.Orientation I M (Fin n)) (f : M → ℝ)
    (hφ : ∀ x, let _ : Fact (Module.finrank ℝ (TangentSpace I x) = n) :=
      ⟨(show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans
        (by simpa only [Fintype.card_fin] using o.card_eq.symm)⟩
      (φ x).toAlternatingMap = f x • (o.orientationAt x).volumeForm) :
    Integrable f (riemannianVolume I M) := by
  have hn : n = Module.finrank ℝ E := by simpa only [Fintype.card_fin] using o.card_eq
  subst n
  obtain ⟨l, rfl⟩ := o.exists_lift
  simp only [Manifold.Orientation.orientationAt_mk] at hφ
  obtain ⟨m, α, s, hm, hs, _, hcover, _⟩ :=
    exists_chart_partition_integralTopForm l (Module.finBasis ℝ E)
  have hf : ∀ i, IntegrableOn f (s i) (riemannianVolume I M) :=
    fun i => metric_coefficient_piece_integrable l hi f hφ (hs i) (hm i)
  have h := integrableOn_finite_iUnion.mpr hf
  rwa [hcover, integrableOn_univ] at h

/-- The established oriented top-form integral is the integral of its coefficient
against the original Riemannian volume measure. Integrability of that coefficient
is derived from the intrinsic form, not an extra hypothesis. -/
theorem integralTopForm_eq_integral_of_eq_smul_volumeForm [CompactSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n))
    (φ : RoughForm I M ℝ n) (hi : IntegrableTopForm φ) (f : M → ℝ)
    (hφ : ∀ x, let _ : Fact (Module.finrank ℝ (TangentSpace I x) = n) :=
      ⟨(show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans
        (by simpa only [Fintype.card_fin] using o.card_eq.symm)⟩
      (φ x).toAlternatingMap = f x • (o.orientationAt x).volumeForm) :
    integralTopForm o φ = ∫ x, f x ∂riemannianVolume I M := by
  have hn : n = Module.finrank ℝ E := by simpa only [Fintype.card_fin] using o.card_eq
  subst n
  have hf := hi.integrable_of_eq_smul_volumeForm o f hφ
  obtain ⟨l, rfl⟩ := o.exists_lift
  simp only [Manifold.Orientation.orientationAt_mk] at hφ
  obtain ⟨m, α, s, hm, hs, hdisj, hcover, hformula⟩ :=
    exists_chart_partition_integralTopForm l (Module.finBasis ℝ E)
  have hsm : ∀ i, MeasurableSet (s i) := by
    intro i
    simpa only [Set.preimage_id, Set.univ_inter] using
      (hm i).measurableSet_inter_preimage continuous_id.continuousOn MeasurableSet.univ
        (α i) (hs i)
  have hsum := integral_iUnion_fintype hsm hdisj (fun i => hf.integrableOn (s := s i))
  rw [hcover, setIntegral_univ] at hsum
  rw [hformula φ hi, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_riemannianVolume_of_subset
    (by simpa only [extChartAt_source] using hs i) (hsm i) f, ← integral_const_mul]
  apply setIntegral_congr_fun ((hm i).image_extChartAt (α i) (hs i))
  intro y hy
  exact (metric_coefficient_on_chart l φ f hφ (hs i) hy).symm

end TauCeti
