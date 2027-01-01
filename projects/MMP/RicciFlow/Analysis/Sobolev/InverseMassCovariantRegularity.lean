/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest
import RicciFlow.Geometry.Metric.Family.CovariantRegularity

/-! # Moving covariant regularity of the actual inverse-mass vector coefficient -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- The true moving Levi-Civita derivative retains joint smoothness for moving fields. -/
def movingCovariantFieldRegularityContract
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  ∀ U : ℝ → ∀ x : M, TangentSpace I x,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, U p.1 p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, (LeviCivita (g p.1)).toFun (U p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (D.regular ×ˢ (univ : Set M))

/-- Actual inverse-mass coefficients and their actual moving derivatives have proper-slab bounds. -/
def inverseMassCovariantRegularityContract (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval) : Prop :=
  ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ t x, (Γ t).val x = Pro.MovingMass.vecCoefficient (g t) q x (X.val x)) ∧
      (∀ t, tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
        tsupport (X.val : ∀ x, TangentSpace I x)) ∧
      (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, (Γ p.1).val p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M))) ∧
      (ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (LeviCivita (g p.1)).toFun (Γ p.1).val p.2⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
        (D.regular ×ˢ (univ : Set M))) ∧
      ∀ (J : Set ℝ), IsCompact J → J ⊆ D.regular →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x : M,
          (g t).inner x ((Γ t).val x) ((Γ t).val x) ≤ C ∧
          (MetricFiberData.hom (tangentMetricData (g t) x).metric
            (tangentMetricData (g t) x).metric).inner
            ((LeviCivita (g t)).toFun (Γ t).val x).toLinearMap
            ((LeviCivita (g t)).toFun (Γ t).val x).toLinearMap ≤ C

omit [SigmaCompactSpace M] in
private lemma moving_difference_smooth (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1,
        CovariantDerivative.difference (LeviCivita (g p.2)) (LeviCivita q) p.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply contMDiffOn_clm_section_of_apply
    (F₁ := E) (V₁ := TangentSpace I) (F₂ := E →L[ℝ] E)
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
  intro Y
  have hq := (metricFamilySmoothOn_stationary q D).leviCivita_section_jointContMDiffOn Y
  have hs := (hg.leviCivita_section_jointContMDiffOn Y).add_bundle
    ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hq)
  apply hs.congr
  intro p _
  congr 1
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ p.1)
    (Y.contMDiff.mdifferentiable (by simp) p.1)]
  simp only [neg_one_smul, sub_eq_add_neg]
  rfl

omit [SigmaCompactSpace M] in
/-- Joint smoothness of a field gives joint smoothness of its actual moving covariant derivative. -/
theorem moving_covariant_field_regularity
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : movingCovariantFieldRegularityContract g D := by
  intro U hU
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q := g 0
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        CovariantDerivative.difference (LeviCivita (g p.1)) (LeviCivita q) p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)))
      (D.regular ×ˢ (univ : Set M)) := (moving_difference_smooth q g hg).comp
    (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)
  have hdu := ContMDiffOn.clm_bundle_apply (𝕜 := ℝ) (F₁ := E) (F₂ := E →L[ℝ] E)
    (E₁ := TangentSpace I)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) hd hU
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2, (LeviCivita q).toFun (U p.1) p.2⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact (CovariantDerivative.ContMDiffCovariantDerivative.contMDiffAt_partial
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative q)
      (IP := 𝓘(ℝ, ℝ)) (m := ⊤)
      (hU.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))
      (by simp)).contMDiffWithinAt
  apply (hq.add_bundle hdu).congr
  intro p hp
  have hu := (hU.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)).comp p.2
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have hu' : MDiffAt (fun x => (⟨x, U p.1 x⟩ : TangentBundle I M)) p.2 :=
    hu.mdifferentiableAt (by simp)
  congr 1
  unfold CovariantDerivative.difference
  rw [IsCovariantDerivativeOn.difference_apply _ _ (mem_univ p.2) hu']
  abel

open private coefficientCore coefficient_support coefficient_joint_smooth
  coreDerivative_zero_off from RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest

/-- The original smooth metric family supplies the actual inverse-mass coefficient bounds. -/
theorem inverse_mass_covariant_regularity (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) : inverseMassCovariantRegularityContract q g D := by
  intro X
  let Γ := fun t => coefficientCore (g t) q X
  have hsupport (t : ℝ) : tsupport ((Γ t).val : ∀ x, TangentSpace I x) =
      tsupport (X.val : ∀ x, TangentSpace I x) := coefficient_support (g t) q X
  have hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (Γ p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := coefficient_joint_smooth q g hg X
  have hD := moving_covariant_field_regularity g D hg (fun t => (Γ t).val) hΓ
  refine ⟨Γ, fun _ _ => rfl, hsupport, hΓ, hD, ?_⟩
  intro J hJ hJD
  have hn : ContinuousOn
      (fun p : ℝ × M => (g p.1).inner p.2 ((Γ p.1).val p.2) ((Γ p.1).val p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    have hga := hΓ.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp)
    have hm := hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1) (x := p.2)
    have ht := ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
      hm hga hga
    exact ((continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp
      ht.continuousAt).continuousWithinAt
  have hDs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => (⟨p.1, (LeviCivita (g p.2)).toFun (Γ p.2).val p.1⟩ :
        TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      ((univ : Set M) ×ˢ D.regular) :=
    hD.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)
  have hnD : ContinuousOn
      (fun p : ℝ × M => (MetricFiberData.hom (tangentMetricData (g p.1) p.2).metric
        (tangentMetricData (g p.1) p.2).metric).inner
        ((LeviCivita (g p.1)).toFun (Γ p.1).val p.2).toLinearMap
        ((LeviCivita (g p.1)).toFun (Γ p.1).val p.2).toLinearMap)
      (D.regular ×ˢ (univ : Set M)) :=
    ((hg.homPair_jointContMDiffOn _ _ hDs hDs).comp
      (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)).continuousOn
  have hK := compactlySupportedSmoothTangentSections_support X
  obtain ⟨B₀, hB₀⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (hn.mono (prod_mono hJD (subset_univ _)))
  obtain ⟨B₁, hB₁⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (hnD.mono (prod_mono hJD (subset_univ _)))
  let C := max 0 (max B₀ B₁)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport (X.val : ∀ y, TangentSpace I y)
  · constructor
    · exact (le_abs_self _).trans ((hB₀ (t, x) ⟨ht, hx⟩).trans
        ((le_max_left B₀ B₁).trans (le_max_right _ _)))
    · exact (le_abs_self _).trans ((hB₁ (t, x) ⟨ht, hx⟩).trans
        ((le_max_right B₀ B₁).trans (le_max_right _ _)))
  · have hx' : x ∉ tsupport ((Γ t).val : ∀ y, TangentSpace I y) := by
      rwa [hsupport t]
    have hz : (Γ t).val x = 0 := image_eq_zero_of_notMem_tsupport hx'
    have hdz := coreDerivative_zero_off (g t) (Γ t) (hsupport t).subset hx
    simpa [hz, hdz] using And.intro hC hC

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
