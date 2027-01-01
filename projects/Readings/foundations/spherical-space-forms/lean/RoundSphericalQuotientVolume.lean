/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import FiniteCoverVolume
import RoundSphereThreeVolume
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetric
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import DifferentialGeometry.Topology.Manifold.Diffeomorph.Preimage

/-! # Riemannian volume on a finite round quotient

A smooth local section of the sphere projection selects one open sheet.
The finite orthogonal action translates this sheet to all other sheets,
and the metric descent identity makes each restriction isometric. The argument
applies to the projection and descended metric in `RoundSphereQuotient`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Metric Module Set Function TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

private local instance (D : RoundSphereQuotient E n) : MeasurableSpace D.Q := borel D.Q
private local instance (D : RoundSphereQuotient E n) : BorelSpace D.Q := ⟨rfl⟩

private local instance : MeasurableSpace (sphere (0 : E) 1) := borel _
private local instance : BorelSpace (sphere (0 : E) 1) := ⟨rfl⟩

private def sheet (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ) :
    Opens (sphere (0 : E) 1) :=
  ⟨(sphereDiffeo (n := n) (D.ρ γ)) ⁻¹' (D.sectionAt x).sphereNeighborhood,
    (D.sectionAt x).sphereNeighborhood.isOpen.preimage (sphereDiffeo _).continuous⟩

private def sheetDiffeo (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ) :
    sheet D x γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ (D.sectionAt x).baseNeighborhood :=
  (DifferentialGeometry.Manifold.Diffeomorph.preimage
    (sphereDiffeo (n := n) (D.ρ γ)) (D.sectionAt x).sphereNeighborhood).trans
    (D.sectionAt x).localSection.symm

private theorem proj_on_section_range (D : RoundSphereQuotient E n) (x : D.Q)
    (z : (D.sectionAt x).sphereNeighborhood) :
    ((D.sectionAt x).localSection.symm z : D.Q) = D.proj z := by
  have h := (D.sectionAt x).proj_localSection ((D.sectionAt x).localSection.symm z)
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

private theorem sheetDiffeo_apply (D : RoundSphereQuotient E n) (x : D.Q) (γ : D.Γ)
    (z : sheet D x γ) : (sheetDiffeo D x γ z : D.Q) = D.proj z :=
  (proj_on_section_range D x _).trans (D.proj_smul γ z)

private theorem preimage_eq_union_sheets (D : RoundSphereQuotient E n) (x : D.Q) :
    D.proj ⁻¹' ((D.sectionAt x).baseNeighborhood : Set D.Q) =
      ⋃ γ : D.Γ, (sheet D x γ : Set (sphere (0 : E) 1)) := by
  ext z
  constructor
  · intro hz
    let y := (D.sectionAt x).localSection ⟨D.proj z, hz⟩
    obtain ⟨γ, he⟩ := D.proj_eq_imp z y ((D.sectionAt x).proj_localSection ⟨D.proj z, hz⟩).symm
    refine mem_iUnion.mpr ⟨γ, ?_⟩
    change sphereDiffeo (D.ρ γ) z ∈ (D.sectionAt x).sphereNeighborhood
    rw [he]
    exact y.prop
  · intro hz
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hz
    change D.proj z ∈ (D.sectionAt x).baseNeighborhood
    rw [← sheetDiffeo_apply D x γ ⟨z, hγ⟩]
    exact (sheetDiffeo D x γ ⟨z, hγ⟩).prop

private theorem disjoint_sheets (D : RoundSphereQuotient E n) (x : D.Q) :
    Pairwise fun γ δ : D.Γ =>
      Disjoint (sheet D x γ : Set (sphere (0 : E) 1)) (sheet D x δ) := by
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro z hzγ hzδ
  let y : (D.sectionAt x).sphereNeighborhood := ⟨γ • z, hzγ⟩
  let w : (D.sectionAt x).sphereNeighborhood := ⟨δ • z, hzδ⟩
  have h : (D.sectionAt x).localSection.symm y = (D.sectionAt x).localSection.symm w := by
    apply Subtype.ext
    rw [proj_on_section_range, proj_on_section_range]
    exact (D.proj_smul γ z).trans (D.proj_smul δ z).symm
  have heq : γ • z = δ • z := congrArg Subtype.val ((D.sectionAt x).localSection.symm.injective h)
  have hfix : (δ⁻¹ * γ) • z = z := by rw [mul_smul, heq, inv_smul_smul]
  exact hne (inv_mul_eq_one.mp (D.action_free _ z hfix)).symm

private theorem metric_on_sheet (D : RoundSphereQuotient E n)
    (V : Opens (sphere (0 : E) 1)) (U : Opens D.Q) (e : V ≃ₘ⟮𝓡 n, 𝓡 n⟯ U)
    (he : ∀ z : V, (e z : D.Q) = D.proj z) :
    (roundMetric (E := E) (n := n)).restrictOpen V =
      Diffeomorph.pullbackMetric (D.gQuot.restrictOpen U) e := by
  have hfun : (Subtype.val : U → D.Q) ∘ e = D.proj ∘ (Subtype.val : V → sphere (0 : E) 1) :=
    funext he
  have hd (z : V) : mfderiv (𝓡 n) (𝓡 n) e z = mfderiv (𝓡 n) (𝓡 n) D.proj z.val := by
    have hc : mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : U → D.Q) ∘ e) z =
        mfderiv (𝓡 n) (𝓡 n) (D.proj ∘ (Subtype.val : V → sphere (0 : E) 1)) z := by
      rw [hfun]
    rw [mfderiv_comp z (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
      (e.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val,
      mfderiv_comp z (D.proj_smooth.mdifferentiableAt (by decide))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)),
      mfderiv_subtype_val] at hc
    exact hc
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [Diffeomorph.pullbackMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner, hd, he]
  exact (D.gQuot_inner_proj z.val v w).symm

/-- The projection from the unit sphere pushes Riemannian volume forward to
the volume of its descended round metric times the order of its free action. -/
theorem map_riemannianVolumeMeasure_proj (D : RoundSphereQuotient E n) :
    Measure.map D.proj (riemannianVolumeMeasure (𝓡 n) _ (roundMetric (E := E) (n := n))) =
      (Nat.card D.Γ : ℝ≥0∞) • riemannianVolumeMeasure (𝓡 n) D.Q D.gQuot := by
  classical
  let W (x : D.Q) := (D.sectionAt x).baseNeighborhood
  have hcover : (univ : Set D.Q) ⊆ ⋃ x : D.Q, (W x : Set D.Q) :=
    fun x _ => mem_iUnion.mpr ⟨x, (D.sectionAt x).mem_baseNeighborhood⟩
  have hcompact : IsCompact (univ : Set D.Q) := by
    rw [← D.proj_surjective.range_eq]
    exact isCompact_range D.proj_smooth.continuous
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover _ (fun x => (W x).isOpen) hcover
  let labels := (Finite.equivFin D.Γ).symm
  refine RicciFlow.FiniteCoverVolume.pushforward_volume_of_finite_cover (Nat.card D.Γ)
    D.gQuot (roundMetric (E := E) (n := n)) D.proj D.proj_smooth.continuous
    (fun j : t => W j.val) ?_ (fun j k => sheet D j.val (labels k)) ?_ ?_
    (fun j k => sheetDiffeo D j.val (labels k)) (fun j k => sheetDiffeo_apply D j.val (labels k))
    (fun j k => metric_on_sheet D _ _ _ (sheetDiffeo_apply D j.val (labels k)))
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hyt, hz⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hz⟩
  · intro j
    rw [preimage_eq_union_sheets D j.val]
    exact (labels.surjective.iUnion_comp fun γ => (sheet D j.val γ : Set (sphere (0 : E) 1))).symm
  · intro j k l hkl
    exact disjoint_sheets D j.val (fun h => hkl (labels.injective h))
-- End of map_riemannianVolumeMeasure_proj

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The real volume of the actual descended metric on a spherical three-manifold. -/
theorem real_volume_unit_three (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) :
    (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ = 2 * Real.pi ^ 2 / Nat.card D.Γ := by
  have h := congrArg (fun μ : Measure D.Q => μ univ) D.map_riemannianVolumeMeasure_proj
  rw [Measure.map_apply D.proj_smooth.continuous.measurable MeasurableSet.univ,
    preimage_univ, RoundSphereThree.riemannianVolumeMeasure_roundMetric_univ,
    Measure.smul_apply, smul_eq_mul] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [Measure.real_def, eq_div_iff (by exact_mod_cast Nat.card_pos.ne')]
  rw [mul_comm]
  exact hreal.symm
-- End of real_volume_unit_three

/-- For a covering sphere of radius a, the quotient volume is the unit
three-sphere volume times a cubed divided by the order of the deck group. -/
theorem real_volume_radius_three (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3)
    {a : ℝ} (ha : 0 < a) :
    (riemannianVolumeMeasure (𝓡 3) D.Q (scaleMetric (a ^ 2) (sq_pos_of_pos ha) D.gQuot)).real
      univ = 2 * Real.pi ^ 2 * a ^ 3 / Nat.card D.Γ := by
  have h := D.real_volume_unit_three
  rw [Measure.real_def] at h ⊢
  rw [volume_scale_apply, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_sq ha.le, h]
  ring
-- End of real_volume_radius_three

end DifferentialGeometry.Geometry.RoundSphereQuotient

namespace DifferentialGeometry.Geometry

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

open DifferentialGeometry.Topology
private abbrev R4 := EuclideanSpace ℝ (Fin 4)

private theorem card_antipodal : Nat.card (↥SphericalSpaceFormGroup.antipodal.group) = 2 := by
  let A : R4 ≃ₗᵢ[ℝ] R4 := LinearIsometryEquiv.neg ℝ
  have hne : (1 : R4 ≃ₗᵢ[ℝ] R4) ≠ A := by
    intro he
    have hc := congrArg (fun e : R4 ≃ₗᵢ[ℝ] R4 => (e (EuclideanSpace.single 0 1)) 0) he
    norm_num [A, LinearIsometryEquiv.coe_neg] at hc
  have hset : (SphericalSpaceFormGroup.antipodal.group : Set (R4 ≃ₗᵢ[ℝ] R4)) = {1, A} := by
    ext x
    rfl
  change Nat.card (↑(SphericalSpaceFormGroup.antipodal.group : Set (R4 ≃ₗᵢ[ℝ] R4))) = 2
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

/-- The standard round metric descended under the antipodal action has volume π². -/
theorem real_volume_antipodal_three :
    let D := roundSphereQuotientOfSphericalSpaceFormGroup SphericalSpaceFormGroup.antipodal
    (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ = Real.pi ^ 2 := by
  let D := roundSphereQuotientOfSphericalSpaceFormGroup SphericalSpaceFormGroup.antipodal
  have h := D.real_volume_unit_three
  have hd : Nat.card D.Γ = 2 := card_antipodal
  rw [hd] at h
  exact h.trans (by push_cast; ring)
-- End of real_volume_antipodal_three

section ConstantCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In a closed connected three-manifold of constant positive sectional curvature,
the metric and the actual fundamental group determine its total volume. -/
theorem real_volume_of_constant_positive_sectional_curvature
    (hdim : finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 < K)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = K) :
    (riemannianVolumeMeasure I M g).real univ =
      2 * Real.pi ^ 2 / ((Real.sqrt K) ^ 3 * Nat.card (FundamentalGroup M p)) := by
  have hcurv (x : M) (v w : TangentSpace I x) :
      Curvature.metricRm04StandardAt g x v w w v =
        K * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
    by_cases hlin : LinearIndependent ℝ ![v, w]
    · have hp := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hlin
      have h := hsec x v w hlin
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at h
      rw [Riemannian.sectionalCurvatureDenominator_def] at hp
      simpa only [pow_two] using (div_eq_iff hp.ne').mp h
    · have hn : ¬ 0 < Riemannian.sectionalCurvatureDenominator g x v w :=
        fun hp => hlin (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
          g x v w hp)
      have hz := le_antisymm (not_lt.mp hn)
        (Riemannian.sectionalCurvatureDenominator_nonneg g x v w)
      rw [Riemannian.sectionalCurvatureDenominator_def, pow_two] at hz
      rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hlin, hz, mul_zero]
  obtain ⟨D, e, hiso⟩ :=
    PDE.RicciFlow.Perelman.KappaSolutions.exists_roundSphereQuotient_metric
      (inferInstance : CompactSpace M) (inferInstance : ConnectedSpace M)
      inferInstance hdim g K hK hcurv
  have hmetric : Diffeomorph.pullbackMetricCross D.gQuot e = scaleMetric K hK g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner]
    exact hiso x v w
  have hvolume : (riemannianVolumeMeasure I M (scaleMetric K hK g)).real univ =
      (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ := by
    rw [← hmetric, riemannianVolumeMeasure_pullback_cross, Measure.real_def, Measure.real_def,
      Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
  let f := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomeomorph.toHomotopyEquiv p (e p) rfl
  have hc : Nat.card D.Γ = Nat.card (FundamentalGroup M p) :=
    Nat.card_congr
      ((D.fundamentalGroupEquivDeckGroup (e p) (by decide)).toEquiv.trans f.symm.toEquiv)
  rw [D.real_volume_unit_three, hc, Measure.real_def, volume_scale_apply, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hvolume
  rw [mul_comm _ (Nat.card (FundamentalGroup M p) : ℝ), ← div_div]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact hvolume
-- End of real_volume_of_constant_positive_sectional_curvature

end ConstantCurvature

end DifferentialGeometry.Geometry
