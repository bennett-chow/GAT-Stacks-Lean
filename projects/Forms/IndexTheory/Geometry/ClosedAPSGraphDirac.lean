import IndexTheory.Geometry.CompactAPSEnergy
import IndexTheory.Geometry.CompactCollarInteriorTests
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.KernelWeakInitial
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# First-order weak solutions from the closed APS graph

The smooth APS energy identity gives a nonnegative quadratic expression in the
graph coordinates. Its closed inequality passes to the graph closure; at a zero
second coordinate its discriminant forces every interior Dirac test to vanish.
-/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM

private local instance : IsFiniteMeasure μK := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

private def integratedPairing : Sections →L[ℝ] Sections →L[ℝ] ℝ := by
  letI : NormedAddCommGroup (Whitney.FormFibre4 W.n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : SeminormedAddGroup (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup
  let P : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n →L[ℝ] ℝ :=
    fun x => augPair W g x
  have hP : Continuous P := (continuous_augPair W g).comp continuous_subtype_val
  have hi (u v : Sections) : Integrable (fun x => P x (u x) (v x)) μK :=
    KernelBCF.integrable_pair μK hP v.continuous u
  have hb : ∃ C : ℝ, ∀ x : K, ‖P x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := ℝ) (f := fun x : K => ‖P x‖) hP.norm.continuousOn
    exact ⟨C, fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (P x))] using hC x (mem_univ x)⟩
  let C := hb.choose
  have hC := hb.choose_spec
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun u v : Sections => ∫ x, P x (u x) (v x) ∂μK) ?_ ?_ ?_ ?_)
    (max C 0 * (μK).real univ) ?_
  · intro u₁ u₂ v
    rw [← integral_add (hi u₁ v) (hi u₂ v)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, _root_.add_apply])
  · intro r u v
    rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [BoundedContinuousFunction.coe_smul, map_smul, smul_apply])
  · intro u v₁ v₂
    rw [← integral_add (hi u v₁) (hi u v₂)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, map_add])
  · intro r u v
    rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [BoundedContinuousFunction.coe_smul, map_smul])
  · intro u v
    refine (norm_integral_le_of_norm_le_const (C := max C 0 * ‖u‖ * ‖v‖)
      (Eventually.of_forall fun x => ?_)).trans (le_of_eq (by ring))
    calc ‖P x (u x) (v x)‖ ≤ ‖P x (u x)‖ * ‖v x‖ := (P x (u x)).le_opNorm _
      _ ≤ (‖P x‖ * ‖u x‖) * ‖v x‖ := by gcongr; exact (P x).le_opNorm _
      _ ≤ max C 0 * ‖u‖ * ‖v‖ := by
        gcongr
        · exact (hC x).trans (le_max_left _ _)
        · exact u.norm_coe_le_norm x
        · exact v.norm_coe_le_norm x

private theorem integratedPairing_apply (u v : Sections) :
    integratedPairing W K g u v = ∫ x : K, augPair W g x (u x) (v x) ∂μK := rfl

private theorem integratedPairing_symm (u v : Sections) :
    integratedPairing W K g u v = integratedPairing W K g v u := by
  rw [integratedPairing_apply, integratedPairing_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => augPair_symm W g x (u x) (v x))

private theorem integratedPairing_nonneg (u : Sections) :
    0 ≤ integratedPairing W K g u u := by
  rw [integratedPairing_apply]
  apply integral_nonneg
  intro x
  change 0 ≤ augPair W g x (u x) (u x)
  by_cases hx : u x = 0
  · simp only [hx, map_zero, le_refl]
  · exact (augPair_pos W g x hx).le

private theorem integratedPairing_restriction (Φ Ψ : FormsM) :
    integratedPairing W K g (W.formRestriction4 K Φ) (W.formRestriction4 K Ψ) =
      ∫ x in K, tupleInnerAt g x Φ Ψ ∂μM := by
  rw [integratedPairing_apply]
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [← integral_subtype_comap hK.isClosed.measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change augPair W g x (formVec4 W Φ x) (formVec4 W Ψ x) = tupleInnerAt g x Φ Ψ
    rw [augPair_formVec4, fibrePair4_formVec4])

private theorem pairing_zero_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (S : Set (E × E)) (ψ dψ u : E)
    (hbase : ∀ p ∈ S, ∀ r : ℝ, 0 ≤ B p.1 p.2 - 2 * r * B p.1 dψ + r ^ 2 * B ψ ψ)
    (hu : (u, 0) ∈ closure S) : B u dψ = 0 := by
  have hquad (r : ℝ) : 0 ≤ B u 0 - 2 * r * B u dψ + r ^ 2 * B ψ ψ := by
    let Q : E × E → ℝ := fun p => B p.1 p.2 - 2 * r * B p.1 dψ + r ^ 2 * B ψ ψ
    have hQ : Continuous Q := by
      exact ((B.continuous.comp continuous_fst).clm_apply continuous_snd).sub
        (continuous_const.mul ((B.continuous.comp continuous_fst).clm_apply continuous_const)) |>.add
          continuous_const
    have hclosed : IsClosed {p : E × E | 0 ≤ Q p} := isClosed_le continuous_const hQ
    have hsub : S ⊆ {p | 0 ≤ Q p} := fun p hp => hbase p hp r
    exact (closure_minimal hsub hclosed) hu
  have hd : discrim (B ψ ψ) (-2 * B u dψ) 0 ≤ 0 := discrim_le_zero fun r => by
    have hr := hquad r
    simp only [map_zero] at hr
    nlinarith
  unfold discrim at hd
  nlinarith [sq_nonneg (B u dψ)]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {U : Set (Y × ℝ)} (hU : IsOpen U)
  (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1)

include hε hsrc hside hfr hχ hc hχV hU hboundary hχU in
private theorem core_quadratic_nonneg (Λ : Set ℝ) (Φ : FormsM)
    (hchir : Φ ∈ (signatureComplex4 g o).plus ∨ Φ ∈ (signatureComplex4 g o).minus)
    (hAPS : Φ ∈ apsSquaredDomain h oY c χ hχ Λ)
    (Ψ : FormsM) {F : Set M} (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hFboundary : ∀ y, c (y, 0) ∉ F) (r : ℝ) :
    0 ≤ integratedPairing W K g (W.formRestriction4 K Φ)
        (W.formRestriction4 K ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac Φ))) -
      2 * r * integratedPairing W K g (W.formRestriction4 K Φ)
        (W.formRestriction4 K ((signatureComplex4 g o).dirac Ψ)) +
      r ^ 2 * integratedPairing W K g (W.formRestriction4 K Ψ) (W.formRestriction4 K Ψ) := by
  let D := (signatureComplex4 g o).dirac
  let B := integratedPairing W K g
  let f := W.formRestriction4 K Φ
  let d := W.formRestriction4 K (D Φ)
  let v := W.formRestriction4 K (D (D Φ))
  let ψ := W.formRestriction4 K Ψ
  let dψ := W.formRestriction4 K (D Ψ)
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hχ1 (y : Y) : χ (y, 0) = 1 := hχU _ (hboundary y)
  have he : B d d = B f v := by
    dsimp [B, d, f, v, D]
    rw [integratedPairing_restriction, integratedPairing_restriction]
    exact setIntegral_dirac_energy_of_apsSquaredDomain h oY g o c χ hχ hK hε hsrc hside hfr
      hc hχV hU hboundary hχU Λ Φ hchir hAPS
  have hg : B d ψ = B f dψ := by
    dsimp [B, d, ψ, f, dψ, D]
    rw [integratedPairing_restriction, integratedPairing_restriction]
    exact setIntegral_dirac_symmetric_of_support hK g o h oY c hε hsrc hside hfr
      χ hχ hχ1 hc hχV Φ Ψ hΨ hFboundary
  have hp := integratedPairing_nonneg W K g (d - r • ψ)
  change 0 ≤ B (d - r • ψ) (d - r • ψ) at hp
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hp
  have hs : B ψ d = B d ψ := integratedPairing_symm W K g ψ d
  change 0 ≤ B f v - 2 * r * B f dψ + r ^ 2 * B ψ ψ
  rw [hs, hg, he] at hp
  nlinarith

include hε hsrc hside hfr hχ hc hχV hU hboundary hχU in
private theorem pairing_dirac_eq_zero_of_coreClosure (A : Submodule ℝ FormsM) (Λ : Set ℝ)
    (hchir : ∀ Φ ∈ A, Φ ∈ (signatureComplex4 g o).plus ∨ Φ ∈ (signatureComplex4 g o).minus)
    (hAPS : A ≤ apsSquaredDomain h oY c χ hχ Λ) (u : Sections)
    (hu : (u, 0) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (Ψ : FormsM) {F : Set M} (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hFboundary : ∀ y, c (y, 0) ∉ F) :
    integratedPairing W K g u (W.formRestriction4 K ((signatureComplex4 g o).dirac Ψ)) = 0 := by
  apply pairing_zero_of_mem_closure (integratedPairing W K g)
    (↑(A.map (squaredSignatureGraph W K g o)) : Set (Sections × Sections))
    (W.formRestriction4 K Ψ) (W.formRestriction4 K ((signatureComplex4 g o).dirac Ψ)) u ?_ hu
  rintro _ ⟨Φ, hΦ, rfl⟩ r
  exact core_quadratic_nonneg W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hU hboundary hχU
    Λ Φ (hchir Φ hΦ) (hAPS hΦ) Ψ hΨ hFboundary r

include hε hsrc hside hfr hχ hc hχV hU hboundary hχU in
/-- A zero second component of the closed positive APS graph annihilates every smooth
interior first-order Dirac test. The domain, metric and boundary conditions are unchanged. -/
theorem integral_fibrePair_dirac_eq_zero_of_mem_apsPlusCoreClosure
    (u : Sections) (hu : (u, 0) ∈ (apsPlusCore W K g o h oY c χ hχ).topologicalClosure)
    (Ψ : FormsM) {F : Set M} (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hFboundary : ∀ y, c (y, 0) ∉ F) :
    (∫ x : K, fibrePair4 W g ((signatureComplex4 g o).dirac Ψ) x (u x) ∂μK) = 0 := by
  have hz := pairing_dirac_eq_zero_of_coreClosure W K g o h oY c hε hsrc hside hfr
    χ hχ hc hχV hU hboundary hχU
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)) (Ici 0)
    (fun _ hΦ => Or.inl hΦ.1) inf_le_right u hu Ψ hΨ hFboundary
  rw [integratedPairing_apply] at hz
  convert hz using 1
  exact integral_congr_ae (Eventually.of_forall fun x => (augPair_formVec4 W g x (u x) _).symm)

include hε hsrc hside hfr hχ hc hχV hU hboundary hχU in
/-- The closed negative APS graph, with the adjoint zero-mode cutoff, gives the same
first-order interior weak equation at zero second coordinate. -/
theorem integral_fibrePair_dirac_eq_zero_of_mem_apsMinusCoreClosure
    (u : Sections) (hu : (u, 0) ∈ (apsMinusCore W K g o h oY c χ hχ).topologicalClosure)
    (Ψ : FormsM) {F : Set M} (hΨ : TupleVanishesOn Ψ Fᶜ)
    (hFboundary : ∀ y, c (y, 0) ∉ F) :
    (∫ x : K, fibrePair4 W g ((signatureComplex4 g o).dirac Ψ) x (u x) ∂μK) = 0 := by
  have hz := pairing_dirac_eq_zero_of_coreClosure W K g o h oY c hε hsrc hside hfr
    χ hχ hc hχV hU hboundary hχU
    ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)) (Iio 0)
    (fun _ hΦ => Or.inr hΦ.1) inf_le_right u hu Ψ hΨ hFboundary
  rw [integratedPairing_apply] at hz
  convert hz using 1
  exact integral_congr_ae (Eventually.of_forall fun x => (augPair_formVec4 W g x (u x) _).symm)

end IndexTheory.Collar
