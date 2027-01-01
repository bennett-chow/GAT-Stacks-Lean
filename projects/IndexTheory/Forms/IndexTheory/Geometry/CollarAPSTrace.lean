import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.CollarPlusPairing
import IndexTheory.Analysis.KernelOperatorBCF

/-!
# Continuous boundary-mode functionals on Whitney sections

Boundary values of continuous sections have well-defined mode pairings, continuous in the
supremum norm. These functionals transfer the APS boundary-value condition through uniform limits.
-/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction Manifold ContDiff

namespace IndexTheory
namespace Collar

section BoundaryIntegral
variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrating continuous fibre covectors along a continuous map defines a bounded functional
on sections equipped with the supremum norm. -/
private def boundaryIntegral (μ : Measure Y) [IsFiniteMeasure μ]
    (b : C(Y, X)) (a : C(Y, V →L[ℝ] ℝ)) : (X →ᵇ V) →L[ℝ] ℝ :=
  let A := BoundedContinuousFunction.mkOfCompact a
  let L : (X →ᵇ V) →ₗ[ℝ] ℝ := {
    toFun u := ∫ y, a y (u (b y)) ∂μ
    map_add' u v := by
      simp only [BoundedContinuousFunction.add_apply, map_add]
      exact integral_add
        (KernelBCF.integrable_of_continuous' μ (a.continuous.clm_apply (u.continuous.comp b.continuous)))
        (KernelBCF.integrable_of_continuous' μ (a.continuous.clm_apply (v.continuous.comp b.continuous)))
    map_smul' r u := by
      simp only [BoundedContinuousFunction.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
      exact integral_const_mul r _ }
  L.mkContinuous (μ.real univ * ‖A‖) fun u => by
    refine (norm_integral_le_of_norm_le_const (C := ‖A‖ * ‖u‖)
      (Eventually.of_forall fun y => ?_)).trans (le_of_eq (by ring))
    exact ((a y).le_opNorm _).trans
      (mul_le_mul (A.norm_coe_le_norm y) (u.norm_coe_le_norm (b y)) (norm_nonneg (u (b y))) (norm_nonneg A))


end BoundaryIntegral


section BoundaryModes
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  (h : SmoothRiemannianMetric (𝓡 3) Y)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (hsource : ∀ y, (y, 0) ∈ c.source) (K : Set M) (hboundary : ∀ y, c (y, 0) ∈ K)

local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : SecondCountableTopology Y :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
private local instance : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  exact CompactSpace.isFiniteMeasure

private def boundaryPoint : C(Y, K) :=
  ⟨fun y => ⟨c (y, 0), hboundary y⟩,
    (c.contMDiffOn.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      hsource).subtype_mk _⟩

private def boundaryCovector (ξ : FormsY) : C(Y, Whitney.FormFibre4 WM.n →L[ℝ] ℝ) :=
  ⟨fun y => (WY.pairCovec h (ξ.1, ξ.2.2.1) y).comp (extrEven WY WM c (y, 0)) +
    (WY.oddPairCovec h (ξ.2.1, ξ.2.2.2) y).comp (extrOdd WY WM c (y, 0)), by
    have he := (continuousOn_extrEven WY WM c c.open_source c.contMDiffOn).comp_continuous
      (continuous_id.prodMk continuous_const) hsource
    have ho := (continuousOn_extrOdd WY WM c c.open_source c.contMDiffOn).comp_continuous
      (continuous_id.prodMk continuous_const) hsource
    exact ((WY.continuous_pairCovec h _).clm_comp he).add
      ((WY.continuous_oddPairCovec h _).clm_comp ho)⟩

/-- The boundary mode pairing of a continuous Whitney section, as a bounded linear functional.
The section is evaluated on the actual boundary `y ↦ c(y,0)`. -/
def boundaryMode (ξ : FormsY) : (K →ᵇ Whitney.FormFibre4 WM.n) →L[ℝ] ℝ :=
  boundaryIntegral (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h)
    (boundaryPoint c hsource K hboundary) (boundaryCovector WY WM h c hsource ξ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Formula for the continuous boundary-mode functional in Whitney extraction coordinates. -/
theorem boundaryMode_apply (ξ : FormsY) (u : K →ᵇ Whitney.FormFibre4 WM.n) :
    boundaryMode WY WM h c hsource K hboundary ξ u =
      ∫ y, WY.pairCovec h (ξ.1, ξ.2.2.1) y
          (extrEven WY WM c (y, 0) (u ⟨c (y, 0), hboundary y⟩)) +
        WY.oddPairCovec h (ξ.2.1, ξ.2.2.2) y
          (extrOdd WY WM c (y, 0) (u ⟨c (y, 0), hboundary y⟩))
        ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := rfl


variable [CompactSpace K]

omit [FiniteDimensional ℝ E] in
/-- On smooth forms the continuous boundary functional is the existing geometric slice pairing. -/
theorem boundaryMode_formRestriction4
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
    (ξ : FormsY)
    (Φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
      DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 ×
      DifferentialForm 𝓘(ℝ, E) M 4) :
    boundaryMode WY WM h c hsource K hboundary ξ (WM.formRestriction4 K Φ) =
      pair4 h (slices4 0 (collarPullT c χ hχ Φ)) ξ := by
  rw [boundaryMode_apply, pair4_comm]
  have hrestrict (x : K) : WM.formRestriction4 K Φ x = formVec4 WM Φ x := rfl
  simp_rw [hrestrict,
    pairCovec_extrEven_formVec4 WY WM (h := h) (c := c) (χ := χ) (hχ := hχ) _ Φ (hsource _) (hχ1 _),
    oddPairCovec_extrOdd_formVec4 WY WM (h := h) (c := c) (χ := χ) (hχ := hχ) _ Φ (hsource _) (hχ1 _)]
  have h0 := integrable_metricExteriorInnerAt h ξ.1 (slice 0 (collarPull c χ hχ Φ.1))
  have h1 := integrable_metricExteriorInnerAt h ξ.2.1 (slice 0 (collarPull c χ hχ Φ.2.1))
  have h2 := integrable_metricExteriorInnerAt h ξ.2.2.1 (slice 0 (collarPull c χ hχ Φ.2.2.1))
  have h3 := integrable_metricExteriorInnerAt h ξ.2.2.2 (-slice 0 (collarPull c χ hχ Φ.2.2.2.1))
  have hn (y : Y) :
      (-slice 0 (collarPull c χ hχ Φ.2.2.2.1) : DifferentialForm (𝓡 3) Y 3) y =
        -(slice 0 (collarPull c χ hχ Φ.2.2.2.1) y) := by
    rw [DifferentialForm.neg_apply]
    exact neg_one_smul ℝ (slice 0 (collarPull c χ hχ Φ.2.2.2.1) y)
  simp_rw [← hn]
  erw [integral_add (h0.add h2) (h1.add h3), integral_add h0 h2, integral_add h1 h3]
  change _ = metricFormL2Inner h ξ.1 (slice 0 (collarPull c χ hχ Φ.1)) +
    metricFormL2Inner h ξ.2.1 (slice 0 (collarPull c χ hχ Φ.2.1)) +
    metricFormL2Inner h ξ.2.2.1 (slice 0 (collarPull c χ hχ Φ.2.2.1)) +
    metricFormL2Inner h ξ.2.2.2 (-slice 0 (collarPull c χ hχ Φ.2.2.2.1))
  unfold metricFormL2Inner
  ring


/-- Each nonnegative boundary mode annihilates the first component of the positive APS core. -/
theorem boundaryMode_apsPlusCore
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
    {ξ : FormsY} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) (hlam : 0 ≤ lam)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsPlusCore WM K g o h oY c χ hχ) :
    boundaryMode WY WM h c hsource K hboundary ξ p.1 = 0 := by
  obtain ⟨Φ, hΦ, rfl⟩ := hp
  change boundaryMode WY WM h c hsource K hboundary ξ (WM.formRestriction4 K Φ) = 0
  rw [boundaryMode_formRestriction4 WY WM h c hsource K hboundary χ hχ hχ1]
  exact ((mem_apsSquaredDomain h oY c χ hχ (Ici 0) Φ).mp hΦ.2 ξ lam hξ).1 hlam

/-- Each negative boundary mode annihilates the first component of the adjoint APS core. -/
theorem boundaryMode_apsMinusCore
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
    {ξ : FormsY} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) (hlam : lam < 0)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ apsMinusCore WM K g o h oY c χ hχ) :
    boundaryMode WY WM h c hsource K hboundary ξ p.1 = 0 := by
  obtain ⟨Φ, hΦ, rfl⟩ := hp
  change boundaryMode WY WM h c hsource K hboundary ξ (WM.formRestriction4 K Φ) = 0
  rw [boundaryMode_formRestriction4 WY WM h c hsource K hboundary χ hχ hχ1]
  exact ((mem_apsSquaredDomain h oY c χ hχ (Iio 0) Φ).mp hΦ.2 ξ lam hξ).1 hlam

end BoundaryModes


end Collar
end IndexTheory
