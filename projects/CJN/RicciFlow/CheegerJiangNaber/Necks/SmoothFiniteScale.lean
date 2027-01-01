/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.SmoothPositiveRadius
import RicciFlow.CheegerNaber2015.Stratification.Closed
import RicciFlow.CheegerJiangNaber.Necks.SmoothRadiusFloor

/-! A finite scale for all singular-rank necks in a fixed smooth geometry.
Compactness of the ambient observation ball and openness of quantitative
symmetry give a positive radius floor before the choice of neck. This proves
the smooth finite-depth reduction preceding CJN Lemma `l:smoothcase`.
The dyadic depth and provisional packing constant retain their dependence on
the geometry and tolerance. The dimension-only packing improvement remains
an independent theorem. -/

noncomputable section
open Set Metric MeasureTheory Manifold Filter
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace CheegerJiangNaber
open DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Compactness of the ambient closed observation ball gives one positive
radius floor before every singular-rank neck on the fixed smooth geometry.
Relative closedness of the center set is not used to infer ambient compactness. -/
theorem smooth_uniform_neck_radius_floor
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) (p : M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ ℓ : ℝ≥0, 0 < ℓ ∧ ℓ ≤ δ⁻¹ ∧
      ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p, ∀ x : N.centers, ℓ ≤ N.radius x := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let J := {r : ℝ≥0 // 0 < r ∧ r ≤ δ⁻¹}
  let U : J → Set M := fun r => {x | IsQuantitativelySymmetric (k + 1) η r.val x}
  have hopen (r : J) : IsOpen (U r) :=
    Metric.isOpen_setOf_isQuantitativelySymmetric
      (fun x y => Geometry.Riemannian.exists_constant_speed_path g hg x y) _ _ _
  have hcover : closedBall p 2 ⊆ ⋃ r : J, U r := by
    intro x _hx
    obtain ⟨R, hR, hmodel⟩ := exists_radius_ghDistClosedBalls_lt_euclidean g hg x hη
    have hδinv : 0 < (δ : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hδ)
    let r : ℝ≥0 := ⟨min R (δ : ℝ)⁻¹, (lt_min hR hδinv).le⟩
    have hr : 0 < r := lt_min hR hδinv
    have hrR : (r : ℝ) ≤ R := min_le_left _ _
    have hrδ : r ≤ δ⁻¹ := by exact_mod_cast (min_le_right R (δ : ℝ)⁻¹)
    exact mem_iUnion.mpr ⟨⟨r, hr, hrδ⟩,
      Metric.isQuantitativelySymmetric_of_euclidean_ghDist (by omega) (hmodel r hr hrR)⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall p (2 : ℝ)).elim_finite_subcover U hopen hcover
  have hlower : ∃ ℓ : ℝ≥0, 0 < ℓ ∧ ℓ ≤ δ⁻¹ ∧ ∀ r ∈ t, ℓ ≤ r.val := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨δ⁻¹, inv_pos.mpr hδ, le_rfl, by simp⟩
    | @insert r t _ ih =>
      obtain ⟨ℓ, hℓ, hℓδ, hl⟩ := ih
      refine ⟨min ℓ r.val, lt_min hℓ r.property.1, (min_le_left _ _).trans hℓδ, ?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hl s hs)
  obtain ⟨ℓ, hℓ, hℓδ, hl⟩ := hlower
  refine ⟨ℓ, hℓ, hℓδ, ?_⟩
  intro N x
  have hx := ht (ball_subset_closedBall (N.centers_subset x.property))
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
  by_contra hbad
  have hrad : N.radius x ≤ r.val := (le_of_lt (lt_of_not_ge hbad)).trans (hl r hr)
  exact N.not_more_symmetric x r.val r.property.1 hrad r.property.2 hxr

/-- Every smooth singular-rank neck has finitely many centers on the whole
open observation ball. The ambient geometry supplies the common positive
radius floor even when the center set is only relatively closed. -/
theorem smooth_neck_finite_centers
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p, N.centers.Finite := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N
  obtain ⟨ℓ, hℓ, _, hfloor⟩ := smooth_uniform_neck_radius_floor g hg hkn hδ hη p
  exact N.finite_centers_of_positive_radius_floor (by exact_mod_cast hℓ)
    (fun x => by exact_mod_cast hfloor N x)

/-- One finite dyadic depth works for all necks on this fixed smooth
geometry. The depth may depend on the geometry; no dimension-only estimate
or uniform induction step follows from this theorem. -/
theorem smooth_uniform_neck_dyadic_floor
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) (p : M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ j : ℕ, ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      ∀ x : N.centers, ((2 : ℝ) ^ j)⁻¹ ≤ (N.radius x : ℝ) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨ℓ, hℓ, _, hfloor⟩ := smooth_uniform_neck_radius_floor g hg hkn hδ hη p
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < (ℓ : ℝ) by exact_mod_cast hℓ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hj' : ((2 : ℝ) ^ j)⁻¹ < (ℓ : ℝ) := by simpa only [one_div, inv_pow] using hj
  exact ⟨j, fun N x => hj'.le.trans (by exact_mod_cast hfloor N x)⟩

/-- The whole actual packing measure of a smooth singular-rank neck is
finite. This follows from the finite positive atomic center set and gives
no dimension-only bound. -/
theorem smooth_neck_packingMeasure_univ_lt_top
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      neckPackingMeasure k N.centers N.radius univ < ⊤ := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N
  let : Finite N.centers := finite_coe_iff.mpr (smooth_neck_finite_centers g hg hkn hδ hη N)
  let : Fintype (PositiveRadiusCenter N.centers N.radius) := Fintype.ofFinite _
  rw [neckPackingMeasure_univ,
    zeroRadiusCenters_eq_empty_of_pos (smooth_neck_radius_pos g hg hkn hδ hη N),
    measure_empty, add_zero, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.pow_lt_top (by simp))

/-- The radius floor supplies some admissible packing constant, uniform over
necks on this fixed geometry and satisfying the actual Ricci comparison.
Its geometric dependence is retained; it is not the dimension-only packing
improvement or a substitute for the uniform scale induction. -/
theorem smooth_exists_uniform_admissible_packing_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {η : ℝ} (hη : 0 < η) (p : M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ B : ℝ, 0 < B ∧ ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
        (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      HasAdmissibleNeckPackingBounds N B := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨ρ, hρ, _, hfloor⟩ := smooth_uniform_neck_radius_floor g hg hkn hδ hη p
  let ℓ : ℝ := min (ρ : ℝ) 1
  have hℓ : 0 < ℓ := lt_min (by exact_mod_cast hρ) zero_lt_one
  have hℓ1 : ℓ ≤ 1 := min_le_right _ _
  refine ⟨radiusFloorPackingConstant (Module.finrank ℝ E) ℓ
    (radiusFloorVolumeConstant (Module.finrank ℝ E) ℓ),
    radiusFloorPackingConstant_pos _ hℓ, ?_⟩
  intro N hRic
  exact smooth_hasAdmissiblePackingBounds_of_radius_floor g hg hkn.le hδ1 hℓ hℓ1 N hRic
    (fun x => (min_le_left _ _).trans (by exact_mod_cast hfloor N x))

end CheegerJiangNaber
