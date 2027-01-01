import IndexTheory.Donaldson.ComplexHopfAtlas

/-!
# The dual-Hopf hyperplane section and its affine complement

This downstream module uses the actual projectivization and associated-line
carriers of `ComplexHopfAtlas`. A linear functional gives the hyperplane, and a
vector on which it equals one identifies the complement with its kernel.
No Chern class, Thom class, or fundamental-class comparison is asserted.
-/

noncomputable section
namespace IndexTheory.Index.HopfHyperplane

open Set Topology
open IndexTheory.Donaldson.ComplexProjectiveLink
open IndexTheory.Donaldson.ComplexHopfAtlas
open DifferentialGeometry.ProjectiveSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem mk_mem_chartDomain (ell : E →L[ℂ] ℂ) (v : E) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ chartDomain ell ↔ ell v ≠ 0 := by
  have h := projection_mem_chartDomain ell (normalize ⟨v, hv⟩)
  rw [projection_normalize] at h
  change Projectivization.mk ℂ v hv ∈ chartDomain ell ↔ _ at h
  rw [h]
  change ell (((‖v‖ : ℂ)⁻¹) • v) ≠ 0 ↔ ell v ≠ 0
  rw [map_smul, smul_eq_mul, mul_ne_zero_iff]
  simp [norm_ne_zero_iff.mpr hv]

/-- The actual inclusion of the projectivized kernel into projective space. -/
def hyperplaneInclusion (ell : E →L[ℂ] ℂ) :
    Projectivization ℂ ell.ker → Projectivization ℂ E :=
  Projectivization.map ell.ker.subtype Subtype.val_injective

theorem hyperplaneInclusion_injective (ell : E →L[ℂ] ℂ) :
    Function.Injective (hyperplaneInclusion ell) :=
  Projectivization.map_injective ell.ker.subtype Subtype.val_injective

@[fun_prop] theorem continuous_hyperplaneInclusion (ell : E →L[ℂ] ℂ) :
    Continuous (hyperplaneInclusion ell) :=
  continuous_map ell.ker.subtype Subtype.val_injective continuous_subtype_val

theorem mem_range_hyperplaneInclusion (ell : E →L[ℂ] ℂ)
    (p : Projectivization ℂ E) :
    p ∈ range (hyperplaneInclusion ell) ↔ p ∉ chartDomain ell := by
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with
    | h v hv =>
      have hv' : (v : E) ≠ 0 := fun h => hv (Subtype.ext h)
      change Projectivization.mk ℂ (v : E) hv' ∉ chartDomain ell
      rw [mk_mem_chartDomain]
      exact not_not.mpr v.property
  · intro hp
    have hv : ell (sphereRep p) = 0 := not_not.mp hp
    let v : ell.ker := ⟨sphereRep p, hv⟩
    have hn : v ≠ 0 := by
      intro h
      have hs : (sphereRep p : E) = 0 := congrArg Subtype.val h
      have hnorm := mem_sphere_zero_iff_norm.mp (sphereRep p).property
      simp [hs] at hnorm
    refine ⟨Projectivization.mk ℂ v hn, ?_⟩
    exact projection_sphereRep p

theorem range_hyperplaneInclusion (ell : E →L[ℂ] ℂ) :
    range (hyperplaneInclusion ell) = (chartDomain ell)ᶜ := by
  ext p
  exact mem_range_hyperplaneInclusion ell p

theorem isClosed_range_hyperplaneInclusion (ell : E →L[ℂ] ℂ) :
    IsClosed (range (hyperplaneInclusion ell)) := by
  rw [range_hyperplaneInclusion]
  exact (isOpen_chartDomain ell).isClosed_compl

/-- The phase-fixed representative rescaled so its linear coordinate is one. -/
def affineRepresentative (ell : E →L[ℂ] ℂ) (p : chartDomain ell) : E :=
  (ell (localSection ell p))⁻¹ • (localSection ell p : E)

theorem affineRepresentative_coordinate (ell : E →L[ℂ] ℂ) (p : chartDomain ell) :
    ell (affineRepresentative ell p) = 1 := by
  have hn : ell (localSection ell p) ≠ 0 :=
    (projection_mem_chartDomain ell _).mp (by simp)
  simp [affineRepresentative, map_smul, smul_eq_mul, hn]

theorem affineRepresentative_ne_zero (ell : E →L[ℂ] ℂ) (p : chartDomain ell) :
    affineRepresentative ell p ≠ 0 := by
  intro h
  have hc := affineRepresentative_coordinate ell p
  rw [h, map_zero] at hc
  exact zero_ne_one hc

theorem mk_affineRepresentative (ell : E →L[ℂ] ℂ) (p : chartDomain ell) :
    Projectivization.mk ℂ (affineRepresentative ell p)
      (affineRepresentative_ne_zero ell p) = p := by
  calc
    _ = projection (localSection ell p) := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨(ell (localSection ell p))⁻¹, rfl⟩
    _ = p := projection_localSection ell p

@[fun_prop] theorem continuous_affineRepresentative (ell : E →L[ℂ] ℂ) :
    Continuous (affineRepresentative ell) := by
  have hs : Continuous (fun p : chartDomain ell => (localSection ell p : E)) :=
    continuous_subtype_val.comp (continuousOn_localSection ell).domRestrict
  exact ((ell.continuous.comp hs).inv₀ (fun p =>
    (projection_mem_chartDomain ell _).mp (by simp))).smul hs


/-- A representative with linear coordinate one is uniquely determined by its line. -/
theorem affineRepresentative_eq_of_mk_eq (ell : E →L[ℂ] ℂ) (p : chartDomain ell)
    (v : E) (hv : v ≠ 0) (hell : ell v = 1)
    (hp : Projectivization.mk ℂ v hv = p) : affineRepresentative ell p = v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    ((mk_affineRepresentative ell p).trans hp.symm)
  have hc := congrArg ell ha
  rw [map_smul, hell, affineRepresentative_coordinate, smul_eq_mul, mul_one] at hc
  simpa [hc] using ha.symm

/-- The affine point obtained by adding the chosen vector with coordinate one. -/
def affineChartPoint (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1)
    (v : ell.ker) : chartDomain ell :=
  ⟨Projectivization.mk ℂ ((v : E) + u) (by
    intro hz
    have h := congrArg ell hz
    simp [map_add, hu] at h), by
    rw [mk_mem_chartDomain]
    simp [map_add, hu]⟩

theorem affineRepresentative_affineChartPoint (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) (v : ell.ker) :
    affineRepresentative ell (affineChartPoint ell u hu v) = (v : E) + u := by
  apply affineRepresentative_eq_of_mk_eq ell (affineChartPoint ell u hu v)
    ((v : E) + u) _ (by simp [map_add, hu]) rfl

@[fun_prop] theorem continuous_affineChartPoint (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) : Continuous (affineChartPoint ell u hu) := by
  apply Continuous.subtype_mk
  exact (continuous_mk' ℂ E).comp
    ((continuous_subtype_val.add continuous_const).subtype_mk _)

/-- The kernel-valued affine coordinate. -/
def affineCoordinate (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1)
    (p : chartDomain ell) : ell.ker :=
  ⟨affineRepresentative ell p - u, by
    simp [map_sub, affineRepresentative_coordinate, hu]⟩

theorem affineChartPoint_affineCoordinate (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) (p : chartDomain ell) :
    affineChartPoint ell u hu (affineCoordinate ell u hu p) = p := by
  apply Subtype.ext
  change Projectivization.mk ℂ (affineRepresentative ell p - u + u) _ = p
  simpa only [sub_add_cancel] using mk_affineRepresentative ell p

theorem affineCoordinate_affineChartPoint (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) (v : ell.ker) :
    affineCoordinate ell u hu (affineChartPoint ell u hu v) = v := by
  apply Subtype.ext
  change affineRepresentative ell (affineChartPoint ell u hu v) - u = (v : E)
  rw [affineRepresentative_affineChartPoint]
  exact add_sub_cancel_right _ _

@[fun_prop] theorem continuous_affineCoordinate (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) : Continuous (affineCoordinate ell u hu) :=
  ((continuous_affineRepresentative ell).sub continuous_const).subtype_mk _

/-- The complement of the hyperplane is the actual affine kernel chart.
The forward map is `v / ell(v) - u`, independently of the chosen nonzero representative. -/
def affineComplementHomeomorph (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1) :
    chartDomain ell ≃ₜ ell.ker where
  toFun := affineCoordinate ell u hu
  invFun := affineChartPoint ell u hu
  left_inv := affineChartPoint_affineCoordinate ell u hu
  right_inv := affineCoordinate_affineChartPoint ell u hu
  continuous_toFun := continuous_affineCoordinate ell u hu
  continuous_invFun := continuous_affineChartPoint ell u hu


/-- The phase-slice construction equals normalized division for every nonzero representative. -/
theorem affineRepresentative_mk (ell : E →L[ℂ] ℂ) (v : E)
    (hv : v ≠ 0) (hell : ell v ≠ 0) :
    affineRepresentative ell ⟨Projectivization.mk ℂ v hv,
      (mk_mem_chartDomain ell v hv).mpr hell⟩ = (ell v)⁻¹ • v := by
  have hn : (ell v)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hell) hv
  apply affineRepresentative_eq_of_mk_eq ell _ ((ell v)⁻¹ • v) hn
  · simp [map_smul, smul_eq_mul, hell]
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(ell v)⁻¹, rfl⟩

/-- The affine chart formula on an arbitrary representative, with no phase choice in the result. -/
theorem affineComplementHomeomorph_apply_mk (ell : E →L[ℂ] ℂ) (u : E)
    (hu : ell u = 1) (v : E) (hv : v ≠ 0) (hell : ell v ≠ 0) :
    ((affineComplementHomeomorph ell u hu
      ⟨Projectivization.mk ℂ v hv, (mk_mem_chartDomain ell v hv).mpr hell⟩ : ell.ker) : E) =
      (ell v)⁻¹ • v - u := by
  change affineRepresentative ell _ - u = _
  rw [affineRepresentative_mk ell v hv hell]

/-- A nonzero coordinate functional always admits a vector with coordinate one. -/
theorem exists_coordinate_one (ell : E →L[ℂ] ℂ) (hell : ell ≠ 0) :
    ∃ u : E, ell u = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : E, ell v ≠ 0 := by
    by_contra h
    push Not at h
    exact hell (ContinuousLinearMap.ext h)
  exact ⟨(ell v)⁻¹ • v, by simp [map_smul, smul_eq_mul, hv]⟩

/-- A continuous linear functional defines a section of the actual dual Hopf line. -/
def dualHopfSection (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E) :
    AssociatedLine 1 p where
  toFun x := ell ((x : UnitSphere E) : E)
  map_smul' z x := by
    change ell (((z • x : Fiber p) : UnitSphere E) : E) =
      ((z : ℂ) ^ (1 : ℤ)) * ell ((x : UnitSphere E) : E)
    rw [fiber_smul_coe, circle_smul_coe, map_smul, smul_eq_mul, zpow_one]

@[simp] theorem dualHopfSection_apply (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (x : Fiber p) : dualHopfSection ell p x = ell ((x : UnitSphere E) : E) := rfl

/-- In a Hopf chart, the section is the linear functional evaluated on its phase slice. -/
theorem dualHopfSection_coordinate (ell m : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (hp : p ∈ chartDomain m) :
    (associatedLineTrivialization 1 m
      (⟨p, dualHopfSection ell p⟩ : Bundle.TotalSpace ℂ (AssociatedLine (E := E) 1))).2 =
      ell (localSection m p) := by
  change dualHopfSection ell p ((bundleTrivialization m).principalSection p) = _
  rw [principalSection_eq m p hp]
  rfl

/-- Continuity is into the actual associated bundle's total-space topology. -/
theorem continuous_dualHopfSection (ell : E →L[ℂ] ℂ) :
    Continuous (fun p : Projectivization ℂ E =>
      (⟨p, dualHopfSection ell p⟩ : Bundle.TotalSpace ℂ (AssociatedLine (E := E) 1))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let m := coordinateAt p
  let e := associatedLineTrivialization 1 m
  have hp : p ∈ chartDomain m := mem_coordinateAt p
  have he : (⟨p, dualHopfSection ell p⟩ :
      Bundle.TotalSpace ℂ (AssociatedLine (E := E) 1)) ∈ e.source :=
    e.mem_source.mpr hp
  apply (e.tendsto_nhds_iff he).mpr
  refine ⟨continuousAt_id, ?_⟩
  change ContinuousAt (fun q => (e (⟨q, dualHopfSection ell q⟩ :
    Bundle.TotalSpace ℂ (AssociatedLine (E := E) 1))).2) p
  have hc : ContinuousAt (fun q => ell (localSection m q)) p :=
    ell.continuous.continuousAt.comp
      ((continuous_subtype_val.comp_continuousOn (continuousOn_localSection m)).continuousAt
        ((isOpen_chartDomain m).mem_nhds hp))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(isOpen_chartDomain m).mem_nhds hp] with q hq
  exact dualHopfSection_coordinate ell m q hq

/-- Evaluation at any point of a Hopf fiber detects whether this section vanishes. -/
theorem dualHopfSection_eq_zero_iff_at (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E)
    (x : Fiber p) :
    dualHopfSection ell p = 0 ↔ ell ((x : UnitSphere E) : E) = 0 := by
  rw [← (associatedLineEval 1 p x).injective.eq_iff]
  simp only [map_zero, associatedLineEval_apply, dualHopfSection_apply]

theorem dualHopfSection_eq_zero_iff (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E) :
    dualHopfSection ell p = 0 ↔ ell (sphereRep p) = 0 :=
  dualHopfSection_eq_zero_iff_at ell p ⟨sphereRep p, projection_sphereRep p⟩

theorem dualHopfSection_ne_zero_iff (ell : E →L[ℂ] ℂ) (p : Projectivization ℂ E) :
    dualHopfSection ell p ≠ 0 ↔ p ∈ chartDomain ell :=
  not_congr (dualHopfSection_eq_zero_iff ell p)



/-- The zero locus is exactly the image of the projectivized kernel. -/
theorem dualHopfSection_eq_zero_iff_mem_range (ell : E →L[ℂ] ℂ)
    (p : Projectivization ℂ E) :
    dualHopfSection ell p = 0 ↔ p ∈ range (hyperplaneInclusion ell) := by
  rw [mem_range_hyperplaneInclusion, dualHopfSection_eq_zero_iff]
  exact not_not.symm

theorem dualHopfSection_zeroLocus (ell : E →L[ℂ] ℂ) :
    {p | dualHopfSection ell p = 0} = range (hyperplaneInclusion ell) := by
  ext p
  exact dualHopfSection_eq_zero_iff_mem_range ell p



/-- The complement described directly by the section is homeomorphic to the affine kernel. -/
def nonvanishingComplementHomeomorph (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1) :
    {p : Projectivization ℂ E | dualHopfSection ell p ≠ 0} ≃ₜ ell.ker :=
  (Homeomorph.setCongr (Set.ext (dualHopfSection_ne_zero_iff ell))).trans
    (affineComplementHomeomorph ell u hu)

/-- In every affine chart, the zero locus is the expected affine linear hyperplane. -/
theorem dualHopfSection_affineChartPoint_eq_zero_iff (ell m : E →L[ℂ] ℂ)
    (u : E) (hu : m u = 1) (v : m.ker) :
    dualHopfSection ell (affineChartPoint m u hu v) = 0 ↔ ell (v : E) + ell u = 0 := by
  rw [dualHopfSection_eq_zero_iff_mem_range, mem_range_hyperplaneInclusion]
  change Projectivization.mk ℂ ((v : E) + u) _ ∉ chartDomain ell ↔ _
  rw [mk_mem_chartDomain, not_not, map_add]

theorem isClosed_dualHopfSection_zeroLocus (ell : E →L[ℂ] ℂ) :
    IsClosed {p | dualHopfSection ell p = 0} := by
  rw [dualHopfSection_zeroLocus]
  exact isClosed_range_hyperplaneInclusion ell

/-- An injective coordinate has no projective hyperplane, including the complex dimension-one case. -/
theorem dualHopfSection_ne_zero_of_injective (ell : E →L[ℂ] ℂ)
    (hell : Function.Injective ell) (p : Projectivization ℂ E) :
    dualHopfSection ell p ≠ 0 := by
  rw [dualHopfSection_ne_zero_iff]
  intro hz
  have hv : (sphereRep p : E) = 0 := hell (hz.trans (map_zero ell).symm)
  have hnorm := mem_sphere_zero_iff_norm.mp (sphereRep p).property
  simp [hv] at hnorm

/-- For `ℂ¹`, the coordinate section is nowhere zero; its hyperplane is empty. -/
theorem dualHopfSection_complex_id_ne_zero (p : Projectivization ℂ ℂ) :
    dualHopfSection (ContinuousLinearMap.id ℂ ℂ) p ≠ 0 :=
  dualHopfSection_ne_zero_of_injective _ Function.injective_id p


theorem dualHopfSection_complex_id_zeroLocus :
    {p : Projectivization ℂ ℂ | dualHopfSection (ContinuousLinearMap.id ℂ ℂ) p = 0} = ∅ := by
  ext p
  simp [dualHopfSection_complex_id_ne_zero]

/-- The unit sphere of the kernel is an actual subspace of the ambient unit sphere. -/
def hyperplaneSphereInclusion (ell : E →L[ℂ] ℂ) :
    UnitSphere ell.ker → UnitSphere E :=
  fun x => ⟨(x.val : E), by simpa only [mem_sphere_zero_iff_norm, ← Submodule.norm_coe] using x.property⟩

theorem hyperplaneSphereInclusion_isInducing (ell : E →L[ℂ] ℂ) :
    IsInducing (hyperplaneSphereInclusion ell) := by
  have h : IsInducing (fun x : UnitSphere ell.ker => (x.val : E)) :=
    (IsInducing.subtypeVal : IsInducing (Subtype.val : ell.ker → E)).comp
      IsInducing.subtypeVal
  exact (IsInducing.subtypeVal : IsInducing (Subtype.val : UnitSphere E → E)).of_comp_iff.mp h

theorem projection_hyperplaneSphereInclusion (ell : E →L[ℂ] ℂ)
    (x : UnitSphere ell.ker) :
    projection (hyperplaneSphereInclusion ell x) = hyperplaneInclusion ell (projection x) := rfl

theorem hyperplaneSphereInclusion_saturated (ell : E →L[ℂ] ℂ) :
    projection ⁻¹' (projection '' range (hyperplaneSphereInclusion ell)) ⊆
      range (hyperplaneSphereInclusion ell) := by
  rintro x ⟨y, ⟨v, rfl⟩, hy⟩
  have hny : projection (hyperplaneSphereInclusion ell v) ∉ chartDomain ell := by
    rw [projection_mem_chartDomain]
    exact not_not.mpr v.val.property
  have hx' : projection x ∉ chartDomain ell := hy ▸ hny
  rw [projection_mem_chartDomain] at hx'
  have hx : ell (x : E) = 0 := not_not.mp hx'
  refine ⟨⟨⟨x.val, hx⟩, ?_⟩, ?_⟩
  · simpa only [mem_sphere_zero_iff_norm, ← Submodule.norm_coe] using x.property
  · rfl

/-- The projectivized kernel has exactly its ambient subspace topology. -/
theorem hyperplaneInclusion_isEmbedding (ell : E →L[ℂ] ℂ) :
    IsEmbedding (hyperplaneInclusion ell) := by
  exact isEmbedding_of_isOpenQuotientMap_of_isInducing
    (hyperplaneSphereInclusion ell) (hyperplaneInclusion ell)
    (projection (E := ell.ker)) (projection (E := E))
    (funext fun x => (projection_hyperplaneSphereInclusion ell x).symm)
    (hyperplaneSphereInclusion_isInducing ell)
    isQuotientMap_projection isOpenQuotientMap_projection
    (hyperplaneInclusion_injective ell) (hyperplaneSphereInclusion_saturated ell)

/-- The projectivized kernel is homeomorphic to its actual range. -/
def hyperplaneRangeHomeomorph (ell : E →L[ℂ] ℂ) :
    Projectivization ℂ ell.ker ≃ₜ range (hyperplaneInclusion ell) :=
  (hyperplaneInclusion_isEmbedding ell).toHomeomorph

/-- The zero locus, with its induced topology, is the actual projectivized kernel. -/
def hyperplaneZeroLocusHomeomorph (ell : E →L[ℂ] ℂ) :
    Projectivization ℂ ell.ker ≃ₜ {p : Projectivization ℂ E | dualHopfSection ell p = 0} :=
  (hyperplaneRangeHomeomorph ell).trans
    (Homeomorph.setCongr (dualHopfSection_zeroLocus ell).symm)

@[simp] theorem hyperplaneZeroLocusHomeomorph_apply_coe (ell : E →L[ℂ] ℂ)
    (p : Projectivization ℂ ell.ker) :
    (hyperplaneZeroLocusHomeomorph ell p : Projectivization ℂ E) =
      hyperplaneInclusion ell p := rfl


/-- The hyperplane inclusion is a closed embedding on the actual projective topologies. -/
theorem hyperplaneInclusion_isClosedEmbedding (ell : E →L[ℂ] ℂ) :
    IsClosedEmbedding (hyperplaneInclusion ell) :=
  ⟨hyperplaneInclusion_isEmbedding ell, isClosed_range_hyperplaneInclusion ell⟩

end IndexTheory.Index.HopfHyperplane
