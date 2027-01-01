import IndexTheory.Index.RadiusPhaseTransition

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.MixedRadiusPhaseTransition
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open PhysicalPhaseTransition RegularPhaseSlice CirclePhaseSlice
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)} {J : (A × E) →L[ℝ] (F × ℝ)}
  {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {R : (F × ℝ) →L[ℝ] A × E}
  {hB : D.comp B=ContinuousLinearMap.id ℝ _} {hR : J.comp R=ContinuousLinearMap.id ℝ _}

/-- The actual interior joint equation without a radius constraint. -/
def interiorEquation (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (x : A × E) : F × ℝ :=
  (f x,phaseFunctional ℓ x)

/-- Complete ambient boundary-to-interior overlap. -/
def boundaryOverlap (ℓ : E →L[ℂ] ℂ)
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ))) : Set (D.ker × ℝ) :=
  {p | p ∈ RadiusPhaseTransition.domain e ∧ ℓ ((0:E)+(radiusParametrization e p).2)≠0 ∧
    normalize (0:E) ℓ (radiusParametrization e p) ∈ j.source}

/-- Complete ambient interior-to-boundary overlap, with the actual inverse
radius representative required to lie in the SAME boundary chart source. -/
def interiorOverlap (m : E →L[ℂ] ℂ)
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) : Set J.ker :=
  {v | v ∈ parameterDomain j (0,0) ∧ m ((0:E)+(parametrization j (0,0) v).2)≠0 ∧
    normalize (0:E) m (parametrization j (0,0) v) ∈ e.source}

/-- Forward mixed transition in the literal original interior kernel. -/
def toInterior (ℓ : E →L[ℂ] ℂ) (J : (A × E) →L[ℝ] (F × ℝ))
    (R : (F × ℝ) →L[ℝ] A × E) (hR : J.comp R=ContinuousLinearMap.id ℝ _)
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) : D.ker × ℝ → J.ker :=
  fun p => kernelProjection J R hR (normalize (0:E) ℓ (radiusParametrization e p))

/-- The inverse mixed transition uses the SAME projection and signed radius
constant on the actual normalized representative, not a new radial function. -/
def toBoundary (m : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (D : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
    (B : ((F × ℝ) × ℝ) →L[ℝ] A × E) (hB : D.comp B=ContinuousLinearMap.id ℝ _)
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ))) : J.ker → D.ker × ℝ :=
  fun v => let x := normalize (0:E) m (parametrization j (0,0) v)
    (kernelProjection D B hB x,radiusSq P x-c)

theorem isOpen_boundaryOverlap (ℓ : E →L[ℂ] ℂ)
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) : IsOpen (boundaryOverlap ℓ e j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hd := (RadiusPhaseTransition.isOpen_domain e).mem_nhds hp.1
  have hs := ((contDiffOn_radiusParametrization e hei).contDiffAt hd).continuousAt
  have hm : ContinuousAt (fun q => ℓ ((0:E)+(radiusParametrization e q).2)) p :=
    ℓ.continuous.continuousAt.comp (continuousAt_const.add hs.snd)
  have hn : ContinuousAt (fun q => normalize (0:E) ℓ (radiusParametrization e q)) p :=
    (normalize_contDiffAt (0:E) ℓ (x:=radiusParametrization e p) hp.2.1).continuousAt.comp hs
  exact inter_mem hd (inter_mem (hm.preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.1))
    (hn.preimage_mem_nhds (j.open_source.mem_nhds hp.2.2)))

theorem isOpen_interiorOverlap (m : E →L[ℂ] ℂ)
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (hji : ContDiffOn ℝ ∞ j.symm j.target) : IsOpen (interiorOverlap m j e) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hd := (isOpen_parameterDomain j (0,0)).mem_nhds hv.1
  have hs := ((contDiffOn_parametrization j hji (0,0)).contDiffAt hd).continuousAt
  have hm : ContinuousAt (fun w => m ((0:E)+(parametrization j (0,0) w).2)) v :=
    m.continuous.continuousAt.comp (continuousAt_const.add hs.snd)
  have hn := (normalize_contDiffAt (0:E) m hv.2.1).continuousAt.comp hs
  exact inter_mem hd (inter_mem (hm.preimage_mem_nhds (isOpen_ne.mem_nhds hv.2.1))
    (hn.preimage_mem_nhds (e.open_source.mem_nhds hv.2.2)))

theorem toInterior_smooth (ℓ : E →L[ℂ] ℂ) (J : (A × E) →L[ℝ] (F × ℝ))
    (R : (F × ℝ) →L[ℝ] A × E) (hR : J.comp R=ContinuousLinearMap.id ℝ _)
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (toInterior ℓ J R hR e) (boundaryOverlap ℓ e j) := by
  intro p hp
  have hs := (contDiffOn_radiusParametrization e hei).contDiffAt
    ((RadiusPhaseTransition.isOpen_domain e).mem_nhds hp.1)
  exact ((kernelProjection J R hR).contDiff.contDiffAt.comp p
    ((normalize_contDiffAt (0:E) ℓ hp.2.1).comp p hs)).contDiffWithinAt

theorem toBoundary_smooth (m : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (eK : K ≃ₗᵢ[ℝ] H) (D : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
    (B : ((F × ℝ) × ℝ) →L[ℝ] A × E) (hB : D.comp B=ContinuousLinearMap.id ℝ _)
    (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (hji : ContDiffOn ℝ ∞ j.symm j.target) :
    ContDiffOn ℝ ∞ (toBoundary m P c D B hB j) (interiorOverlap m j e) := by
  intro v hv
  have hs := (contDiffOn_parametrization j hji (0,0)).contDiffAt
    ((isOpen_parameterDomain j (0,0)).mem_nhds hv.1)
  have hn := (normalize_contDiffAt (0:E) m hv.2.1).comp v hs
  exact (((kernelProjection D B hB).contDiff.contDiffAt.comp v hn).prodMk
    (((contDiff_radiusSq eK P).contDiffAt.comp v hn).sub contDiffAt_const)).contDiffWithinAt

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ F] in
/-- Normalization stays on the actual zero equation and imposes positive phase. -/
theorem normalize_equation (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (x : A × E) (hdet : ℓ ((0:E)+x.2)≠0) (hx : f x=0) :
    f (normalize (0:E) ℓ x)=0 ∧
      (0:E)+(normalize (0:E) ℓ x).2 ∈ sliceSet ℓ := by
  have h := PhaseFiberTransition.normalize_equation f (fun _ => (0:ℝ)) (0:E) ℓ 0
    (fun z y => by simpa only [and_true] using hf z y) hdet hx rfl
  exact ⟨congrArg (fun y => y.1.1) h.1,h.2⟩

variable (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (ℓ m : E →L[ℂ] ℂ)
  (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
  (j : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ)))
  (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
    coordinateMap D B hB (radiusPhaseEquation f m P c))
  (hj : (j : (A × E) → J.ker × (F × ℝ))=coordinateMap J R hR (interiorEquation f ℓ))
  (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)

include he in
theorem boundary_phase (hpos : ∀ x ∈ e.source, 0<(m x.2).re)
    {p : D.ker × ℝ} (hp : p ∈ RadiusPhaseTransition.domain e) :
    (0:E)+(radiusParametrization e p).2 ∈ sliceSet m := by
  have hc := radiusParametrization_coordinates e he hp
  exact ⟨by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hc.2.2.1,
    by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hpos _ (e.map_target hp)⟩

include hj in
theorem interior_phase (hpos : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    {v : J.ker} (hv : v ∈ parameterDomain j (0,0)) :
    (0:E)+(parametrization j (0,0) v).2 ∈ sliceSet ℓ := by
  have hc := parametrization_equation j hj (0,0) hv
  exact ⟨by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using congrArg Prod.snd hc,
    by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hpos _ (j.map_target hv)⟩

include he hj hf in
theorem toInterior_mem {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ e j) :
    toInterior ℓ J R hR e p ∈ parameterDomain j (0,0) := by
  have hn := normalize_equation f ℓ hf (radiusParametrization e p) hp.2.1
    (radiusParametrization_coordinates e he hp.1).2.1
  have hzero : interiorEquation f ℓ (normalize (0:E) ℓ (radiusParametrization e p))=(0,0) :=
    Prod.ext hn.1 (by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hn.2.1)
  have hm := j.map_source hp.2.2
  rw [hj] at hm
  change (kernelProjection J R hR (normalize (0:E) ℓ (radiusParametrization e p)),
    interiorEquation f ℓ (normalize (0:E) ℓ (radiusParametrization e p))) ∈ j.target at hm
  rw [hzero] at hm
  exact hm

include he hj hf in
theorem interior_representation {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ e j) :
    parametrization j (0,0) (toInterior ℓ J R hR e p)=
      normalize (0:E) ℓ (radiusParametrization e p) := by
  apply parametrization_kernelProjection j hj hp.2.2
  have hn := normalize_equation f ℓ hf (radiusParametrization e p) hp.2.1
    (radiusParametrization_coordinates e he hp.1).2.1
  exact Prod.ext hn.1 (by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hn.2.1)

include he hj hf in
theorem toBoundary_mem {v : J.ker} (hv : v ∈ interiorOverlap m j e) :
    toBoundary m P c D B hB j v ∈ RadiusPhaseTransition.domain e := by
  have hlevel := parametrization_equation j hj (0,0) hv.1
  have hn := normalize_equation f m hf (parametrization j (0,0) v) hv.2.1 (congrArg Prod.fst hlevel)
  have hm := e.map_source hv.2.2
  rw [he] at hm
  change (kernelProjection D B hB (normalize (0:E) m (parametrization j (0,0) v)),
    ((f (normalize (0:E) m (parametrization j (0,0) v)),
      phaseFunctional m (normalize (0:E) m (parametrization j (0,0) v))),
      radiusSq P (normalize (0:E) m (parametrization j (0,0) v))-c)) ∈ e.target at hm
  have hz : phaseFunctional m (normalize (0:E) m (parametrization j (0,0) v))=0 :=
    by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hn.2.1
  rw [hn.1,hz] at hm
  exact hm

include he hj hf in
theorem boundary_representation {v : J.ker} (hv : v ∈ interiorOverlap m j e) :
    radiusParametrization e (toBoundary m P c D B hB j v)=
      normalize (0:E) m (parametrization j (0,0) v) := by
  have hlevel := parametrization_equation j hj (0,0) hv.1
  have hn := normalize_equation f m hf (parametrization j (0,0) v) hv.2.1 (congrArg Prod.fst hlevel)
  have hz : phaseFunctional m (normalize (0:E) m (parametrization j (0,0) v))=0 :=
    by simpa only [zero_add, phaseFunctional_apply, interiorEquation, Prod.snd, parametrization, radiusParametrization] using hn.2.1
  have h := e.left_inv hv.2.2
  rw [he] at h
  simpa only [coordinateMap,radiusPhaseEquation,hn.1,hz,radiusParametrization,toBoundary] using h

include he hj hf in
theorem normalized_interior_representation
    (hpos : ∀ x ∈ e.source, 0<(m x.2).re)
    {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ e j) :
    normalize (0:E) m (parametrization j (0,0) (toInterior ℓ J R hR e p))=
      radiusParametrization e p := by
  rw [interior_representation f P c ℓ m e j he hj hf hp,
    normalize_normalize (0:E) m ℓ (x:=radiusParametrization e p) hp.2.1]
  exact normalize_eq_self (0:E) m (boundary_phase f P c m e he hpos hp.1)

include he hj hf in
theorem normalized_boundary_representation
    (hpos : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    {v : J.ker} (hv : v ∈ interiorOverlap m j e) :
    normalize (0:E) ℓ (radiusParametrization e (toBoundary m P c D B hB j v))=
      parametrization j (0,0) v := by
  rw [boundary_representation f P c ℓ m e j he hj hf hv,
    normalize_normalize (0:E) ℓ m (x:=parametrization j (0,0) v) hv.2.1]
  exact normalize_eq_self (0:E) ℓ (interior_phase f ℓ j hj hpos hv.1)

include he hj hf in
theorem inverse_boundary (hpos : ∀ x ∈ e.source, 0<(m x.2).re)
    {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ e j) :
    toBoundary m P c D B hB j (toInterior ℓ J R hR e p)=p := by
  change (kernelProjection D B hB
      (normalize (0:E) m (parametrization j (0,0) (toInterior ℓ J R hR e p))),
    radiusSq P (normalize (0:E) m (parametrization j (0,0) (toInterior ℓ J R hR e p)))-c)=p
  rw [normalized_interior_representation f P c ℓ m e j he hj hf hpos hp]
  exact Prod.ext (radiusParametrization_coordinates e he hp.1).1
    (radiusParametrization_coordinates e he hp.1).2.2.2

include he hj hf in
theorem inverse_interior (hpos : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    {v : J.ker} (hv : v ∈ interiorOverlap m j e) :
    toInterior ℓ J R hR e (toBoundary m P c D B hB j v)=v := by
  change kernelProjection J R hR
    (normalize (0:E) ℓ (radiusParametrization e (toBoundary m P c D B hB j v)))=v
  rw [normalized_boundary_representation f P c ℓ m e j he hj hf hpos hv]
  exact kernelProjection_parametrization j hj (0,0) hv.1

include he hj hf in
theorem toInterior_mem_overlap (hpos : ∀ x ∈ e.source, 0<(m x.2).re)
    {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ e j) :
    toInterior ℓ J R hR e p ∈ interiorOverlap m j e := by
  refine ⟨toInterior_mem f P c ℓ m e j he hj hf hp, ?_, ?_⟩
  · rw [interior_representation f P c ℓ m e j he hj hf hp]
    apply (functional_normalize_ne_zero_iff (0:E) m ℓ hp.2.1).mpr
    exact sliceSet_subset_chartSet m (boundary_phase f P c m e he hpos hp.1)
  · rw [normalized_interior_representation f P c ℓ m e j he hj hf hpos hp]
    exact e.map_target hp.1

include he hj hf in
theorem toBoundary_mem_overlap (hpos : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    {v : J.ker} (hv : v ∈ interiorOverlap m j e) :
    toBoundary m P c D B hB j v ∈ boundaryOverlap ℓ e j := by
  refine ⟨toBoundary_mem f P c ℓ m e j he hj hf hv, ?_, ?_⟩
  · rw [boundary_representation f P c ℓ m e j he hj hf hv]
    apply (functional_normalize_ne_zero_iff (0:E) ℓ m hv.2.1).mpr
    exact sliceSet_subset_chartSet ℓ (interior_phase f ℓ j hj hpos hv.1)
  · rw [normalized_boundary_representation f P c ℓ m e j he hj hf hpos hv]
    exact j.map_target hv.1

include he hj hf in
/-- The complete mixed ambient coordinate change, between the literal radius
kernel with its free radial coordinate and the literal interior phase kernel.
There is no covering, quotient manifold, dimension or orientation assumption. -/
def mixedTransition (eK : K ≃ₗᵢ[ℝ] H)
    (hpose : ∀ x ∈ e.source, 0<(m x.2).re)
    (hposj : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hji : ContDiffOn ℝ ∞ j.symm j.target) :
    OpenPartialHomeomorph (D.ker × ℝ) J.ker where
  toFun := toInterior ℓ J R hR e
  invFun := toBoundary m P c D B hB j
  source := boundaryOverlap ℓ e j
  target := interiorOverlap m j e
  map_source' := fun _ hp => toInterior_mem_overlap f P c ℓ m e j he hj hf hpose hp
  map_target' := fun _ hv => toBoundary_mem_overlap f P c ℓ m e j he hj hf hposj hv
  left_inv' := fun _ hp => inverse_boundary f P c ℓ m e j he hj hf hpose hp
  right_inv' := fun _ hv => inverse_interior f P c ℓ m e j he hj hf hposj hv
  open_source := isOpen_boundaryOverlap ℓ e j hei
  open_target := isOpen_interiorOverlap m j e hji
  continuousOn_toFun := (toInterior_smooth ℓ J R hR e j hei).continuousOn
  continuousOn_invFun := (toBoundary_smooth m P c eK D B hB j e hji).continuousOn

/-- Both mixed directions are smooth on their entire actual open overlap, and
both inverse parametrizations are exactly the physical normalized originals. -/
theorem mixedTransition_properties (eK : K ≃ₗᵢ[ℝ] H)
    (hpose : ∀ x ∈ e.source, 0<(m x.2).re)
    (hposj : ∀ x ∈ j.source, 0<(ℓ x.2).re)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hji : ContDiffOn ℝ ∞ j.symm j.target) :
    let t := mixedTransition f P c ℓ m e j he hj hf eK hpose hposj hei hji
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (∀ p ∈ t.source, parametrization j (0,0) (t p)=
        normalize (0:E) ℓ (radiusParametrization e p)) ∧
      ∀ v ∈ t.target, radiusParametrization e (t.symm v)=
        normalize (0:E) m (parametrization j (0,0) v) :=
  ⟨toInterior_smooth ℓ J R hR e j hei,
    toBoundary_smooth m P c eK D B hB j e hji,
    fun _ hp => interior_representation f P c ℓ m e j he hj hf hp,
    fun _ hv => boundary_representation f P c ℓ m e j he hj hf hv⟩

omit [IsScalarTower ℝ ℂ E] in
/-- The inverse radial coordinate is the SAME invariant radius of the original
interior representative, rather than merely of a chosen normalized lift. -/
theorem inverse_radius_original
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    {v : J.ker} (hv : m ((0:E)+(parametrization j (0,0) v).2)≠0) :
    (toBoundary m P c D B hB j v).2=radiusSq P (parametrization j (0,0) v)-c := by
  change radiusSq P (normalize (0:E) m (parametrization j (0,0) v))-c=_
  rw [normalize_eq_shift (0:E) m hv]
  simp only [radiusSq,hP]

end IndexTheory.Index.MixedRadiusPhaseTransition
#lint- only unusedArguments simpNF synTaut
