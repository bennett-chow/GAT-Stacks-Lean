import IndexTheory.Index.BoundaryLineCoefficient
import IndexTheory.Index.ChartAmbientSmoothFunction
import IndexTheory.Index.FixedBoundaryModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.BoundaryLineAtlas
open Set Topology Filter IsManifold Bundle
open scoped ContDiff Manifold
open RadiusBoundaryChartData EquivariantRadiusPhaseChart FixedBoundaryModel
variable {A E F K X : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : A × E → F} {ℓ : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}

/-- The complete actual ambient coefficient domain is open, including points
on either side of signed radius zero. -/
theorem isOpen_domain (C : Data f ℓ P c S D) (l m : E →L[ℂ] ℂ) :
    IsOpen (BoundaryLineCoefficient.domain C l m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hd := (RadiusPhaseTransition.isOpen_domain C.chart).mem_nhds hp.1
  have hs := ((contDiffOn_radiusParametrization C.chart C.inverse_smooth).contDiffAt hd).continuousAt
  exact inter_mem hd (inter_mem
    ((l.continuous.continuousAt.comp hs.snd).preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.1))
    ((m.continuous.continuousAt.comp hs.snd).preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.2)))

/-- Actual functional nonzero patches on the quotient give exactly the
nonzero hypotheses at the recovered ORIGINAL inverse-chart representative. -/
theorem chart_formula (C : Data f ℓ P c S D) [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (RetainedRadiusHalfspace.Halfspace D)) (hq : C.Spec act q)
    (l m : E →L[ℂ] ℂ) (x : UniversalCircleQuotient4.orbitQuotient act) (hx : x ∈ q.source)
    (hl : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l)
    (hm : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m) :
    (q x).val ∈ BoundaryLineCoefficient.domain C l m ∧
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m x : Circle) : ℂ)=
      BoundaryLineCoefficient.coefficient C l m (q x).val := by
  have hp : q x ∈ C.parameterDomain := by rw [← hq.2.1]; exact q.map_source hx
  have hr : OrbitPrincipalFiber.projection (C.representative ⟨q x,hp⟩)=x :=
    (hq.2.2.2 ⟨q x,hp⟩).symm.trans (q.left_inv hx)
  have hl' : l (radiusParametrization C.chart (q x).val).2≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) l
      (C.representative ⟨q x,hp⟩)).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,zero_add,C.representative_val] using h
  have hm' : m (radiusParametrization C.chart (q x).val).2≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) m
      (C.representative ⟨q x,hp⟩)).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,zero_add,C.representative_val] using h
  refine ⟨⟨hp,hl',hm'⟩,?_⟩
  simpa only [q.left_inv hx] using BoundaryLineCoefficient.transition_chart C ha q hq l m (q x) hp hl' hm'

/-- The native principal phase transition is smooth at every point in a
produced boundary chart on the exact constructed halfspace manifold. The two
line-chart domains are the actual functional nonzero patches. -/
theorem transition_contMDiffAt (C : Data f ℓ P c S D)
    [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (RetainedRadiusHalfspace.Halfspace D)) (hq : C.Spec act q)
    (cD : D.ker ≃L[ℝ] X)
    [cs : ChartedSpace (Halfspace X) (UniversalCircleQuotient4.orbitQuotient act)]
    [IsManifold (RetainedHalfspaceModel.model X) ∞ (UniversalCircleQuotient4.orbitQuotient act)]
    (hatlas : transportChart cD q ∈ cs.atlas)
    (l m : E →L[ℂ] ℂ) (x : UniversalCircleQuotient4.orbitQuotient act) (hx : x ∈ q.source)
    (hl : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l)
    (hm : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m) :
    ContMDiffAt (RetainedHalfspaceModel.model X) 𝓘(ℝ,ℂ) ∞
      (fun y => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m y : Circle) : ℂ)) x := by
  let t := transportChart cD q
  let g : X × ℝ → ℂ := fun p => BoundaryLineCoefficient.coefficient C l m ((ambientCoordinates cD).symm p)
  have hd := (chart_formula C ha q hq l m x hx hl hm).1
  have hg : ContDiffAt ℝ ∞ g ((RetainedHalfspaceModel.model X) (t x)) := by
    have h := (BoundaryLineCoefficient.coefficient_contDiffOn C l m).contDiffAt
      ((isOpen_domain C l m).mem_nhds hd)
    have he : (ambientCoordinates cD).symm ((RetainedHalfspaceModel.model X) (t x))=(q x).val := by
      apply Prod.ext
      · exact cD.symm_apply_apply _
      · rfl
    exact (he ▸ h).comp _ (ambientCoordinates cD).symm.contDiff.contDiffAt
  apply ChartAmbientSmoothFunction.contMDiffAt_of_extension t
    (subset_maximalAtlas (I := RetainedHalfspaceModel.model X) (n := ∞) hatlas) x hx _ g hg
  filter_upwards [q.open_source.mem_nhds hx,
    (CircleCoordinatePrincipal.isOpen_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) l).mem_nhds hl,
    (CircleCoordinatePrincipal.isOpen_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) m).mem_nhds hm] with y hy hyl hym
  have he : (ambientCoordinates cD).symm ((RetainedHalfspaceModel.model X) (t y))=(q y).val := by
    apply Prod.ext
    · exact cD.symm_apply_apply _
    · rfl
  change _=BoundaryLineCoefficient.coefficient C l m ((ambientCoordinates cD).symm _)
  rw [he]
  exact (chart_formula C ha q hq l m y hy hyl hym).2

end IndexTheory.Index.BoundaryLineAtlas
#lint- only unusedArguments simpNF synTaut
