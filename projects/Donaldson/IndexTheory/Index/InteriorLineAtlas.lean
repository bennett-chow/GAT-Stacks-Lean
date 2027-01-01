import IndexTheory.Index.BoundaryLineAtlas
import IndexTheory.Index.InteriorLineCoefficient
import IndexTheory.Index.ChartAmbientSmoothFunction
import IndexTheory.Index.PositiveHalfspaceChart

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InteriorLineAtlas
open Set Topology Filter IsManifold Bundle
open scoped ContDiff Manifold
open InteriorRetainedChartData SplitSubmersionLevelSet FixedBoundaryModel
variable {A E F X : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : A × E → F} {ℓ : E →L[ℂ] ℂ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] (F × ℝ)}

/-- The complete actual ambient coefficient domain is open, in the genuine interior coordinates. -/
theorem isOpen_domain (C : Data f ℓ S D) (l m : E →L[ℂ] ℂ) :
    IsOpen (InteriorLineCoefficient.domain C l m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hd := (isOpen_parameterDomain C.chart (0,0)).mem_nhds hp.1
  have hs := ((contDiffOn_parametrization C.chart C.inverse_smooth (0,0)).contDiffAt hd).continuousAt
  exact inter_mem hd (inter_mem
    ((l.continuous.continuousAt.comp hs.snd).preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.1))
    ((m.continuous.continuousAt.comp hs.snd).preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.2)))

/-- Actual functional nonzero patches on the quotient give exactly the
nonzero hypotheses at the recovered ORIGINAL inverse-chart representative. -/
theorem chart_formula (C : Data f ℓ S D) [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      D.ker) (hq : C.Spec act q)
    (l m : E →L[ℂ] ℂ) (x : UniversalCircleQuotient4.orbitQuotient act) (hx : x ∈ q.source)
    (hl : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l)
    (hm : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m) :
    q x ∈ InteriorLineCoefficient.domain C l m ∧
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m x : Circle) : ℂ)=
      InteriorLineCoefficient.coefficient C l m (q x) := by
  have hp : q x ∈ C.parameterDomain := by rw [← hq.2.1]; exact q.map_source hx
  have hr : OrbitPrincipalFiber.projection (C.representative ⟨q x,hp⟩)=x :=
    (hq.2.2.2 ⟨q x,hp⟩).symm.trans (q.left_inv hx)
  have hl' : l (parametrization C.chart (0,0) (q x)).2≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) l
      (C.representative ⟨q x,hp⟩)).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,zero_add,C.representative_val] using h
  have hm' : m (parametrization C.chart (0,0) (q x)).2≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) m
      (C.representative ⟨q x,hp⟩)).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,zero_add,C.representative_val] using h
  refine ⟨⟨hp,hl',hm'⟩,?_⟩
  simpa only [q.left_inv hx] using InteriorLineCoefficient.transition_chart C ha q hq l m (q x) hp hl' hm'

/-- Smoothness of the physical line transition on each genuine native
interior chart, including the actual positive-halfspace exp/log coordinates. -/
theorem transition_contMDiffAt (C : Data f ℓ S D)
    [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) D.ker)
    (hq : C.Spec act q) (cD : D.ker ≃L[ℝ] (X × ℝ))
    [cs : ChartedSpace (Halfspace X) (UniversalCircleQuotient4.orbitQuotient act)]
    [IsManifold (RetainedHalfspaceModel.model X) ∞ (UniversalCircleQuotient4.orbitQuotient act)]
    (hatlas : PositiveHalfspaceChart.interiorChart (q.transHomeomorph cD.toHomeomorph) ∈ cs.atlas)
    (l m : E →L[ℂ] ℂ) (x : UniversalCircleQuotient4.orbitQuotient act) (hx : x ∈ q.source)
    (hl : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l)
    (hm : x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m) :
    ContMDiffAt (RetainedHalfspaceModel.model X) 𝓘(ℝ,ℂ) ∞
      (fun y => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m y : Circle) : ℂ)) x := by
  let t := PositiveHalfspaceChart.interiorChart (q.transHomeomorph cD.toHomeomorph)
  let g : X × ℝ → ℂ := fun p => InteriorLineCoefficient.coefficient C l m
    (cD.symm (PositiveHalfspaceChart.ambientLog p))
  have he (y) : cD.symm (PositiveHalfspaceChart.ambientLog
      ((RetainedHalfspaceModel.model X) (t y)))=q y := by
    change cD.symm ((cD (q y)).1,Real.log (Real.exp (cD (q y)).2))=q y
    rw [Real.log_exp]
    exact cD.symm_apply_apply _
  have hd := (chart_formula C ha q hq l m x hx hl hm).1
  have hg : ContDiffAt ℝ ∞ g ((RetainedHalfspaceModel.model X) (t x)) := by
    have h := (InteriorLineCoefficient.coefficient_contDiffOn C l m).contDiffAt
      ((isOpen_domain C l m).mem_nhds hd)
    have hp : 0<((RetainedHalfspaceModel.model X) (t x)).2 := Real.exp_pos _
    have hlog := PositiveHalfspaceChart.ambientLog_smooth.contDiffAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
    have h' : ContDiffAt ℝ ∞ (InteriorLineCoefficient.coefficient C l m)
        (cD.symm (PositiveHalfspaceChart.ambientLog ((RetainedHalfspaceModel.model X) (t x)))) := by
      rwa [he]
    have hi : ContDiffAt ℝ ∞ (fun z : X × ℝ => cD.symm (PositiveHalfspaceChart.ambientLog z))
        ((RetainedHalfspaceModel.model X) (t x)) :=
      cD.symm.contDiff.contDiffAt.comp _ hlog
    exact ContDiffAt.comp (f := fun z : X × ℝ => cD.symm (PositiveHalfspaceChart.ambientLog z))
      (g := InteriorLineCoefficient.coefficient C l m)
      ((RetainedHalfspaceModel.model X) (t x)) h' hi
  apply ChartAmbientSmoothFunction.contMDiffAt_of_extension t
    (subset_maximalAtlas (I := RetainedHalfspaceModel.model X) (n := ∞) hatlas) x
    (by simpa [t] using hx) _ g hg
  filter_upwards [q.open_source.mem_nhds hx,
    (CircleCoordinatePrincipal.isOpen_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) l).mem_nhds hl,
    (CircleCoordinatePrincipal.isOpen_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) m).mem_nhds hm] with y hy hyl hym
  change _=InteriorLineCoefficient.coefficient C l m (cD.symm (PositiveHalfspaceChart.ambientLog _))
  rw [he]
  exact (chart_formula C ha q hq l m y hy hyl hym).2

end IndexTheory.Index.InteriorLineAtlas
#lint- only unusedArguments simpNF synTaut
