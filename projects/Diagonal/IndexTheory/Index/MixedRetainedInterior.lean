import IndexTheory.Index.MixedRetainedCompatibility

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.MixedRetainedInterior
open Set Topology
open scoped ContDiff
open EquivariantRadiusPhaseChart MixedRadiusPhaseTransition PhysicalPhaseTransition
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : A × E → F} {ℓ m : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
  {J : (A × E) →L[ℝ] (F × ℝ)}

/-- Actual retained membership forces the signed radius of every mixed
ambient overlap point to be nonnegative. This is derived from the original
representatives and same invariant retained set, rather than postulated. -/
theorem overlap_nonnegative (C : RadiusBoundaryChartData.Data f m P c S D)
    (I : InteriorRetainedChartData.Data f ℓ S J)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ C.chart I.chart) : 0≤p.2 := by
  have hcoords := radiusParametrization_coordinates C.chart C.chart_eq hp.1
  have hn := normalize_equation f ℓ hf (radiusParametrization C.chart p) hp.2.1 hcoords.2.1
  have hx : radiusParametrization C.chart p ∈ S :=
    (normalize_mem S (0:E) ℓ hS hp.2.1).mp ((I.local_member _ hp.2.2).mpr hn.1)
  have hr := ((C.local_member _ (C.chart.map_target hp.1)).mp hx).2
  rw [← hcoords.2.2.2]
  exact sub_nonneg.mpr hr

/-- The mixed overlap is ambient-open, hence it lies strictly inside the
radius halfspace. Actual boundary points cannot belong to an interior chart. -/
theorem overlap_positive (C : RadiusBoundaryChartData.Data f m P c S D)
    (I : InteriorRetainedChartData.Data f ℓ S J)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    {p : D.ker × ℝ} (hp : p ∈ boundaryOverlap ℓ C.chart I.chart) : 0<p.2 := by
  have hsub : boundaryOverlap ℓ C.chart I.chart ⊆ (univ : Set D.ker) ×ˢ Ici (0:ℝ) :=
    fun _ h => ⟨mem_univ _,overlap_nonnegative C I hf hS h⟩
  have hi := interior_maximal hsub (isOpen_boundaryOverlap ℓ C.chart I.chart C.inverse_smooth) hp
  simpa only [interior_prod_eq,interior_univ,interior_Ici,mem_prod,mem_univ,true_and,mem_Ioi] using hi

/-- Consequently, the actual full original quotient-chart overlap avoids the
entire zero-radius boundary, independent of model choices or orientations. -/
theorem quotient_overlap_positive (C : RadiusBoundaryChartData.Data f m P c S D)
    (I : InteriorRetainedChartData.Data f ℓ S J)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (RetainedRadiusHalfspace.Halfspace D))
    (qI : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) J.ker)
    (hC : C.Spec act qC) (hI : I.Spec act qI)
    {p : RetainedRadiusHalfspace.Halfspace D} (hp : p ∈ (qC.symm.trans qI).source) : 0<p.val.2 := by
  rw [MixedRetainedCompatibility.exact_boundary_overlap C I hS act ha qC qI hC hI] at hp
  exact overlap_positive C I hf hS hp

end IndexTheory.Index.MixedRetainedInterior
#lint- only unusedArguments simpNF synTaut
