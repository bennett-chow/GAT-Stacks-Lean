import IndexTheory.Index.RetainedMixedAtlas
import IndexTheory.Index.InteriorPhaseCompatibility
import IndexTheory.Index.FixedRetainedBoundaryCompatibility
import IndexTheory.Index.FixedMixedCompatibility
import IndexTheory.Index.FixedQuotientAtlas

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ActualRetainedAtlas
open Set Topology
open scoped ContDiff
open FixedBoundaryModel RetainedHalfspaceAtlas
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ)
  (S : Set (A × E)) (act : MulAction Circle S) (n : ℕ)

/-- Actual boundary data on the SAME invariant set, projection and radius,
with its genuine quotient chart and an explicit finite-dimensional model. -/
structure BoundaryData where
  phase : E →L[ℂ] ℂ
  derivative : (A × E) →L[ℝ] ((F × ℝ) × ℝ)
  data : RadiusBoundaryChartData.Data f phase P c S derivative
  coordinates : derivative.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  quotientChart : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
    (Halfspace derivative.ker)
  spec : data.Spec act quotientChart

/-- Actual interior data on that SAME invariant set. The product-model
identification is supplied by the genuine finite phase-kernel index theorem. -/
structure InteriorData where
  phase : E →L[ℂ] ℂ
  derivative : (A × E) →L[ℝ] (F × ℝ)
  data : InteriorRetainedChartData.Data f phase S derivative
  coordinates : derivative.ker ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ)
  quotientChart : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) derivative.ker
  spec : data.Spec act quotientChart

variable {f P c S act n}

def BoundaryData.chart (b : BoundaryData f P c S act n) :
    OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (Halfspace (EuclideanSpace ℝ (Fin n))) :=
  transportChart b.coordinates b.quotientChart

def InteriorData.chart (i : InteriorData f S act n) :
    OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (EuclideanSpace ℝ (Fin n) × ℝ) :=
  i.quotientChart.transHomeomorph i.coordinates.toHomeomorph

@[simp] theorem BoundaryData.chart_source (b : BoundaryData f P c S act n) :
    b.chart.source=b.quotientChart.source := rfl

@[simp] theorem InteriorData.chart_source (i : InteriorData f S act n) :
    i.chart.source=i.quotientChart.source := rfl

variable
  (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
  (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
  (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
  (ha : ∀ (z : Circle) (x : S),
    (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
  (eK : K ≃ₗᵢ[ℝ] H)

include hf hP hS ha in
/-- The boundary/boundary case is derived from actual different-phase
normalization, preserving the original signed radius on the whole overlap. -/
theorem boundary_boundary (b d : BoundaryData f P c S act n) :
    Nonempty (AmbientExtension (b.chart.symm.trans d.chart)) := by
  have h := FixedRetainedBoundaryCompatibility.actual_fixed_extensions b.data d.data
    hf hP hS act ha b.quotientChart d.quotientChart b.spec d.spec n b.coordinates d.coordinates
  exact ⟨AmbientExtension.of_ambient _ _ h.1 h.2.2.1 h.2.2.2.1⟩

include hf hS ha in
/-- The interior/interior case uses the actual full phase equation and its
original quotient representatives, then the explicit bounded model changes. -/
theorem interior_interior (i j : InteriorData f S act n) :
    ContDiffOn ℝ ∞ (i.chart.symm.trans j.chart) (i.chart.symm.trans j.chart).source := by
  have h := InteriorPhaseCompatibility.quotient_transition_smooth i.data j.data
    hf hS act ha i.quotientChart j.quotientChart i.spec j.spec
  exact j.coordinates.contDiff.comp_contDiffOn
    (h.comp i.coordinates.symm.contDiff.contDiffOn (fun _ hv => hv))

include hf hS ha eK in
/-- Both mixed cases are derived from the actual same-radius equations and
exact original orbit representatives; no compatibility premise is added. -/
theorem boundary_interior (b : BoundaryData f P c S act n) (i : InteriorData f S act n) :
    RetainedMixedAtlas.MixedCompatible b.chart i.chart := by
  have h := MixedRetainedCompatibility.smooth_ambient_extensions b.data i.data
    hS act ha b.quotientChart i.quotientChart b.spec i.spec hf eK
  exact ⟨_,FixedMixedCompatibility.transport_extensions b.coordinates i.coordinates
    b.quotientChart i.quotientChart (MixedRetainedCompatibility.ambientTransition b.data i.data hf eK)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

include hf hP hS ha eK in
/-- An explicit all-point cover by the genuine boundary OR interior data is
all that remains for native manifold assembly. All four smooth compatibility
cases are proved internally; the topology is the original orbit quotient.
No orientation, compactness, nonemptiness or numerical index formula is assumed. -/
theorem exists_manifold
    (hcover : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (∃ b : BoundaryData f P c S act n, q ∈ b.quotientChart.source) ∨
      (∃ i : InteriorData f S act n, q ∈ i.quotientChart.source)) :
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n)))
      (UniversalCircleQuotient4.orbitQuotient act),
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin n) × ℝ) _ _
        (Halfspace (EuclideanSpace ℝ (Fin n))) _
        (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞
        (UniversalCircleQuotient4.orbitQuotient act) _ cs := by
  have hc : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (∃ b : BoundaryData f P c S act n, q ∈ b.chart.source) ∨
      (∃ i : InteriorData f S act n, q ∈ i.chart.source) := hcover
  exact ⟨_,RetainedMixedAtlas.isManifold_of_mixed_cover BoundaryData.chart InteriorData.chart hc
    (boundary_boundary hf hP hS ha) (interior_interior hf hS ha) (boundary_interior hf hS ha eK)⟩

include hf hP hS ha eK in
/-- The same native construction retains ALL actual boundary and converted
interior charts in its atlas, with their exact original domains and inverse
representatives. This exposes the charts needed by later boundary and
orientation arguments without choosing a new quotient topology. -/
theorem exists_manifold_with_charts
    (hcover : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (∃ b : BoundaryData f P c S act n, q ∈ b.quotientChart.source) ∨
      (∃ i : InteriorData f S act n, q ∈ i.quotientChart.source)) :
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n)))
      (UniversalCircleQuotient4.orbitQuotient act),
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin n) × ℝ) _ _
        (Halfspace (EuclideanSpace ℝ (Fin n))) _
        (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞
        (UniversalCircleQuotient4.orbitQuotient act) _ cs ∧
      (∀ b : BoundaryData f P c S act n, b.chart ∈ cs.atlas) ∧
      (∀ i : InteriorData f S act n, PositiveHalfspaceChart.interiorChart i.chart ∈ cs.atlas) := by
  have hc : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (∃ b : BoundaryData f P c S act n, q ∈ b.chart.source) ∨
      (∃ i : InteriorData f S act n, q ∈ i.chart.source) := hcover
  exact ⟨_,RetainedMixedAtlas.isManifold_of_mixed_cover BoundaryData.chart InteriorData.chart hc
    (boundary_boundary hf hP hS ha) (interior_interior hf hS ha) (boundary_interior hf hS ha eK),
    RetainedMixedAtlas.boundary_mem_atlas _ _ hc,RetainedMixedAtlas.interior_mem_atlas _ _ hc⟩

end IndexTheory.Index.ActualRetainedAtlas
#lint- only unusedArguments simpNF synTaut
