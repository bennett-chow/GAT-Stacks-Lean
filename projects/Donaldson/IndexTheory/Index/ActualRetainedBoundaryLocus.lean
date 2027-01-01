import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.RetainedNativeBoundary

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ActualRetainedBoundaryLocus
open Set Topology
open scoped ContDiff
open ActualRetainedAtlas FixedBoundaryModel RetainedHalfspaceModel
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Actual whole-frontier chart data and all complementary interior chart data
construct a native smooth manifold whose ENTIRE native boundary is exactly the
specified original quotient locus. Every original chart is retained; boundary
coordinates still use the SAME projection and signed radius. No orientation
or native-boundary identification is supplied as a hypothesis. -/
theorem exists_manifold_with_boundary
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (S : Set (A × E))
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (eK : K ≃ₗᵢ[ℝ] H) (n : ℕ)
    (B : Set (UniversalCircleQuotient4.orbitQuotient act))
    (hlocal : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (q ∈ B ∧ ∃ b : BoundaryData f P c S act n,
        q ∈ b.quotientChart.source ∧ (b.quotientChart q).val.2=0) ∨
      (q ∉ B ∧ ∃ i : InteriorData f S act n, q ∈ i.quotientChart.source)) :
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n)))
      (UniversalCircleQuotient4.orbitQuotient act),
      let := cs
      IsManifold (model (EuclideanSpace ℝ (Fin n))) ∞
        (UniversalCircleQuotient4.orbitQuotient act) ∧
      (model (EuclideanSpace ℝ (Fin n))).boundary
        (UniversalCircleQuotient4.orbitQuotient act)=B ∧
      (∀ b : BoundaryData f P c S act n, b.chart ∈ cs.atlas) ∧
      ∀ i : InteriorData f S act n, PositiveHalfspaceChart.interiorChart i.chart ∈ cs.atlas := by
  have hc : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (∃ b : BoundaryData f P c S act n, q ∈ b.quotientChart.source) ∨
      (∃ i : InteriorData f S act n, q ∈ i.quotientChart.source) := by
    intro q
    rcases hlocal q with ⟨_,b,hb,_⟩ | ⟨_,i,hi⟩
    · exact Or.inl ⟨b,hb⟩
    · exact Or.inr ⟨i,hi⟩
  obtain ⟨cs,hm,hb,hi⟩ := ActualRetainedAtlas.exists_manifold_with_charts hf hP hS ha eK hc
  let := cs
  let := hm
  refine ⟨cs,hm,?_,hb,hi⟩
  apply RetainedNativeBoundary.boundary_eq_of_local_dichotomy B
  intro q
  rcases hlocal q with ⟨hq,b,hsource,hzero⟩ | ⟨hq,i,hsource⟩
  · exact Or.inl ⟨hq,b.chart,hb b,hsource,hzero⟩
  · exact Or.inr ⟨hq,i.chart,hi i,hsource⟩

end IndexTheory.Index.ActualRetainedBoundaryLocus
#lint- only unusedArguments simpNF synTaut
