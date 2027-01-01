import IndexTheory.Index.ActualRetainedAtlas

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedAtlasFromLocalData
open Set Topology
open scoped ContDiff
open ActualRetainedAtlas FixedBoundaryModel
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The analytic local charts at every actual retained representative produce
both the quotient cover and every compatibility premise internally. The local
chart alternative is supplied by the SAME-graph frontier/interior dichotomy.
Original subtype and orbit topologies, maximum product norms and exact radius
are preserved. Orientation and global geometric producers remain separate. -/
theorem exists_manifold_from_local_charts
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (S : Set (A × E))
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (eK : K ≃ₗᵢ[ℝ] H)
    (act : MulAction Circle S) (hc : @ContinuousSMul Circle S act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (n : ℕ)
    (hlocal : ∀ x : S,
      (∃ (ℓ : E →L[ℂ] ℂ) (D : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
        (C : RadiusBoundaryChartData.Data f ℓ P c S D),
        Nonempty (D.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
        x.val ∈ C.chart.source ∧ x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) ∨
      (∃ (ℓ : E →L[ℂ] ℂ) (J : (A × E) →L[ℝ] (F × ℝ))
        (I : InteriorRetainedChartData.Data f ℓ S J),
        Nonempty (J.ker ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ)) ∧
        x.val ∈ I.chart.source ∧ x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ)) :
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n)))
      (UniversalCircleQuotient4.orbitQuotient act),
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin n) × ℝ) _ _
        (Halfspace (EuclideanSpace ℝ (Fin n))) _
        (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞
        (UniversalCircleQuotient4.orbitQuotient act) _ cs := by
  apply ActualRetainedAtlas.exists_manifold hf hP hS ha eK
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    rcases hlocal x with ⟨ℓ,D,C,⟨u⟩,hx,hphase⟩ | ⟨ℓ,J,I,⟨u⟩,hx,hphase⟩
    · obtain ⟨qC,hC⟩ := C.exists_spec hS act hc ha x hx hphase
      refine Or.inl ⟨⟨ℓ,D,C,u,qC,hC⟩,?_⟩
      change @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ qC.source
      rw [hC.1]
      exact ⟨x,⟨hx,hphase⟩,rfl⟩
    · obtain ⟨qI,hI⟩ := I.exists_spec hS act hc ha x hx hphase
      refine Or.inr ⟨⟨ℓ,J,I,u,qI,hI⟩,?_⟩
      change @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ qI.source
      rw [hI.1]
      exact ⟨x,⟨hx,hphase⟩,rfl⟩

end IndexTheory.Index.RetainedAtlasFromLocalData
#lint- only unusedArguments simpNF synTaut
