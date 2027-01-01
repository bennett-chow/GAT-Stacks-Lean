import IndexTheory.Index.PhysicalAmbientQuotientManifold

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.PhysicalAmbientProjectionFormula
open Set Topology RegularPhaseSlice CirclePhaseSlice PhysicalOpenPhaseDomain
open PhysicalOpenPhaseChart OrbitPrincipalFiber
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Normalize the physical spinor of an arbitrary original configuration,
without assuming that the original point already lies in a phase slice. -/
theorem restore_original (u : E) (l : E →L[ℂ] ℂ) (hl : l≠0)
    (x : P × E) (hx : l (u+x.2)≠0) :
    UniversalCircle4.shiftCircle u (phase ⟨l (u+x.2),hx⟩)
      (realization u l (PhysicalPhaseNormalization.normalize l hl (x.1,u+x.2)))=x := by
  apply Prod.ext
  · change (PhysicalPhaseNormalization.normalize l hl (x.1,u+x.2)).val.1=x.1
    rw [PhysicalPhaseNormalization.normalize_original]
  · change ((phase ⟨l (u+x.2),hx⟩ : Circle):ℂ) •
      (u+((PhysicalPhaseNormalization.normalize l hl (x.1,u+x.2)).val.2-u))-u=x.2
    rw [PhysicalPhaseNormalization.normalize_original]
    have he : u+(normalizeScalar l (u+x.2)-u)=normalizeScalar l (u+x.2) := by abel
    rw [he]
    calc
      _ = (u+x.2)-u := congrArg (fun v => v-u) (phase_smul_normalizeScalar l hx)
      _ = x.2 := by abel

/-- Every actual original representative in the full functional patch gives
a point of the genuine positive phase domain. -/
theorem normalize_mem_domain (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (l : E →L[ℂ] ℂ) (hl : l≠0) (x : S) (hx : l (u+x.val.2)≠0) :
    PhysicalPhaseNormalization.normalize l hl (x.val.1,u+x.val.2) ∈ domain S u l := by
  refine ⟨?_,?_⟩
  · apply (hS (phase ⟨l (u+x.val.2),hx⟩) _).mp
    rw [restore_original u l hl x.val hx]
    exact x.property
  · rw [PhysicalPhaseNormalization.normalize_original]
    change 0<(l (normalizeScalar l (u+x.val.2))).re
    rw [functional_normalizeScalar l hx]
    exact norm_pos_iff.mpr hx

/-- The actual quotient chart of an arbitrary original representative is
exactly its physical phase normalization, on the entire functional patch. -/
theorem chart_projection (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (hopen : IsOpen S) (l : E →L[ℂ] ℂ) (hl : l≠0)
    [Nonempty (domain S u l)] (x : S) (hx : l (u+x.val.2)≠0) :
    chart S u hS a hc ha l hopen (projection x)=
      PhysicalPhaseNormalization.normalize l hl (x.val.1,u+x.val.2) := by
  let v := PhysicalPhaseNormalization.normalize l hl (x.val.1,u+x.val.2)
  have hv : v ∈ domain S u l := normalize_mem_domain S u hS l hl x hx
  let y : S := ⟨realization u l v,hv.1⟩
  have he : phase ⟨l (u+x.val.2),hx⟩ • y=x := by
    apply Subtype.ext
    rw [ha]
    exact restore_original u l hl x.val hx
  calc
    chart S u hS a hc ha l hopen (projection x)=
        chart S u hS a hc ha l hopen (projection y) := by rw [← he,projection_smul]
    _ = v := chart_apply S u hS a hc ha l hopen ⟨v,hv⟩

end IndexTheory.Index.PhysicalAmbientProjectionFormula
#lint- only unusedArguments simpNF synTaut
