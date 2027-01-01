import IndexTheory.Index.OrbitPrincipalFiber

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CircleCoordinatePrincipal
open Set Topology Bundle
open OrbitPrincipalFiber
open IndexTheory.Donaldson.ComplexHopfAtlas (phase phase_mul continuousOn_phase)
variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)

/-- The actual quotient patch on which a weight-one coordinate is nonzero. -/
def chartDomain (i : ι) : Set (QuotientBase (X := X)) := {q | coordinate i q.out≠0}

omit [ContinuousSMul Circle X] in
include heq in
theorem projection_mem_chartDomain (i : ι) (x : X) :
    projection x ∈ chartDomain coordinate i ↔ coordinate i x≠0 := by
  obtain ⟨z,hz⟩ := Quotient.exact (Quotient.out_eq (projection x))
  change coordinate i (projection x).out≠0 ↔ _
  rw [← hz,heq]
  rw [mul_ne_zero_iff]
  exact ⟨fun h => h.2,fun h => ⟨z.coe_ne_zero,h⟩⟩

omit [ContinuousSMul Circle X] in
include heq in
theorem isOpen_chartDomain (i : ι) : IsOpen (chartDomain coordinate i) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have h : projection ⁻¹' chartDomain coordinate i={x | coordinate i x≠0} := by
    ext x
    exact projection_mem_chartDomain coordinate heq i x
  change IsOpen (projection ⁻¹' chartDomain coordinate i)
  rw [h]
  exact isOpen_ne.preimage (coordinate i).continuous

/-- Actual original points, normalized by the inverse physical phase. -/
def phaseSlice (i : ι) (x : X) : X := (phase (coordinate i x))⁻¹ • x

omit [ContinuousSMul Circle X] in
theorem projection_phaseSlice (i : ι) (x : X) : projection (phaseSlice coordinate i x)=projection x :=
  projection_smul _ _

omit [ContinuousSMul Circle X] in
include heq in
theorem phaseSlice_smul (i : ι) (z : Circle) (x : X) (hx : coordinate i x≠0) :
    phaseSlice coordinate i (z • x)=phaseSlice coordinate i x := by
  simp only [phaseSlice,heq,phase_mul z hx,mul_inv_rev,smul_smul,inv_mul_cancel_right]

/-- A total section; only its restriction to the actual coordinate patch is
continuous. The orbit representative choice has no effect there. -/
def localSection (i : ι) (q : QuotientBase (X := X)) : X := phaseSlice coordinate i q.out

omit [ContinuousSMul Circle X] in
theorem projection_localSection (i : ι) (q : QuotientBase (X := X)) :
    projection (localSection coordinate i q)=q :=
  (projection_phaseSlice coordinate i q.out).trans (Quotient.out_eq q)

omit [ContinuousSMul Circle X] in
include heq in
theorem localSection_projection (i : ι) (x : X) (hx : coordinate i x≠0) :
    localSection coordinate i (projection x)=phaseSlice coordinate i x := by
  obtain ⟨z,hz⟩ := Quotient.exact (Quotient.out_eq (projection x))
  rw [localSection,← hz]
  exact phaseSlice_smul coordinate heq i z x hx

include heq in
theorem continuousOn_phaseSlice (i : ι) :
    ContinuousOn (phaseSlice coordinate i) (projection ⁻¹' chartDomain coordinate i) := by
  have h := continuousOn_phase.comp (coordinate i).continuous.continuousOn
    (fun x hx => (projection_mem_chartDomain coordinate heq i x).mp hx)
  exact h.inv.smul continuousOn_id

include heq in
theorem continuousOn_localSection (i : ι) :
    ContinuousOn (localSection coordinate i) (chartDomain coordinate i) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (isQuotientMap_quotient_mk'.restrictPreimage_isOpen (isOpen_chartDomain coordinate heq i)).continuous_iff.mpr
  have h : (chartDomain coordinate i).domRestrict (localSection coordinate i) ∘
      (chartDomain coordinate i).restrictPreimage projection=
      (projection ⁻¹' chartDomain coordinate i).domRestrict (phaseSlice coordinate i) := by
    funext x
    exact localSection_projection coordinate heq i x
      ((projection_mem_chartDomain coordinate heq i x).mp x.property)
  change Continuous ((chartDomain coordinate i).domRestrict (localSection coordinate i) ∘
    (chartDomain coordinate i).restrictPreimage projection)
  rw [h]
  exact (continuousOn_phaseSlice coordinate heq i).domRestrict

omit [ContinuousSMul Circle X] in
include heq in
theorem phase_localSection (i : ι) (q : QuotientBase (X := X))
    (hq : q ∈ chartDomain coordinate i) : phase (coordinate i (localSection coordinate i q))=1 := by
  change phase (coordinate i ((phase (coordinate i q.out))⁻¹ • q.out))=1
  rw [heq]
  exact (phase_mul _ hq).trans (inv_mul_cancel _)

omit [ContinuousSMul Circle X] in
include heq in
theorem phase_smul_localSection (i : ι) (q : QuotientBase (X := X))
    (hq : q ∈ chartDomain coordinate i) (z : Circle) :
    phase (coordinate i (z • localSection coordinate i q))=z := by
  rw [heq]
  have hn : coordinate i (localSection coordinate i q)≠0 :=
    (projection_mem_chartDomain coordinate heq i _).mp (by rwa [projection_localSection])
  simpa [phase_localSection coordinate heq i q hq] using phase_mul z hn

/-- Standard local bundle trivializations of the ORIGINAL orbit projection,
with exact source, target, inverse representative and equivariance. -/
def trivialization (i : ι) : Bundle.Trivialization Circle (projection (X := X)) where
  toFun x := (projection x,phase (coordinate i x))
  invFun qz := qz.2 • localSection coordinate i qz.1
  source := projection ⁻¹' chartDomain coordinate i
  target := chartDomain coordinate i ×ˢ univ
  map_source' x hx := ⟨hx,mem_univ _⟩
  map_target' qz hqz := by
    change projection (qz.2 • localSection coordinate i qz.1) ∈ chartDomain coordinate i
    rw [projection_smul,projection_localSection]
    exact hqz.1
  left_inv' x hx := by
    rw [localSection_projection coordinate heq i x ((projection_mem_chartDomain coordinate heq i x).mp hx)]
    exact smul_inv_smul _ _
  right_inv' qz hqz := Prod.ext
    ((projection_smul _ _).trans (projection_localSection coordinate i qz.1))
    (phase_smul_localSection coordinate heq i qz.1 hqz.1 qz.2)
  open_source := (isOpen_chartDomain coordinate heq i).preimage continuous_quot_mk
  open_target := (isOpen_chartDomain coordinate heq i).prod isOpen_univ
  continuousOn_toFun := continuous_quot_mk.continuousOn.prodMk
    (continuousOn_phase.comp (coordinate i).continuous.continuousOn
      (fun x hx => (projection_mem_chartDomain coordinate heq i x).mp hx))
  continuousOn_invFun := continuousOn_snd.smul
    ((continuousOn_localSection coordinate heq i).comp continuousOn_fst (fun _ hx => hx.1))
  baseSet := chartDomain coordinate i
  open_baseSet := isOpen_chartDomain coordinate heq i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp] theorem trivialization_baseSet (i : ι) :
    (trivialization coordinate heq i).baseSet=chartDomain coordinate i := rfl

include heq in
theorem trivialization_equivariant (i : ι) (z : Circle) (x : X)
    (hx : x ∈ (trivialization coordinate heq i).source) :
    (trivialization coordinate heq i (z • x)).2=z*(trivialization coordinate heq i x).2 := by
  change phase (coordinate i (z • x))=z*phase (coordinate i x)
  rw [heq]
  exact phase_mul z ((projection_mem_chartDomain coordinate heq i x).mp hx)

end IndexTheory.Index.CircleCoordinatePrincipal
#lint- only unusedArguments simpNF synTaut
