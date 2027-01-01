import IndexTheory.Index.PositivePhaseFiberChart
import IndexTheory.Index.PhysicalPhaseTransition
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhaseFiberTransition
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet CirclePhaseSlice PhysicalPhaseTransition

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual joint equation for one positive physical phase choice. -/
def phaseEquation (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) (x : P × E) : (F × ℝ) × Z :=
  ((f x,(ℓ (u+x.2)).im),g x)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Normalization preserves the same physical equation fiber and imposes the
new positive real phase; no equation on a surrogate carrier is used. -/
theorem normalize_equation (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) (η : Z)
    (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))
    {x : P × E} (hx : ℓ (u+x.2)≠0) (hf : f x=0) (hg : g x=η) :
    phaseEquation f g u ℓ (normalize u ℓ x)=((0,0),η) ∧
      u+(normalize u ℓ x).2 ∈ sliceSet ℓ := by
  have hs := (normalize_mem {y : P × E | f y=0 ∧ g y=η} u ℓ hS hx).mpr ⟨hf,hg⟩
  have hp : u+(normalize u ℓ x).2 ∈ sliceSet ℓ := by
    change u+(normalizeScalar ℓ (u+x.2)-u) ∈ sliceSet ℓ
    have he : u+(normalizeScalar ℓ (u+x.2)-u)=normalizeScalar ℓ (u+x.2) := by abel
    rw [he]
    exact normalizeScalar_mem_sliceSet ℓ hx
  exact ⟨Prod.ext (Prod.ext hs.1 hp.1) hs.2,hp⟩

variable {D₁ D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z)}
  {R₁ R₂ : ((F × ℝ) × Z) →L[ℝ] P × E}
  {h₁ : D₁.comp R₁=ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  {h₂ : D₂.comp R₂=ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}

/-- The exact kernel-coordinate change uses the new positive representative. -/
def transition (u : E) (m : E →L[ℂ] ℂ)
    (D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z))
    (R₂ : ((F × ℝ) × Z) →L[ℝ] P × E)
    (h₂ : D₂.comp R₂=ContinuousLinearMap.id ℝ ((F × ℝ) × Z))
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z))) (η : Z) :
    D₁.ker → D₂.ker :=
  fun v => kernelProjection D₂ R₂ h₂ (normalize u m (parametrization e₁ ((0,0),η) v))

/-- Exact overlap: first chart domain, nonzero second phase, and normalized
representative in the second actual ambient chart source. -/
def overlap (u : E) (m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
    (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z))) (η : Z) :
    Set D₁.ker :=
  {v | v ∈ parameterDomain e₁ ((0,0),η) ∧
    m (u+(parametrization e₁ ((0,0),η) v).2)≠0 ∧
    normalize u m (parametrization e₁ ((0,0),η) v) ∈ e₂.source}

theorem isOpen_overlap (u : E) (m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
    (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) (η : Z) :
    IsOpen (overlap u m e₁ e₂ η) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hd := (isOpen_parameterDomain e₁ ((0,0),η)).mem_nhds hv.1
  have hp := ((contDiffOn_parametrization e₁ hei₁ ((0,0),η)).contDiffAt hd).continuousAt
  have hm : ContinuousAt (fun w => m (u+(parametrization e₁ ((0,0),η) w).2)) v :=
    m.continuous.continuousAt.comp (continuousAt_const.add hp.snd)
  have hn := (normalize_contDiffAt u m hv.2.1).continuousAt.comp hp
  exact inter_mem hd (inter_mem (hm.preimage_mem_nhds (isOpen_ne.mem_nhds hv.2.1))
    (hn.preimage_mem_nhds (e₂.open_source.mem_nhds hv.2.2)))

/-- Both chart kernels retain their inherited norms. The normalization formula
is smooth on the complete exact overlap. -/
theorem contDiffOn_transition (u : E) (m : E →L[ℂ] ℂ)
    (D₂ : (P × E) →L[ℝ] ((F × ℝ) × Z))
    (R₂ : ((F × ℝ) × Z) →L[ℝ] P × E)
    (h₂ : D₂.comp R₂=ContinuousLinearMap.id ℝ ((F × ℝ) × Z))
    (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
    (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) (η : Z) :
    ContDiffOn ℝ ∞ (transition u m D₂ R₂ h₂ e₁ η) (overlap u m e₁ e₂ η) := by
  intro v hv
  have hp := (contDiffOn_parametrization e₁ hei₁ ((0,0),η)).contDiffAt
    ((isOpen_parameterDomain e₁ ((0,0),η)).mem_nhds hv.1)
  exact ((kernelProjection D₂ R₂ h₂).contDiff.contDiffAt.comp v
    ((normalize_contDiffAt u m hv.2.1).comp v hp)).contDiffWithinAt

variable (f : P × E → F) (g : P × E → Z) (u : E) (ℓ m : E →L[ℂ] ℂ)
  (e₁ : OpenPartialHomeomorph (P × E) (D₁.ker × ((F × ℝ) × Z)))
  (e₂ : OpenPartialHomeomorph (P × E) (D₂.ker × ((F × ℝ) × Z)))
  (he₁ : (e₁ : (P × E) → D₁.ker × ((F × ℝ) × Z))=
    coordinateMap D₁ R₁ h₁ (phaseEquation f g u ℓ))
  (he₂ : (e₂ : (P × E) → D₂.ker × ((F × ℝ) × Z))=
    coordinateMap D₂ R₂ h₂ (phaseEquation f g u m))
  (η : Z)
  (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
    g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η))

omit [IsScalarTower ℝ ℂ E] in
include he₁ hS in
/-- The normalized representative solves exactly the second joint level. -/
theorem normalized_parametrization_equation {v : D₁.ker}
    (hv : v ∈ overlap u m e₁ e₂ η) :
    phaseEquation f g u m (normalize u m (parametrization e₁ ((0,0),η) v))=((0,0),η) := by
  have hp := parametrization_equation e₁ he₁ ((0,0),η) hv.1
  exact (normalize_equation f g u m η hS hv.2.1
    (congrArg (fun y => y.1.1) hp) (congrArg Prod.snd hp)).1

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- Coordinates after normalization belong to the genuine second parameter domain. -/
theorem transition_mem {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    transition u m D₂ R₂ h₂ e₁ η v ∈ parameterDomain e₂ ((0,0),η) := by
  have hm := e₂.map_source hv.2.2
  rw [he₂] at hm
  change (kernelProjection D₂ R₂ h₂ (normalize u m (parametrization e₁ ((0,0),η) v)),
    phaseEquation f g u m (normalize u m (parametrization e₁ ((0,0),η) v))) ∈ e₂.target at hm
  rw [normalized_parametrization_equation f g u ℓ m e₁ e₂ he₁ η hS hv] at hm
  exact hm

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- Exact change of representative, not an abstract homeomorphism of fibers. -/
theorem parametrization_transition {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    parametrization e₂ ((0,0),η) (transition u m D₂ R₂ h₂ e₁ η v)=
      normalize u m (parametrization e₁ ((0,0),η) v) :=
  parametrization_kernelProjection e₂ he₂ hv.2.2
    (normalized_parametrization_equation f g u ℓ m e₁ e₂ he₁ η hS hv)

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- Reconstructed representatives differ by the explicitly determined genuine
physical circle action, so this coordinate change preserves the same orbit. -/
theorem parametrization_transition_eq_shift {v : D₁.ker}
    (hv : v ∈ overlap u m e₁ e₂ η) :
    parametrization e₂ ((0,0),η) (transition u m D₂ R₂ h₂ e₁ η v)=
      UniversalCircle4.shiftCircle u
        (phase ⟨m (u+(parametrization e₁ ((0,0),η) v).2),hv.2.1⟩)⁻¹
        (parametrization e₁ ((0,0),η) v) := by
  exact (parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hv).trans
    (normalize_eq_shift u m hv.2.1)

omit [IsScalarTower ℝ ℂ E] in
include he₁ in
/-- Positive phase of the first chart gives the first functional nonzero. -/
theorem parametrization_phase
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    {v : D₁.ker} (hv : v ∈ parameterDomain e₁ ((0,0),η)) :
    u+(parametrization e₁ ((0,0),η) v).2 ∈ sliceSet ℓ := by
  have hp := parametrization_equation e₁ he₁ ((0,0),η) hv
  exact ⟨congrArg (fun y => y.1.2) hp,hpos₁ (e₁.map_target hv)⟩

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- Normalizing back recovers the actual first representative on the whole overlap. -/
theorem normalized_parametrization_transition
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    normalize u ℓ (parametrization e₂ ((0,0),η) (transition u m D₂ R₂ h₂ e₁ η v))=
      parametrization e₁ ((0,0),η) v := by
  rw [parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hv,
    normalize_normalize u ℓ m hv.2.1,
    normalize_eq_self u ℓ (parametrization_phase f g u ℓ e₁ he₁ η hpos₁ hv.1)]

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- The two exact transitions are inverses in the original inherited kernel spaces. -/
theorem transition_inverse
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    transition u ℓ D₁ R₁ h₁ e₂ η (transition u m D₂ R₂ h₂ e₁ η v)=v := by
  change kernelProjection D₁ R₁ h₁
    (normalize u ℓ (parametrization e₂ ((0,0),η) (transition u m D₂ R₂ h₂ e₁ η v)))=v
  rw [normalized_parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hpos₁ hv]
  exact kernelProjection_parametrization e₁ he₁ ((0,0),η) hv.1

omit [IsScalarTower ℝ ℂ E] in
include he₁ he₂ hS in
/-- The full exact overlap maps to the reverse exact overlap. -/
theorem transition_mem_overlap
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    {v : D₁.ker} (hv : v ∈ overlap u m e₁ e₂ η) :
    transition u m D₂ R₂ h₂ e₁ η v ∈ overlap u ℓ e₂ e₁ η := by
  refine ⟨transition_mem f g u ℓ m e₁ e₂ he₁ he₂ η hS hv,?_,?_⟩
  · rw [parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hv]
    apply (functional_normalize_ne_zero_iff u ℓ m hv.2.1).mpr
    exact sliceSet_subset_chartSet ℓ (parametrization_phase f g u ℓ e₁ he₁ η hpos₁ hv.1)
  · rw [normalized_parametrization_transition f g u ℓ m e₁ e₂ he₁ he₂ η hS hpos₁ hv]
    exact e₁.map_target hv.1

include he₁ he₂ hS in
/-- A genuine local homeomorphism between different positive-phase regular
fiber coordinates, with the exact source and target overlaps. -/
def phaseTransition
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    (hpos₂ : e₂.source ⊆ {x | 0 < (m (u+x.2)).re})
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) :
    OpenPartialHomeomorph D₁.ker D₂.ker where
  toFun := transition u m D₂ R₂ h₂ e₁ η
  invFun := transition u ℓ D₁ R₁ h₁ e₂ η
  source := overlap u m e₁ e₂ η
  target := overlap u ℓ e₂ e₁ η
  map_source' := fun _ hv => transition_mem_overlap f g u ℓ m e₁ e₂ he₁ he₂ η hS hpos₁ hv
  map_target' := fun _ hv => transition_mem_overlap f g u m ℓ e₂ e₁ he₂ he₁ η hS hpos₂ hv
  left_inv' := fun _ hv => transition_inverse f g u ℓ m e₁ e₂ he₁ he₂ η hS hpos₁ hv
  right_inv' := fun _ hv => transition_inverse f g u m ℓ e₂ e₁ he₂ he₁ η hS hpos₂ hv
  open_source := isOpen_overlap u m e₁ e₂ hei₁ η
  open_target := isOpen_overlap u ℓ e₂ e₁ hei₂ η
  continuousOn_toFun := (contDiffOn_transition u m D₂ R₂ h₂ e₁ e₂ hei₁ η).continuousOn
  continuousOn_invFun := (contDiffOn_transition u ℓ D₁ R₁ h₁ e₂ e₁ hei₂ η).continuousOn

/-- Both directions of the actual different-phase chart change are smooth. -/
theorem phaseTransition_smooth
    (hpos₁ : e₁.source ⊆ {x | 0 < (ℓ (u+x.2)).re})
    (hpos₂ : e₂.source ⊆ {x | 0 < (m (u+x.2)).re})
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) :
    let t := phaseTransition f g u ℓ m e₁ e₂ he₁ he₂ η hS hpos₁ hpos₂ hei₁ hei₂
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target :=
  ⟨contDiffOn_transition u m D₂ R₂ h₂ e₁ e₂ hei₁ η,
    contDiffOn_transition u ℓ D₁ R₁ h₁ e₂ e₁ hei₂ η⟩

end IndexTheory.Index.PhaseFiberTransition
#lint- only unusedArguments simpNF synTaut
