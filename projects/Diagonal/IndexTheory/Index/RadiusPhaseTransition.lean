import IndexTheory.Index.PhaseFiberTransition
import IndexTheory.Index.EquivariantRadiusPhaseChart
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadiusPhaseTransition
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open PhysicalPhaseTransition
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {D₁ D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
  {B₁ B₂ : ((F × ℝ) × ℝ) →L[ℝ] A × E}
  {h₁ : D₁.comp B₁=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ)}
  {h₂ : D₂.comp B₂=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ)}

/-- The full ambient parameter domain permits signed radius of either sign. -/
def domain (e : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ))) :
    Set (D₁.ker × ℝ) := {p | (p.1,((0,0),p.2)) ∈ e.target}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem isOpen_domain (e : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ))) :
    IsOpen (domain e) :=
  e.open_target.preimage (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

/-- The exact overlap is the previously proved actual fiber overlap at the
variable signed-radius value, on the full product parameter space. -/
def overlap (m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
    (e₂ : OpenPartialHomeomorph (A × E) (D₂.ker × ((F × ℝ) × ℝ))) : Set (D₁.ker × ℝ) :=
  {p | p.1 ∈ PhaseFiberTransition.overlap (0:E) m e₁ e₂ p.2}

/-- The tangential kernel coordinate changes by actual physical normalization;
the signed-radius coordinate is literally preserved. -/
def transition (m : E →L[ℂ] ℂ)
    (D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
    (B₂ : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (h₂ : D₂.comp B₂=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ))
    (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ))) :
    D₁.ker × ℝ → D₂.ker × ℝ :=
  fun p => (PhaseFiberTransition.transition (0:E) m D₂ B₂ h₂ e₁ p.2 p.1,p.2)

theorem isOpen_overlap (m : E →L[ℂ] ℂ)
    (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
    (e₂ : OpenPartialHomeomorph (A × E) (D₂.ker × ((F × ℝ) × ℝ)))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) : IsOpen (overlap m e₁ e₂) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hd := (isOpen_domain e₁).mem_nhds hp.1
  have hs := ((contDiffOn_radiusParametrization e₁ hei₁).contDiffAt hd).continuousAt
  have hm : ContinuousAt (fun q => m ((0:E)+(radiusParametrization e₁ q).2)) p :=
    m.continuous.continuousAt.comp (continuousAt_const.add hs.snd)
  have hn : ContinuousAt (fun q => normalize (0:E) m (radiusParametrization e₁ q)) p :=
    (normalize_contDiffAt (0:E) m (x:=radiusParametrization e₁ p) hp.2.1).continuousAt.comp hs
  exact inter_mem hd (inter_mem (hm.preimage_mem_nhds (isOpen_ne.mem_nhds hp.2.1))
    (hn.preimage_mem_nhds (e₂.open_source.mem_nhds hp.2.2)))

/-- Smoothness includes the variable radial direction, not only fixed-radius
fibers. It follows from the actual smooth inverse chart and normalization. -/
theorem contDiffOn_transition (m : E →L[ℂ] ℂ)
    (D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
    (B₂ : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (h₂ : D₂.comp B₂=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ))
    (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
    (e₂ : OpenPartialHomeomorph (A × E) (D₂.ker × ((F × ℝ) × ℝ)))
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target) :
    ContDiffOn ℝ ∞ (transition m D₂ B₂ h₂ e₁) (overlap m e₁ e₂) := by
  intro p hp
  have hs := (contDiffOn_radiusParametrization e₁ hei₁).contDiffAt
    ((isOpen_domain e₁).mem_nhds hp.1)
  exact (((kernelProjection D₂ B₂ h₂).contDiff.contDiffAt.comp p
    ((normalize_contDiffAt (0:E) m hp.2.1).comp p hs)).prodMk
      contDiffAt_snd).contDiffWithinAt

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] in
/-- Actual circle invariance preserves every signed-radius fiber of the SAME
projection and radius constant. -/
theorem level_invariant (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (η : ℝ) (z : Circle) (x : A × E) :
    (f (UniversalCircle4.shiftCircle (0:E) z x)=0 ∧
      radiusSq P (UniversalCircle4.shiftCircle (0:E) z x)-c=η) ↔
      (f x=0 ∧ radiusSq P x-c=η) := by
  simp only [radiusSq,hP z x,hf z x]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The radius equation is exactly the existing positive-phase fiber equation,
with signed radius as its second genuine invariant output. -/
theorem equation_eq (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (ℓ : E →L[ℂ] ℂ) :
    radiusPhaseEquation f ℓ P c=
      PhaseFiberTransition.phaseEquation f (fun x => radiusSq P x-c) (0:E) ℓ := by
  funext x
  simp only [radiusPhaseEquation,PhaseFiberTransition.phaseEquation,zero_add,
    RegularPhaseSlice.phaseFunctional_apply]

variable (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (ℓ m : E →L[ℂ] ℂ)
  (e₁ : OpenPartialHomeomorph (A × E) (D₁.ker × ((F × ℝ) × ℝ)))
  (e₂ : OpenPartialHomeomorph (A × E) (D₂.ker × ((F × ℝ) × ℝ)))
  (he₁ : (e₁ : (A × E) → D₁.ker × ((F × ℝ) × ℝ))=
    coordinateMap D₁ B₁ h₁ (radiusPhaseEquation f ℓ P c))
  (he₂ : (e₂ : (A × E) → D₂.ker × ((F × ℝ) × ℝ))=
    coordinateMap D₂ B₂ h₂ (radiusPhaseEquation f m P c))
  (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
  (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)

include he₁ he₂ hf hP in
/-- Exact normalized original representatives across distinct phase charts. -/
theorem parametrization_transition {p : D₁.ker × ℝ} (hp : p ∈ overlap m e₁ e₂) :
    radiusParametrization e₂ (transition m D₂ B₂ h₂ e₁ p)=
      normalize (0:E) m (radiusParametrization e₁ p) := by
  rw [equation_eq] at he₁ he₂
  exact PhaseFiberTransition.parametrization_transition f (fun x => radiusSq P x-c)
    (0:E) ℓ m e₁ e₂ he₁ he₂ p.2 (level_invariant f P c hf hP p.2) hp

include he₁ he₂ hf hP in
/-- Fiberwise inverse identities assemble to the actual ambient inverse map. -/
theorem transition_inverse
    (hpos₁ : e₁.source ⊆ {x | 0<(ℓ ((0:E)+x.2)).re})
    {p : D₁.ker × ℝ} (hp : p ∈ overlap m e₁ e₂) :
    transition ℓ D₁ B₁ h₁ e₂ (transition m D₂ B₂ h₂ e₁ p)=p := by
  rw [equation_eq] at he₁ he₂
  apply Prod.ext
  · exact PhaseFiberTransition.transition_inverse f (fun x => radiusSq P x-c)
      (0:E) ℓ m e₁ e₂ he₁ he₂ p.2 (level_invariant f P c hf hP p.2) hpos₁ hp
  · rfl

include he₁ he₂ hf hP in
/-- The full ambient overlap maps to the exact reverse ambient overlap. -/
theorem transition_mem_overlap
    (hpos₁ : e₁.source ⊆ {x | 0<(ℓ ((0:E)+x.2)).re})
    {p : D₁.ker × ℝ} (hp : p ∈ overlap m e₁ e₂) :
    transition m D₂ B₂ h₂ e₁ p ∈ overlap ℓ e₂ e₁ := by
  rw [equation_eq] at he₁ he₂
  exact PhaseFiberTransition.transition_mem_overlap f (fun x => radiusSq P x-c)
    (0:E) ℓ m e₁ e₂ he₁ he₂ p.2 (level_invariant f P c hf hP p.2) hpos₁ hp

include he₁ he₂ hf hP in
/-- Genuine smooth ambient overlap of distinct physical positive phases,
including the free signed radial variable and its exact unchanged coordinate. -/
def radiusTransition
    (hpos₁ : e₁.source ⊆ {x | 0<(ℓ ((0:E)+x.2)).re})
    (hpos₂ : e₂.source ⊆ {x | 0<(m ((0:E)+x.2)).re})
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) :
    OpenPartialHomeomorph (D₁.ker × ℝ) (D₂.ker × ℝ) where
  toFun := transition m D₂ B₂ h₂ e₁
  invFun := transition ℓ D₁ B₁ h₁ e₂
  source := overlap m e₁ e₂
  target := overlap ℓ e₂ e₁
  map_source' := fun _ hp => transition_mem_overlap f P c ℓ m e₁ e₂ he₁ he₂ hf hP hpos₁ hp
  map_target' := fun _ hp => transition_mem_overlap f P c m ℓ e₂ e₁ he₂ he₁ hf hP hpos₂ hp
  left_inv' := fun _ hp => transition_inverse f P c ℓ m e₁ e₂ he₁ he₂ hf hP hpos₁ hp
  right_inv' := fun _ hp => transition_inverse f P c m ℓ e₂ e₁ he₂ he₁ hf hP hpos₂ hp
  open_source := isOpen_overlap m e₁ e₂ hei₁
  open_target := isOpen_overlap ℓ e₂ e₁ hei₂
  continuousOn_toFun := (contDiffOn_transition m D₂ B₂ h₂ e₁ e₂ hei₁).continuousOn
  continuousOn_invFun := (contDiffOn_transition ℓ D₁ B₁ h₁ e₂ e₁ hei₂).continuousOn

/-- The ambient transition is smooth in both directions and preserves signed
radius on its entire domain of definition, including outside chart overlaps. -/
theorem radiusTransition_properties
    (hpos₁ : e₁.source ⊆ {x | 0<(ℓ ((0:E)+x.2)).re})
    (hpos₂ : e₂.source ⊆ {x | 0<(m ((0:E)+x.2)).re})
    (hei₁ : ContDiffOn ℝ ∞ e₁.symm e₁.target)
    (hei₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target) :
    let t := radiusTransition f P c ℓ m e₁ e₂ he₁ he₂ hf hP hpos₁ hpos₂ hei₁ hei₂
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (∀ p, (t p).2=p.2) ∧ (∀ q, (t.symm q).2=q.2) ∧
      ∀ p ∈ t.source, radiusParametrization e₂ (t p)=
        normalize (0:E) m (radiusParametrization e₁ p) :=
  ⟨contDiffOn_transition m D₂ B₂ h₂ e₁ e₂ hei₁,
   contDiffOn_transition ℓ D₁ B₁ h₁ e₂ e₁ hei₂,
   fun _ => rfl,fun _ => rfl,
   fun _ hp => parametrization_transition f P c ℓ m e₁ e₂ he₁ he₂ hf hP hp⟩

include he₁ he₂ hf hP in
/-- Three actual radius-phase coordinate changes obey the exact cocycle,
with the same signed radial coordinate throughout. -/
theorem transition_cocycle (n : E →L[ℂ] ℂ)
    (D₃ : (A × E) →L[ℝ] ((F × ℝ) × ℝ))
    (B₃ : ((F × ℝ) × ℝ) →L[ℝ] A × E)
    (h₃ : D₃.comp B₃=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ))
    {p : D₁.ker × ℝ} (hp : p ∈ overlap m e₁ e₂) :
    transition n D₃ B₃ h₃ e₂ (transition m D₂ B₂ h₂ e₁ p)=
      transition n D₃ B₃ h₃ e₁ p := by
  apply Prod.ext
  · change kernelProjection D₃ B₃ h₃
      (normalize (0:E) n (radiusParametrization e₂ (transition m D₂ B₂ h₂ e₁ p)))=_
    rw [parametrization_transition f P c ℓ m e₁ e₂ he₁ he₂ hf hP hp,
      normalize_normalize (0:E) n m (x:=radiusParametrization e₁ p) hp.2.1]
    rfl
  · rfl

end IndexTheory.Index.RadiusPhaseTransition
#lint- only unusedArguments simpNF synTaut
