import IndexTheory.SpinCIndex.IntegratedRemainder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable patching of the same local families

Choose the first member of a countable measurable cover. Finite compact centre
families are a special case, after enumeration and extension by empty sets.
The same choice applies to all coefficients, times and both chiralities.
Local continuity of scalar traces gives measurability independently of any
curvature formula. No global smooth frame or smooth choice of centre is needed.
-/

noncomputable section
open MeasureTheory Set

namespace IndexTheory.SpinCIndex

variable {X : Type*} {V : X → Type*}

/-- Patch actual dependent values using the first set containing the point.
The choice depends only on the cover, not on the values being patched. -/
def coverPatch (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (f : ℕ → ∀ x, V x) (x : X) : V x := by
  classical
  exact f (Nat.find (hcover x)) x

/-- Every property valid on each local domain survives this same patching.
In particular uniform bounds and pointwise original-operator identities survive. -/
theorem coverPatch_property
    (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (f : ℕ → ∀ x, V x) (P : ∀ x, V x → Prop)
    (hf : ∀ i x, x ∈ K i → P x (f i x)) (x : X) :
    P x (coverPatch K hcover f x) := by
  classical
  exact hf _ x (Nat.find_spec (hcover x))

section Measurable
variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Local continuous scalar values on a measurable cover give a measurable
patched function. No equality on overlaps or curvature identification is used. -/
theorem measurable_coverPatch_of_continuousOn
    (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (hK : ∀ i, MeasurableSet (K i))
    (f : ℕ → X → ℝ) (hf : ∀ i, ContinuousOn (f i) (K i)) :
    Measurable (coverPatch K hcover f) := by
  classical
  have hg : ∀ i, Measurable ((K i).piecewise (f i) (fun _ => 0)) :=
    fun i => (hf i).measurable_piecewise continuousOn_const (hK i)
  have h := Measurable.find (p := fun i x => x ∈ K i) hg hK hcover
  convert h using 1
  funext x
  simp only [coverPatch, piecewise_eq_of_mem _ _ _ (Nat.find_spec (hcover x))]

variable {Ep Em : X → Type*}
  [∀ x, NormedAddCommGroup (Ep x)] [∀ x, InnerProductSpace ℂ (Ep x)]
  [∀ x, FiniteDimensional ℂ (Ep x)]
  [∀ x, NormedAddCommGroup (Em x)] [∀ x, InnerProductSpace ℂ (Em x)]
  [∀ x, FiniteDimensional ℂ (Em x)]

/-- The actual real complex supertrace of both patched chiral fields is
measurable when each local scalar trace is continuous on its centre set. -/
theorem measurable_fiberSupertrace_coverPatch
    (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (hK : ∀ i, MeasurableSet (K i))
    (Tp : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (Tm : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (htrace : ∀ i, ContinuousOn (fiberSupertrace (Tp i) (Tm i)) (K i)) :
    Measurable (fiberSupertrace (coverPatch K hcover Tp) (coverPatch K hcover Tm)) :=
  measurable_coverPatch_of_continuousOn K hcover hK
    (fun i => fiberSupertrace (Tp i) (Tm i)) htrace

/-- Subtracting patched local coefficients from the SAME measurable kernel
trace gives a measurable remainder. No smoothness or curvature formula for
the globally selected coefficient field is assumed. -/
theorem aestronglyMeasurable_fiberSupertrace_sub_coverPatch
    (μ : Measure X)
    (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (hK : ∀ i, MeasurableSet (K i))
    (Ap : ∀ x, Ep x →L[ℂ] Ep x) (Am : ∀ x, Em x →L[ℂ] Em x)
    (hA : AEStronglyMeasurable (fiberSupertrace Ap Am) μ)
    (Tp : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (Tm : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (htrace : ∀ i, ContinuousOn (fiberSupertrace (Tp i) (Tm i)) (K i)) :
    AEStronglyMeasurable
      (fiberSupertrace (Ap - coverPatch K hcover Tp) (Am - coverPatch K hcover Tm)) μ := by
  have heq : fiberSupertrace (Ap - coverPatch K hcover Tp) (Am - coverPatch K hcover Tm) =
      fiberSupertrace Ap Am - fiberSupertrace (coverPatch K hcover Tp) (coverPatch K hcover Tm) := by
    funext x
    simp only [fiberSupertrace, Pi.sub_apply, map_sub, Complex.sub_re]
    ring
  rw [heq]
  exact hA.sub
    (measurable_fiberSupertrace_coverPatch K hcover hK Tp Tm htrace).aestronglyMeasurable

/-- A finite-volume integral bound for the SAME patched original chiral fields.
Measurability is derived from the local traces, not supplied as an unexplained
consequence of the uniform bound or of the later curvature formula. -/
theorem integrable_fiberSupertrace_coverPatch
    (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℕ → Set X) (hcover : ∀ x, ∃ i, x ∈ K i)
    (hK : ∀ i, MeasurableSet (K i))
    (Tp : ℕ → ∀ x, Ep x →L[ℂ] Ep x) (Tm : ℕ → ∀ x, Em x →L[ℂ] Em x)
    (htrace : ∀ i, ContinuousOn (fiberSupertrace (Tp i) (Tm i)) (K i))
    (np nm : ℕ) (hp : ∀ x, Module.finrank ℂ (Ep x) = np)
    (hm : ∀ x, Module.finrank ℂ (Em x) = nm)
    {B : ℝ} (hTp : ∀ i x, x ∈ K i → ‖Tp i x‖ ≤ B)
    (hTm : ∀ i x, x ∈ K i → ‖Tm i x‖ ≤ B) :
    Integrable (fiberSupertrace (coverPatch K hcover Tp) (coverPatch K hcover Tm)) μ ∧
      |∫ x, fiberSupertrace (coverPatch K hcover Tp) (coverPatch K hcover Tm) x ∂μ| ≤
        (np + nm : ℕ) * B * μ.real univ := by
  apply integrable_fiberSupertrace_and_integral_bound μ _ _ np nm hp hm
  · exact coverPatch_property K hcover Tp (fun _ T => ‖T‖ ≤ B) hTp
  · exact coverPatch_property K hcover Tm (fun _ T => ‖T‖ ≤ B) hTm
  · exact (measurable_fiberSupertrace_coverPatch K hcover hK Tp Tm htrace).aestronglyMeasurable

end Measurable
end IndexTheory.SpinCIndex
