/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFactorGeometry
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Comp

/-! # The projected transition kernel at the exact zero section -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

/-- Only the actual projected transition law is assumed independent of the
real pole coordinate. No joint Gaussian distribution is asserted. -/
def ClosedLineFactorProjectedIndependence : Prop :=
  ∀ s t (hst : s ≤ t) (x : X t) (z : ℝ),
    (P.kernel s t hst (e t (WithLp.toLp 2 (x,z)))).map (closedLineFactorProjection P X e s) =
      (P.kernel s t hst (closedLineFactorZero P X e t x)).map
        (closedLineFactorProjection P X e s)

/-- A real measurable kernel, not merely a family of probability measures. -/
def closedLineFactorKernel (s t : I) (hst : s ≤ t) : Kernel (X t) (X s) :=
  ((P.kernel s t hst).map (closedLineFactorProjection P X e s)).comap
    (closedLineFactorZero P X e t) (closedLineFactorZero_isometry P X e t).continuous.measurable

@[simp] theorem closedLineFactorKernel_apply (s t : I) (hst : s ≤ t) (x : X t) :
    closedLineFactorKernel P X e s t hst x =
      (P.kernel s t hst (closedLineFactorZero P X e t x)).map
        (closedLineFactorProjection P X e s) := by
  rw [closedLineFactorKernel,Kernel.comap_apply,Kernel.map_apply _
    (closedLineFactorProjection_lipschitz P X e s).continuous.measurable]

theorem closedLineFactorKernel_markov (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (closedLineFactorKernel P X e s t hst) := by
  let := Kernel.IsMarkovKernel.map (P.kernel s t hst)
    (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
  exact Kernel.IsMarkovKernel.comap _ (closedLineFactorZero_isometry P X e t).continuous.measurable

/-- The factor seed is exactly the original x, including equal-time transitions. -/
theorem closedLineFactorKernel_refl (t : I) :
    closedLineFactorKernel P X e t t le_rfl = Kernel.id := by
  ext x
  rw [closedLineFactorKernel_apply,P.kernel_refl,Kernel.id_apply,Measure.map_dirac'
    (closedLineFactorProjection_lipschitz P X e t).continuous.measurable,
    closedLineFactorProjection_zero,Kernel.id_apply]

/-- Projected independence identifies the factor row at every actual pole,
not only at poles on the zero section. -/
theorem closedLineFactor_projected_row (hind : ClosedLineFactorProjectedIndependence P X e)
    (s t : I) (hst : s ≤ t) (y : P.Slice t) :
    (P.kernel s t hst y).map (closedLineFactorProjection P X e s) =
      closedLineFactorKernel P X e s t hst (closedLineFactorProjection P X e t y) := by
  obtain ⟨v,rfl⟩ := (e t).surjective y
  simpa only [closedLineFactorKernel_apply,closedLineFactorProjection,
    IsometryEquiv.symm_apply_apply] using hind s t hst v.ofLp.1 v.ofLp.2

/-- Reproduction follows from original kernel reproduction and the actual
projected-row law. No factor composition law is supplied as input. -/
theorem closedLineFactorKernel_comp (hind : ClosedLineFactorProjectedIndependence P X e)
    (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    (closedLineFactorKernel P X e r s hrs) ∘ₖ (closedLineFactorKernel P X e s t hst) =
      closedLineFactorKernel P X e r t (hrs.trans hst) := by
  let := closedLineFactorKernel_markov P X e r s hrs
  let := closedLineFactorKernel_markov P X e s t hst
  ext x B hB
  have hπr := (closedLineFactorProjection_lipschitz P X e r).continuous.measurable
  have hπs := (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
  calc
    _ = ∫⁻ y, closedLineFactorKernel P X e r s hrs y B
        ∂closedLineFactorKernel P X e s t hst x := Kernel.comp_apply' _ _ _ hB
    _ = ∫⁻ y, closedLineFactorKernel P X e r s hrs (closedLineFactorProjection P X e s y) B
        ∂P.kernel s t hst (closedLineFactorZero P X e t x) := by
      rw [closedLineFactorKernel_apply,lintegral_map
        (Kernel.measurable_coe _ hB) hπs]
    _ = ∫⁻ y, P.kernel r s hrs y (closedLineFactorProjection P X e r ⁻¹' B)
        ∂P.kernel s t hst (closedLineFactorZero P X e t x) := by
      apply lintegral_congr
      intro y
      rw [← closedLineFactor_projected_row P X e hind,Measure.map_apply hπr hB]
    _ = ((P.kernel r s hrs) ∘ₖ (P.kernel s t hst)) (closedLineFactorZero P X e t x)
        (closedLineFactorProjection P X e r ⁻¹' B) :=
      (Kernel.comp_apply' _ _ _ (hπr hB)).symm
    _ = P.kernel r t (hrs.trans hst) (closedLineFactorZero P X e t x)
        (closedLineFactorProjection P X e r ⁻¹' B) := by rw [P.kernel_comp]
    _ = _ := by rw [closedLineFactorKernel_apply,Measure.map_apply hπr hB]

end RicciFlow.VolumeDichotomy
