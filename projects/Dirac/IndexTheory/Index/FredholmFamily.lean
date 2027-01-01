import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Fixed-domain Fredholm index transport

A continuous family consists of operators between the SAME Banach spaces.
Its index is constant on a connected parameter space once every member is
proved Fredholm. This is the route for transporting a finite-Sobolev determinant
connection to a smooth reference connection; the geometric family and its
Fredholm estimates must still be constructed.
-/

noncomputable section
namespace IndexTheory.Index

variable {𝕜 E F P : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace P]

/-- The independent kernel/cokernel index varies continuously along an actual
operator-norm-continuous family of Fredholm maps with fixed domain and codomain. -/
theorem continuous_index_of_fredholm_family
    (D : P → E →L[𝕜] F) (hD : Continuous D)
    (hFredholm : ∀ p, ContinuousLinearMap.IsFredholm (D p)) :
    Continuous (fun p => (D p).toLinearMap.index) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hFredholm p).index_continuousAt.comp hD.continuousAt

/-- Connected-parameter transport compares the SAME analytic index, with no
numerical formula or compact-perturbation theorem assumed. -/
theorem index_eq_of_preconnected_fredholm_family [PreconnectedSpace P]
    (D : P → E →L[𝕜] F) (hD : Continuous D)
    (hFredholm : ∀ p, ContinuousLinearMap.IsFredholm (D p)) (p q : P) :
    (D p).toLinearMap.index = (D q).toLinearMap.index := by
  have hlocal : IsLocallyConstant (fun p => (D p).toLinearMap.index) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_index_of_fredholm_family D hD hFredholm)
  exact hlocal.apply_eq_of_preconnectedSpace p q

end IndexTheory.Index
