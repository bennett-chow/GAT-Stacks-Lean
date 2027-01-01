import IndexTheory.Index.GivenKernelOrientationSection
import IndexTheory.Index.RegularFiberQuotientPatch
import Mathlib.Tactic.Linter

/-!
# S06: the assumed shape of Air's kernel-orientation field

This file fixes the interface between Pro's moduli-atlas glue and Air's
neighbourhood-orientation core (AIR_REQUESTS R5; design in
`the project notes` §2). It contains definitions only. Nothing here is proved or
assumed; the two `Prop`s below are the **assumed shape of Air's deliverable**, and Pro's glue
modules (`S06Glue*`) consume them as hypotheses.

* `ContinuousKernelOrientation A`: Codex's own continuous-kernel-orientation package for a family
  `A : B → P × E →L[ℝ] F × Z` of operators over a topological base `B`. It consists of
  - a vector-bundle core `ZK` with fibre `Fin n → ℝ`, indexed by the base itself;
  - fibre frames `eK b : (Fin n → ℝ) ≃L[ℝ] (A b).ker`;
  - a homeomorphism `HK` from the total space of `ZK` onto the literal kernel total space
    `StabilizedKernelAtlas.ActualTotal A`, respecting base points and frames;
  - orientations `oK b` of the literal kernels whose section in Codex's orientation cover
    (`GivenKernelOrientationSection.sectionRay`) is continuous.

  This is exactly the package produced by Codex's compact producer
  `ActualConstructedJoinedRegularConsumer.actual_constructed_regular_orientation`
  (baseline `2026-10-20-135843`), with the compact base replaced by an arbitrary one.
* `KernelOrientationNear G f1 u η`: for every compact, circle-invariant set `K` of irreducible
  solutions in the `η`-fibre on which `d(G, f1)` is onto, there is an open circle-invariant
  neighbourhood `O ⊇ K` whose fibre part is irreducible and carries such a package for the
  family `x ↦ (dG x).prod (df1 x)`.

The kernels are the *upstairs* kernels of the joint derivative `d(G, f1)`, not a quotient model.
-/
noncomputable section
set_option autoImplicit false

namespace IndexTheory.Index.S06FieldInterface
open Set Topology Bundle
open IndexTheory.Index.GivenKernelOrientationSection
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

/-- Codex's continuous kernel-orientation package (`ZK`, `eK`, `HK`, `oK`) for an operator
family `A` over the base `B`. The fibre model is `Fin n → ℝ` and the core is indexed by `B`, as
in Codex's producer `actual_constructed_regular_orientation`. -/
def ContinuousKernelOrientation {P E F Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : Type} [TopologicalSpace B] (A : B → P × E →L[ℝ] F × Z) : Prop :=
  ∃ (n : ℕ) (ZK : VectorBundleCore ℝ B (Fin n → ℝ) B)
    (eK : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (oK : ∀ b, Orientation ℝ (A b).ker (Fin n)),
    (∀ z, (HK z).val.1 = z.1) ∧ (∀ b v, (HK ⟨b, v⟩).val.2 = (eK b v : P × E)) ∧
      Continuous (sectionRay A ZK eK (by simp) oK)

/-- **Assumed shape of Air's deliverable.** Near every compact circle-invariant set of
irreducible regular solutions in the `η`-fibre, the joint derivative `d(G, f1)` carries Codex's
continuous kernel-orientation package over the fibre part of an open circle-invariant
neighbourhood. -/
def KernelOrientationNear {P E F Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z) : Prop :=
  ∀ K : Set (P × E), IsCompact K → K ⊆ RegularFiberQuotientPatch.equationFiber G f1 η →
    (∀ x ∈ K, u + x.2 ≠ 0) →
    (∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K) →
    (∀ x ∈ K, Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f1 x))) →
    ∃ O : Set (P × E), IsOpen O ∧ K ⊆ O ∧
      (∀ x ∈ O ∩ RegularFiberQuotientPatch.equationFiber G f1 η, u + x.2 ≠ 0) ∧
      (∀ (z : Circle) x, x ∈ O ∩ RegularFiberQuotientPatch.equationFiber G f1 η →
        UniversalCircle4.shiftCircle u z x ∈ O) ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ RegularFiberQuotientPatch.equationFiber G f1 η) =>
          (fderiv ℝ G x.val).prod (fderiv ℝ f1 x.val))

end IndexTheory.Index.S06FieldInterface

#lint- only unusedArguments simpNF checkType synTaut
