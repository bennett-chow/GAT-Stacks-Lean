/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TestForms
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc

/-!
# Support and `ddᶜ` algebra for test forms (proof module, P017 layout)

* `section SupportLemmas` is Helper1 L6 PART A, verbatim from the frozen L6 `Requests.lean`
  (seal cedec501…). It is moved upstream so that L4 `CurrentLinear` can import it; in L6 it sat
  in a module importing L4.
* `section ParentL1b` is parent-authored L1b: R3 `castForm_fun_smul`, R7 `formDdc_add` and
  R8 `formDdc_smul` (L6 ledger kind (c)).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

section SupportLemmas

/-- R5: a degree cast preserves vanishing off a set. -/
theorem vanishesOff_castForm {k l : ℕ} (h : k = l) {α : Form E M k} {K : Set M}
    (hα : VanishesOff α K) : VanishesOff (castForm h α) K := by
  intro x hx
  ext v
  rw [castForm_apply]
  exact DFunLike.congr_fun (hα x hx) (v ∘ finCongr h)

/-- P3: a degree cast of a test form is a test form. -/
theorem isTestForm_castForm {k l : ℕ} (h : k = l) {α : Form E M k} (hα : IsTestForm α) :
    IsTestForm (castForm h α) := by
  obtain ⟨K, hK, hαK⟩ := hα
  exact ⟨K, hK, vanishesOff_castForm h hαK⟩

/-- R9: the `J`-pullback preserves vanishing off a set (pointwise). -/
theorem vanishesOff_jPullback (hJ : JPullbackSmoothStatement (E := E) (M := M)) {k : ℕ}
    {α : Form E M k} {K : Set M} (hα : VanishesOff α K) : VanishesOff (jPullback hJ α) K := by
  intro x hx
  ext v
  rw [jPullback_apply]
  exact DFunLike.congr_fun (hα x hx) _

/-- R10: `dᶜ` preserves vanishing off a compact set. -/
theorem vanishesOff_formDc [T2Space M] (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {k : ℕ} {α : Form E M k} {K : Set M} (hK : IsCompact K) (hα : VanishesOff α K) :
    VanishesOff (formDc hJ α) K := by
  have h1 : VanishesOff (exteriorDerivative (jPullback hJ α)) K := fun y hy =>
    DifferentialGeometry.DifferentialForm.exteriorDerivative_eq_zero_of_eventually _
      (by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with p hp
        exact vanishesOff_jPullback hJ hα p hp)
  exact VanishesOff.smul _ (vanishesOff_jPullback hJ h1)

/-- Parent L1 §2: `ddᶜ` of a test form is a test form. -/
theorem isTestForm_formDdc [T2Space M] (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {k : ℕ} {α : Form E M k} (hα : IsTestForm α) : IsTestForm (formDdc hJ α) := by
  obtain ⟨K, hK, hαK⟩ := hα
  refine ⟨K, hK, fun y hy => ?_⟩
  exact DifferentialGeometry.DifferentialForm.exteriorDerivative_eq_zero_of_eventually _
    (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with p hp
      exact vanishesOff_formDc hJ hK hαK p hp)

end SupportLemmas

section ParentL1b

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- R3: degree casts commute with smooth-function multiples. -/
theorem castForm_fun_smul {k l : ℕ} (h : k = l) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : Form E M k) :
    castForm h (u • α) = u • castForm h α := by
  subst h
  simp only [castForm_rfl]

/-- R7: `ddᶜ` is additive. -/
theorem formDdc_add {k : ℕ} (α β : Form E M k) :
    formDdc hJ (α + β) = formDdc hJ α + formDdc hJ β := by
  simp only [formDdc, formDc, jPullback_add, DifferentialForm.exteriorDerivative_add, smul_add]

/-- R8: `ddᶜ` commutes with real scalars. -/
theorem formDdc_smul {k : ℕ} (c : ℝ) (α : Form E M k) :
    formDdc hJ (c • α) = c • formDdc hJ α := by
  simp only [formDdc, formDc, jPullback_smul, DifferentialForm.exteriorDerivative_smul,
    smul_comm c]

end ParentL1b

end ComplexManifold.PotentialCurrent
