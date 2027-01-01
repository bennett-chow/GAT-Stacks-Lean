/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import SectionWeight

/-! # A local common-section test on the two compact models

Use a section on the inverse image of a base neighborhood. The exponent,
the section, its trivializations and the base open may all vary with the
pair. The test is made before any choice of comparison constant.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace MMPCheck

/-- At each pair with a common image, take one incoming generator and
its outgoing extension. Only the incoming norm must be positive at the
center. The equalities are required on nearby comparison labels only. -/
def LocalSectionTest {X Z Y N : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (p : X → Y) (r : Z → Y) (a : N → X) (b : N → Z) (m q : N → ℝ) : Prop :=
  ∀ x z, p x = r z →
    ∃ (k : ℕ) (u : X → ℝ) (v : Z → ℝ), 0 < k ∧
      ContinuousAt u x ∧ ContinuousAt v z ∧ 0 < u x ∧
      ∀ᶠ t : X × Z in 𝓝 (x, z), ∀ n : N, (a n, b n) = t →
        u (a n) * q n ^ k = v (b n) * m n ^ k

/-- Local sections suffice for the log ratio without a common global twist. -/
def LocalSectionBound : Prop :=
  ∀ {X Z Y N : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Z] [T2Space Y] (p : X → Y) (r : Z → Y)
    (a : N → X) (b : N → Z) (m q : N → ℝ), Continuous p → Continuous r →
    (∀ n, p (a n) = r (b n)) → (∀ n, 0 < m n) → (∀ n, 0 < q n) →
    LocalSectionTest p r a b m q → ∃ K : ℝ, ∀ n, K ≤ Real.log (m n / q n)

end MMPCheck
end
