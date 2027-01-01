/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FixedFactor
import RicciFlow.Analysis.Elliptic.ProductDensity

/-! # Extending the product identity to continuous potentials

Only the spatial potential is approximated. The approximating
sequence may depend on the flat potential.
-/

open Filter Set

namespace MeasureTheory

/-- Adding a fixed potential in a second variable preserves the
uniform approximation, even on a noncompact product. -/
theorem tendstoUniformly_separated {X Z : Type*} {b : ℕ → X → ℝ} {u : X → ℝ}
    (hu : TendstoUniformly b u atTop) (v : Z → ℝ) :
    TendstoUniformly (fun j (y : X × Z) => b j y.1 + v y.2)
      (fun y => u y.1 + v y.2) atTop := by
  rw [Metric.tendstoUniformly_iff] at hu ⊢
  intro ε he
  filter_upwards [hu ε he] with j hj y
  simpa only [dist_add_right] using hj y.1

variable {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Z] [MeasurableSpace Z]
  {P : Set (X → ℝ)} {Q : Set (Z → ℝ)} {R : Set (X × Z → ℝ)}
  {m : (X → ℝ) → Measure X} {n : (Z → ℝ) → Measure Z} {p : (X × Z → ℝ) → Measure (X × Z)}

variable [BorelSpace (X × Z)] [HasOuterApproxClosed (X × Z)]

/-- Obtain the normalized product law from a dense set of separated
calculations, using weak continuity on the two spaces. -/
theorem IsProductMassOn.of_dense (hm : IsLocalFixedMass P m)
    (hp : IsLocalFixedMass R p) (weak : IsWeaklyContinuousMass P m)
    (closed : IsWeaklyContinuousMass R p)
    (fin : ∀ v ∈ Q, IsFiniteMeasure (n v))
    (approx : ∀ u ∈ P, ∀ v ∈ Q, ∃ b : ℕ → X → ℝ, TendstoUniformly b u atTop ∧
      ∀ j, b j ∈ P ∧ (fun y : X × Z => b j y.1 + v y.2) ∈ R ∧
        p (fun y => b j y.1 + v y.2) = (m (b j)).prod (n v)) :
    IsProductMassOn P Q R m n p := by
  intro u hu v hv
  obtain ⟨b, hb, calcAt⟩ := approx u hu v hv
  obtain ⟨mem, conv⟩ := closed _ _ (fun j => (calcAt j).2.1) (tendstoUniformly_separated hb v)
  refine ⟨mem, ?_⟩
  let _ : IsFiniteMeasure (p (fun y => u y.1 + v y.2)) :=
    ⟨lt_top_iff_ne_top.mpr (hp.finite _ mem)⟩
  let _ := fin v hv
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  refine tendsto_nhds_unique (conv f) ?_
  refine (weak.prod_right hm (fun j => (calcAt j).1) hb (n v) f).congr' ?_
  filter_upwards with j
  rw [(calcAt j).2.2]

end MeasureTheory
