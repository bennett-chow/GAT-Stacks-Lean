/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
Parent unit L1 (the related development), degree-cast algebra. Elaborated in the final whole-chain run.
No `sorry`, `admit`, `axiom`, `native_decide` or placeholder, and no hypothesis containing its own
conclusion. Fresh parent-authored text (project review).
Base: the final statement A05 `RicciFlow/Analysis/Complex/CanonicalPotentialCurrent.lean`
(sha256 2cdcd1b9…; `castForm` is unchanged since 71909cd8). Proposed module
`RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast`.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent

/-!
# Degree-cast algebra for the canonical potential current

`castForm h α = reindex (finCongr h) α` transports a form along an equality of degrees. Every
lemma below is proved by `subst` on a variable equation followed by `castForm_rfl`. That lemma
holds for EVERY proof `h : k = k`, because `finCongr_refl` takes an arbitrary proof.

These are the names requested by Helper2 P1/P2 (`castForm_rfl`, `castForm_castForm`,
`castForm_zero`, `castForm_add`, `castForm_smul`, `topIntegral_castForm`,
`exteriorDerivative_castForm`) and announced in the interface ruling (U1 §3).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)

universe uE uM

-- (P002 proof-copy repair) Only the binders these lemmas use: the full §0 set made the
-- `unusedSectionVars` linter fire; the measurable structure is added only to
-- `topIntegral_castForm`.
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- A cast along any proof of `k = k` is the identity (`finCongr_refl` accepts every proof). -/
theorem castForm_rfl {k : ℕ} {h : k = k} (α : Form E M k) : castForm h α = α := by
  unfold castForm
  rw [finCongr_refl h, DifferentialForm.reindex_refl]

/-- Casts compose. -/
theorem castForm_castForm {k l r : ℕ} (h : k = l) (h' : l = r) (α : Form E M k) :
    castForm h' (castForm h α) = castForm (h.trans h') α := by
  subst h
  subst h'
  simp only [castForm_rfl]

/-- A cast followed by the reverse cast is the identity. -/
theorem castForm_symm_castForm {k l : ℕ} (h : k = l) (α : Form E M k) :
    castForm h.symm (castForm h α) = α := by
  rw [castForm_castForm, castForm_rfl]

/-- The cast of zero is zero. -/
theorem castForm_zero {k l : ℕ} (h : k = l) : castForm h (0 : Form E M k) = 0 := by
  subst h
  exact castForm_rfl _

/-- The cast is additive. -/
theorem castForm_add {k l : ℕ} (h : k = l) (α β : Form E M k) :
    castForm h (α + β) = castForm h α + castForm h β := by
  subst h
  simp only [castForm_rfl]

/-- The cast commutes with real scalars. -/
theorem castForm_smul {k l : ℕ} (h : k = l) (c : ℝ) (α : Form E M k) :
    castForm h (c • α) = c • castForm h α := by
  subst h
  simp only [castForm_rfl]

/-- The cast commutes with negation. -/
theorem castForm_neg {k l : ℕ} (h : k = l) (α : Form E M k) :
    castForm h (-α) = -castForm h α := by
  subst h
  simp only [castForm_rfl]

/-- The cast commutes with the exterior derivative. The `by omega` keeps the target degree
syntactically `l + 1` (Helper2 P2 request). -/
theorem exteriorDerivative_castForm {k l : ℕ} (h : k = l) (α : Form E M k) :
    exteriorDerivative (castForm h α) = castForm (by omega) (exteriorDerivative α) := by
  subst h
  simp only [castForm_rfl]

/-- Pointwise value of a cast. -/
theorem castForm_apply {k l : ℕ} (h : k = l) (α : Form E M k) (x : M) :
    castForm h α x = ContinuousAlternatingMap.domDomCongr (finCongr h) (α x) :=
  rfl

variable [MeasurableSpace E] [BorelSpace E] in
/-- The oriented top integral of a cast form: the basis is reindexed by the inverse cast. -/
theorem topIntegral_castForm {k l : ℕ} (b : Module.Basis (Fin l) ℝ E) (h : k = l)
    (τ : Form E M k) :
    ComplexManifold.topIntegral b (castForm h τ) =
      ComplexManifold.topIntegral (b.reindex (finCongr h).symm) τ := by
  subst h
  rw [castForm_rfl, finCongr_refl, Equiv.refl_symm, Module.Basis.reindex_refl]

/-- A cast on the left factor of a wedge moves outside. -/
theorem castForm_wedge_left {k k' l : ℕ} (h : k = k') (α : Form E M k) (β : Form E M l) :
    wedge (castForm h α) β = castForm (by omega) (wedge α β) := by
  subst h
  simp only [castForm_rfl]

/-- A cast on the right factor of a wedge moves outside. -/
theorem castForm_wedge_right {k l l' : ℕ} (h : l = l') (α : Form E M k) (β : Form E M l) :
    wedge α (castForm h β) = castForm (by omega) (wedge α β) := by
  subst h
  simp only [castForm_rfl]

end ComplexManifold.PotentialCurrent
