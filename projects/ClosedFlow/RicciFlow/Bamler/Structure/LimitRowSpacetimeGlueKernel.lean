/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550Full

/-! # The glued maps with two-point kernel convergence

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455): the maps `ψ_k` also satisfy `K^k ∘ (ψ_k × ψ_k) → K^∞` locally uniformly on
pairs `(x, y) ∈ ℛ* × ℛ*` with `t(y) < t(x)` (smooth convergence of the heat kernels on
`ℛ*`).

* `LimitRowSpacetimeMaps'`: `LimitRowSpacetimeMaps` with the two-point kernel convergence
  field `kernel_pairs`; `LimitRowSpacetimeMaps'.toMaps` is the projection.
* `LimitRowSpacetimeAlongStatement' E`: the extended draft core (glued maps with the
  two-point field exist), and `limitRowSpacetimeAlong_of_prime` gives the unprimed core.
* `LimitRowSpacetimeMaps'.thm1550KernelTie`: the projection satisfies Lane A's
  `LimitRowSpacetimeMaps.Thm1550KernelTie` (`Thm1550Full.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The glued maps of Theorem 9.31 with two-point kernel convergence**: the data of
`LimitRowSpacetimeMaps` and `K^k(ψ_k x, T_k + t(x); ψ_k y, T_k + t(y)) → K^∞(x; y)`
uniformly on compact sets of pairs in `ℛ* × ℛ*` with `t(y) < t(x)`. -/
structure LimitRowSpacetimeMaps' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) where
  /-- The glued maps. -/
  toMaps : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ ℛ* × ℛ* : t(y) < t(x)}`. -/
  kernel_pairs : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ i)).K (toMaps.map i z.1) ((Z (φ i)).T + z.1.time) (toMaps.map i z.2)
          ((Z (φ i)).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

namespace LimitRowSpacetimeMaps'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The kernel tie of Theorem 15.50 from the extended glued maps.** -/
theorem thm1550KernelTie (D : LimitRowSpacetimeMaps' Z φ R C M a hI hIn hcompat) :
    D.toMaps.Thm1550KernelTie :=
  D.kernel_pairs

end LimitRowSpacetimeMaps'

variable (E) in
/-- **The extended draft core**: in the situation of `LimitRowSpacetimeAlongStatement E`, glued
maps with two-point kernel convergence exist (Bamler II, Theorem 9.31). -/
def LimitRowSpacetimeAlongStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      Nonempty (LimitRowSpacetimeMaps' Z φ R C M a hI hIn hcompat)

/-- The extended core implies the core. -/
theorem limitRowSpacetimeAlong_of_prime (h : LimitRowSpacetimeAlongStatement'.{u} E) :
    LimitRowSpacetimeAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨D⟩ := h Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  exact ⟨D.toMaps⟩

end RicciFlow.Bamler.Structure
