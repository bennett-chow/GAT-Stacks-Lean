/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMaps
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # From a gluing core to glued maps (unconditional adapter)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

`LimitRowGlueMapsCore.toSpacetimeMapsAlong'` turns a gluing core `G` along a subsequence `κ`
into glued maps `LimitRowSpacetimeMapsAlong'` along `κ` **with the same maps**
(`toSpacetimeMapsAlong'_map`). It is the inline assembly of
`limitRowSpacetimeGlueMaps_of_children` (`LimitRowGlueMaps.lean`) followed by that of
`limitRowSpacetimeGlueAlong_of_children` (`LimitRowSpacetimeGlueProof.lean`), with every
child discharged by a proved theorem:

* the radius and kernel floors by `limitRowGlueRadiusFloorClosed` and
  `limitRowGlueDensityFloorClosed`;
* the locally uniform density convergence by `limitRowGlueDensityTendsto`;
* the dimension of `ℛ*` by `limitRowStarDim`;
* `ℛ* ⊆ ℛ` by `limitRowStar_subset_regularPart` and the density identity by
  `limitRowStarDensity_density_eq`.

No hypothesis beyond the situation of the core is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRowGlueMapsCore

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {a : ℝ} {M : ℕ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}

/-- **The glued maps of a gluing core** (unconditional): the fields of the core, the closed
floors, the locally uniform density convergence, `limitRowStarDim`, `ℛ* ⊆ ℛ` and the density
identity. The maps are those of the core. -/
def toSpacetimeMapsAlong' (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hκ : StrictMono κ) (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ) :
    LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ where
  domain := G.domain
  map := G.map
  densityLimit := limitRowStarDensity R hZ.2.1
  domain_open := G.domain_open
  domain_mono := G.domain_mono
  domain_subset := G.domain_subset
  exhausts := G.exhausts
  injOn := G.injOn
  star_subset_regular := limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat
  dim_eq := limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  slice_smooth := G.slice_smooth
  slice_metric := G.slice_metric
  joint_smooth := G.joint_smooth
  joint_metric := G.joint_metric
  time_vector := G.time_vector
  radius_lower := limitRowGlueRadiusFloorClosed Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    κ hκ G
  density_lower := limitRowGlueDensityFloorClosed Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    κ hκ G
  density_tendsto := limitRowGlueDensityTendsto Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    κ hκ G
  density_joint := G.density_joint
  density_eq := fun c s hs hsw => limitRowStarDensity_density_eq R hZ.2.1 a c s hs hsw
  kernel_pairs := G.kernel_pairs

/-- The adapter keeps the maps of the core. -/
@[simp] theorem toSpacetimeMapsAlong'_map
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hκ : StrictMono κ) (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ) :
    (G.toSpacetimeMapsAlong' hlim hZ hlt hS hκ).map = G.map :=
  rfl

/-- The adapter keeps the domains of the core. -/
@[simp] theorem toSpacetimeMapsAlong'_domain
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hκ : StrictMono κ) (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ) :
    (G.toSpacetimeMapsAlong' hlim hZ hlt hS hκ).domain = G.domain :=
  rfl

end LimitRowGlueMapsCore

end RicciFlow.Bamler.Structure
