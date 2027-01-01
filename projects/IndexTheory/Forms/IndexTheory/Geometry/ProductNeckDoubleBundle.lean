import IndexTheory.Geometry.ProductNeckDouble

/-!
# The double of a product-neck domain as a smooth closed manifold

A bundled product-neck domain `d` (neck `c`, width `ε`, compact domain `K`) gives the type `d.D`, the
double `K ∪_∂ K`, with its smooth structure (`ChartedSpace`, `IsManifold`, `T2Space`,
`CompactSpace` instances) and the three smooth patches `d.patch i : M ⇢ d.D`.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

variable (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (Y : Type) [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [CompactSpace Y]

/-- **A product-neck domain**: a compact nonempty `K ⊆ M` bounded by a two-sided neck
`c : Y × (−ε, ε) → M` with `c(z, s) ∈ K ↔ s ≤ 0`. -/
structure Domain where
  c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞
  ε : ℝ
  hε : 0 < ε
  hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source
  K : Set M
  hK : IsCompact K
  hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0)
  hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε)
  hne : K.Nonempty

variable {M Y}

namespace Domain

variable (d : Domain M Y)

instance : Nonempty d.K := d.hne.to_subtype

/-- The double of the domain. -/
def D : Type := NDouble d.c d.ε d.K

instance : TopologicalSpace d.D := inferInstanceAs (TopologicalSpace (NDouble d.c d.ε d.K))

instance : ChartedSpace E4 d.D := dCharted d.hε d.hsrc d.hside d.hK d.hfr

instance : IsManifold (𝓡 4) ∞ d.D := dIsManifold d.hε d.hsrc d.hside d.hK d.hfr

instance : T2Space d.D := t2Space_nDouble d.hε d.hsrc d.hside d.hK

instance : CompactSpace d.D := compactSpace_nDouble d.hK

/-- The patches of the double. -/
def patch (i : DPatch) : OpenPartialHomeomorph M d.D := NeckDouble.patch d.hε d.hsrc d.hside d.hK d.hfr i

/-- The patches as partial diffeomorphisms. -/
def patchPD (i : DPatch) : PartialDiffeomorph (𝓡 4) (𝓡 4) M d.D ∞ where
  toPartialEquiv := (d.patch i).toPartialEquiv
  open_source := (d.patch i).open_source
  open_target := (d.patch i).open_target
  contMDiffOn_toFun := contMDiffOn_patch d.hε d.hsrc d.hside d.hK d.hfr i
  contMDiffOn_invFun := contMDiffOn_patch_symm d.hε d.hsrc d.hside d.hK d.hfr i

/-- The height on the double. -/
def height : C(d.D, ℝ) := dHeight d.hε d.hsrc d.hside

/-- The positive copy `K → D`. -/
def pos : C(d.K, d.D) := doublePositive (seamB d.c d.ε d.K)

end Domain

end NeckDouble

end IndexTheory
