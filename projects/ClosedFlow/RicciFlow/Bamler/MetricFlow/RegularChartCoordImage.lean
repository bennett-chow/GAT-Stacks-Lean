/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # Regular charts with interior times and coordinate images

Two generic facts about regular charts of a metric flow `F` over `I` (journal Definition 9.11):

* `exists_regularChart_interior`: a regular point `y` at a time `t` with `I ∈ 𝓝 t` lies in a
  regular chart whose time interval contains `t` in its interior (the chart times are a
  neighbourhood of `t` in `I`, hence in `ℝ`);
* `RegularChart.coordImage c c' A`: the space-time image of the points whose `c'`-coordinates
  lie in `A`, at all chart times. It is open for open `A` (`isOpen_coordImage`, condition (2)),
  contains `c(c'⁻¹ q, t)` for `q ∈ A ∩ c'.target` (`mem_coordImage`), and its points at a
  chart time `s` are of this form (`exists_eq_of_mem_coordImage`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **A regular point at a time interior to `I` lies in a regular chart with that time interior
to the chart times.** -/
theorem exists_regularChart_interior {y : F.SpaceTime} (hy : y ∈ F.regularPart)
    (hI : I ∈ 𝓝 (y.time : ℝ)) :
    ∃ (c : F.RegularChart) (p : c.Carrier) (hs : (y.time : ℝ) ∈ c.times),
      (y.time : ℝ) ∈ interior c.times ∧ c.toSpaceTime (p, ⟨y.time, hs⟩) = y := by
  obtain ⟨c, hnhds, ⟨p, σ⟩, hp⟩ := hy
  have hσ : (σ : ℝ) = y.time := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hp
  have hc : c.times ∈ 𝓝 (y.time : ℝ) := by
    rw [← nhdsWithin_eq_nhds.2 hI]
    exact hnhds
  refine ⟨c, p, mem_of_mem_nhds hc, mem_interior_iff_mem_nhds.2 hc, ?_⟩
  have hσ' : (⟨y.time, mem_of_mem_nhds hc⟩ : c.times) = σ := Subtype.ext hσ.symm
  rw [hσ']
  exact hp

namespace RegularChart

variable (c : F.RegularChart)

/-- The space-time image of the chart points whose `c'`-coordinates lie in `A`. -/
def coordImage (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (A : Set (EuclideanSpace ℝ (Fin c.dim))) : Set F.SpaceTime :=
  c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' A) ×ˢ univ)

variable {c}

theorem isOpen_coordImage (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {A : Set (EuclideanSpace ℝ (Fin c.dim))} (hA : IsOpen A) : IsOpen (c.coordImage c' A) :=
  c.isOpenEmbedding_toSpaceTime.isOpenMap _ ((c'.isOpen_inter_preimage hA).prod isOpen_univ)

theorem mem_coordImage (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {A : Set (EuclideanSpace ℝ (Fin c.dim))} {q : EuclideanSpace ℝ (Fin c.dim)} (hqA : q ∈ A)
    (hqt : q ∈ c'.target) (t : c.times) : c.toSpaceTime (c'.symm q, t) ∈ c.coordImage c' A :=
  ⟨(c'.symm q, t), ⟨⟨c'.map_target hqt, by rw [mem_preimage, c'.right_inv hqt]; exact hqA⟩,
    mem_univ _⟩, rfl⟩

theorem exists_eq_of_mem_coordImage
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {A : Set (EuclideanSpace ℝ (Fin c.dim))} {x : F.SpaceTime} (hx : x ∈ c.coordImage c' A)
    {s : ℝ} (hs : s ∈ c.times) (hxs : (x.time : ℝ) = s) :
    ∃ q ∈ A, x = c.toSpaceTime (c'.symm q, ⟨s, hs⟩) := by
  obtain ⟨⟨v, t⟩, ⟨⟨hv, hvA⟩, -⟩, rfl⟩ := hx
  have ht : t = ⟨s, hs⟩ := Subtype.ext hxs
  refine ⟨c' v, hvA, ?_⟩
  rw [c'.left_inv hv, ht]

end RegularChart

end Bamler.MetricFlow
