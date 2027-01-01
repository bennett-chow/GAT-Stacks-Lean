/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceManifold
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples
import RicciFlow.Bamler.Spacetime.RegularPartUnconditionalExamples

/-!
# Checks of the slice manifold

Companion of `RicciFlow.Bamler.MetricFlow.SliceManifold`.

- **Dimension `0`.** On the one-point flow over `ℝ`, every real time is in the relative interior
  of the interval of the `0`-dimensional chart `onePointChart`, so `SliceManifold (onePoint ℝ) t 0`
  is nonempty, and the slice map of `onePointChart` is an open embedding and a local
  diffeomorphism.
- **Dimension `2`.** On the shrinking round sphere (`sphereFlow`), for every `t < 0` the slice map
  of the identity chart `sphereChart` is `p ↦ (t, p)`, onto `SliceManifold sphereFlow t 2`; it is
  an open embedding and a local diffeomorphism, and the slice manifold is second countable and
  σ-compact (the hypotheses `I.OrdConnected`, `I.Nontrivial` hold for `I = (-∞, 0)`).
- **Abstract consumers** on an arbitrary metric flow: the slice manifold is locally compact;
  smooth functions pull back along slice maps, and a function whose pullbacks are smooth is
  smooth; differentials of slice maps are invertible; in dimension `0` the slice manifold is
  discrete (`isOpen_singleton_of_eq_zero` applied to the new charted space), and in positive
  dimension no point is isolated.
-/

open Set Filter Topology Manifold
open RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.SliceManifoldExamples

universe u

section OnePoint

/-- Every real time is in the relative interior of the interval of `onePointChart`. -/
theorem mem_openTimes_onePointChart (t : ℝ) : t ∈ onePointChart.openTimes :=
  ⟨mem_univ t, univ_mem⟩

/-- **Non-vacuity in dimension `0`**: the `0`-dimensional slice manifold of the one-point flow
over `ℝ` is nonempty at every time; the slice map of `onePointChart` is applied to `0 ∈ ℝ⁰`. -/
example (t : ℝ) : Nonempty (SliceManifold (onePoint (univ : Set ℝ)) t 0) :=
  ⟨onePointChart.toSliceManifold (mem_openTimes_onePointChart t) rfl
    (0 : EuclideanSpace ℝ (Fin 0))⟩

/-- The slice map of `onePointChart` is an open embedding and a local diffeomorphism. -/
example (t : ℝ) :
    IsOpenEmbedding (onePointChart.toSliceManifold (n := 0) (mem_openTimes_onePointChart t) rfl) ∧
      IsLocalDiffeomorph (𝓡 onePointChart.dim) (𝓡 0) ∞
        (onePointChart.toSliceManifold (n := 0) (mem_openTimes_onePointChart t) rfl) :=
  ⟨onePointChart.isOpenEmbedding_toSliceManifold _ _,
    onePointChart.isLocalDiffeomorph_toSliceManifold _ _⟩

end OnePoint

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Non-vacuity in dimension `2`, the slice map applied**: on the shrinking round sphere, the
slice map of the identity chart at time `t < 0` sends `p` to the space-time point `(t, p)`. -/
example (t : Iio (0 : ℝ)) (p : S2) :
    ((sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl p :
      sphereFlow.regularPart) : sphereFlow.SpaceTime) = ⟨t, p⟩ :=
  rfl

/-- The `2`-dimensional slice manifold of the shrinking round sphere is nonempty at every
time `t < 0`. -/
example (t : Iio (0 : ℝ)) : Nonempty (SliceManifold sphereFlow t 2) := by
  obtain ⟨p, hp⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).2 zero_le_one
  exact ⟨sphereChart.toSliceManifold (mem_openTimes_sphereChart t) rfl ⟨p, hp⟩⟩

/-- On the shrinking round sphere the slice map of the identity chart is onto the slice
manifold: `SliceManifold sphereFlow t 2` is the whole slice at time `t`. -/
theorem surjective_toSliceManifold_sphereChart (t : Iio (0 : ℝ)) :
    Function.Surjective
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl) := by
  rintro ⟨⟨⟨s, p⟩, hz⟩, hzt, -⟩
  obtain rfl : s = t := Subtype.ext hzt
  exact ⟨p, rfl⟩

/-- On the shrinking round sphere the slice map of the identity chart is an open embedding and a
local diffeomorphism into the `2`-dimensional slice manifold. -/
example (t : Iio (0 : ℝ)) :
    IsOpenEmbedding (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl) ∧
      IsLocalDiffeomorph (𝓡 sphereChart.dim) (𝓡 2) ∞
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl) :=
  ⟨sphereChart.isOpenEmbedding_toSliceManifold _ _,
    sphereChart.isLocalDiffeomorph_toSliceManifold _ _⟩

/-- **The hypotheses of second countability hold on the shrinking round sphere**: its slice
manifolds are second countable and σ-compact. -/
example (t : Iio (0 : ℝ)) :
    SecondCountableTopology (SliceManifold sphereFlow t 2) ∧
      SigmaCompactSpace (SliceManifold sphereFlow t 2) :=
  ⟨SliceManifold.secondCountableTopology ordConnected_Iio nontrivial_Iio_zero,
    SliceManifold.sigmaCompactSpace ordConnected_Iio nontrivial_Iio_zero⟩

end Sphere

section Abstract

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Consumer: local compactness.** Every point of a slice manifold has a compact
neighbourhood. -/
example (z : SliceManifold F t n) : ∃ K, IsCompact K ∧ K ∈ 𝓝 z :=
  exists_compact_mem_nhds z

/-- **Consumer: smooth functions pull back along slice maps.** -/
example (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n)
    (f : SliceManifold F t n → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (f ∘ φ.toSliceManifold ht hn) :=
  hf.comp (φ.contMDiff_toSliceManifold ht hn)

/-- **Consumer: smoothness is read in slice maps.** A real function on the slice manifold whose
pullbacks by all slice maps are smooth is smooth. -/
example (f : SliceManifold F t n → ℝ)
    (hf : ∀ (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n),
      ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (f ∘ φ.toSliceManifold ht hn)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
  SliceManifold.contMDiff_iff_comp_toSliceManifold.2 hf

/-- **Consumer: differentials of slice maps are invertible** (from the local diffeomorphism). -/
example (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier) :
    (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).IsInvertible :=
  (φ.isLocalDiffeomorph_toSliceManifold ht hn).isInvertible_mfderiv (by simp) a

/-- **Consumer, dimension `0`**: the `0`-dimensional slice manifold is discrete. -/
example : DiscreteTopology (SliceManifold F t 0) :=
  discreteTopology_iff_isOpen_singleton.2 fun z => isOpen_singleton_of_eq_zero rfl z

/-- **Consumer, positive dimension**: no point of a slice manifold of positive dimension is
isolated. -/
example (hn : n ≠ 0) (z : SliceManifold F t n) : ¬IsOpen ({z} : Set (SliceManifold F t n)) :=
  not_isOpen_singleton_of_ne_zero hn z

end Abstract

end Bamler.MetricFlow.SliceManifoldExamples

end
