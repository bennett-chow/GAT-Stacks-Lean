/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartUnique
import RicciFlow.Bamler.Spacetime.RegularPartUnconditionalExamples

/-!
# Theorem 9.12's uniqueness sentence, the slice part: non-vacuity

Non-vacuity for `RegularPartUnique` (journal Theorem 9.12, closing sentence, TeX l.4989; S-912U,
lane U1): the library's structure satisfies the headline's hypotheses, and for
`κ = φ.toRegularPartChart` the transition is the identity; on `sphereFlow` at every time and point.
-/

open Set Filter Topology Manifold
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The library's structure satisfies (b) chart-wise** (journal Theorem 9.12(b), TeX
l.4975–4976, in the form of Definition 9.11 (3), l.4957; S-912U's `hb_library`, for every
`hcompat`): the headline's `hb` for Theorem 9.12's closing sentence, l.4989. -/
theorem localIsometry_regularPartSlice_regularPartSpacetime (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart) :
    ∀ κ ∈ (F.regularPartSpacetime hI hIn hcompat).atlas, ∀ (s : κ.times) (p : κ.Carrier),
      ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
        edist (κ.regularPartSlice (fun _ => rfl) s a) (κ.regularPartSlice (fun _ => rfl) s b) =
          riemannianEDistOf (I := 𝓡 κ.dim) (κ.metric s) a b := by
  rintro _ ⟨φ, rfl⟩ s p
  exact φ.localIsometry ⟨s, s.2.1⟩ p

/-- **The headline on the library's structure: the slice transition is the identity** (journal
Theorem 9.12, closing sentence, TeX l.4989, slice part; S-912U, lane U1). For a regular chart `φ`
and `s` in the relative interior of its interval, the headline applies to `κ =
φ.toRegularPartChart` and `φ` at `y = z`, and its slice transition is the identity near `y`. -/
theorem exists_sliceTransition_toRegularPartChart (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes) (y : φ.Carrier) :
    ∃ (χ : φ.Carrier → φ.Carrier) (U : Set φ.Carrier), IsOpen U ∧ y ∈ U ∧ EqOn χ id U ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 φ.dim) ∞ χ U ∧
      ∀ a ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) a,
        (φ.metric s).inner (χ a) (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) χ a v)
          (mfderiv (𝓡 φ.dim) (𝓡 φ.dim) χ a w) = (φ.metric s).inner a v w := by
  obtain ⟨-, ⟨χ, U, hU, hyU, -, hχ, hdiff, hiso⟩, -⟩ :=
    (F.regularPartSpacetime hI hIn hcompat).exists_sliceTransition_regularChart_isometry
      (fun _ => rfl) (localIsometry_regularPartSlice_regularPartSpacetime hI hIn hcompat)
      ⟨φ, rfl⟩ φ hs hs.1 (y := y) (z := y) rfl
  exact ⟨χ, U, hU, hyU, fun a ha => (congrArg Prod.fst (φ.injective_toSpaceTime (hχ a ha))).symm,
    hdiff, hiso⟩

end Bamler.MetricFlow

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

open Bamler.MetricFlow

/-- **The headline on the shrinking round sphere** (journal Theorem 9.12, closing sentence, TeX
l.4989, slice part; S-912U, lane U1): with `hb` for the unconditional structure of `sphereFlow`,
at every `t < 0` and `p ∈ S²` the headline gives matching dimensions and a smooth transition from
the restricted identity chart to the identity chart that is the identity near `p`. -/
example (t : Iio (0 : ℝ)) (p : sphereChart.Carrier) :
    sphereChart.toRegularPartChart.dim = sphereChart.dim ∧
      ∃ (χ : sphereChart.Carrier → sphereChart.Carrier) (U : Set sphereChart.Carrier),
        IsOpen U ∧ p ∈ U ∧ EqOn χ id U ∧
        IsLocalDiffeomorphOn (𝓡 sphereChart.dim) (𝓡 sphereChart.dim) ∞ χ U := by
  have hb := localIsometry_regularPartSlice_regularPartSpacetime ordConnected_Iio
    nontrivial_Iio_zero (RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      transitionsTimeIndependent_sphereFlow)
  have hκ : sphereChart.toRegularPartChart ∈
      (isHConcentrated_sphereFlow.regularPartSpacetime ordConnected_Iio
        nontrivial_Iio_zero).atlas := ⟨_, rfl⟩
  obtain ⟨hdim, ⟨χ, U, hU, hpU, -, hχ, hdiff, -⟩, -⟩ :=
    (isHConcentrated_sphereFlow.regularPartSpacetime ordConnected_Iio
      nontrivial_Iio_zero).exists_sliceTransition_regularChart_isometry (fun _ => rfl) hb hκ
      sphereChart (s := t) ⟨t.2, self_mem_nhdsWithin⟩ t.2 (y := p) (z := p) rfl
  exact ⟨hdim, χ, U, hU, hpU,
    fun a ha => (congrArg Prod.fst (sphereChart.injective_toSpaceTime (hχ a ha))).symm, hdiff⟩

end Bamler.SmoothFlow.ShrinkingRoundSphere

end
