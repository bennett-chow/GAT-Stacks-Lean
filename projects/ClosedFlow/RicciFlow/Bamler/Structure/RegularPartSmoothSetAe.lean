/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowSlabSettingUse
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # The regular part of a bad-row slab limit lies in `R*` below the top

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Corollary `Cor_RRstar_RR`
(l.5264): `R* = R` and `S* = S`. It is used at line 5895 (proof of
`Prop_eps_reg_codim_2`, "the diffeomorphisms `ψ_i : U_i → V_i` describing the smooth
convergence on `ℛ`"). The inclusion `R* ⊆ R` is Bamler II, Theorem 9.21 (arXiv 9.31);
the reverse inclusion `R ⊆ R*` is the content of Bamler III, Theorem `Thm_NN_in_limit`
(b), (c): at a regular point the pointed Nash entropy tends to `0` as `r → 0`, so the
`ε`-regularity part (b) puts the point in `R*`.

For an `𝔽`-limit `IsBadRowSlabLimit X φ R C` the smooth-convergence set is defined on
an open window `Ioo a 0` of a tail of the sequence (`BadRowSlabSetting`). Here:

* `BadRowRegularStarStatement E n` (**child**, the pointwise inclusion `R ⊆ R*` of
  `Cor_RRstar_RR` on every window where the standing assumptions hold);
* `regularPartSmoothSetAe_of_regularStar`: the measure form requested by the consumers,
  `ν^∞_s(ℛ_s ∖ ℛ*_s) = 0` for every window time `s`;
* `smoothSetCarriesAe_of_regularStar`: with `SingularNullAeBelowTop R`, for almost every
  `s` in the window `ν^∞_s` is carried by `ℛ*_s`.

The bridge from regular points of `R` to regular points of the window flow is
`isRegularPoint_restrict_iff`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tail pairs of a bad-row slab limit restricted to the window `Ioo a 0`. -/
abbrev badRowWindow [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) (o : Option ℕ) :
    MetricFlowPair.{u} ((o.map (fun k => k + M)).elim (Iic (0 : ℝ))
      (fun k => Icc (X (φ k)).shiftStart 0) ∩ Ioo a 0) :=
  (badRowTail X φ R M o).restrict (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)

/-- The tail correspondence of a bad-row slab limit restricted to the window `Ioo a 0`. -/
abbrev badRowWindowCorrespondence [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) :
    MetricFlow.Correspondence.{u, u} (fun o => (badRowWindow X φ R M a o).flow)
      (Iic (0 : ℝ) ∩ Ioo a 0) :=
  restrictIndexedCorrespondence (badRowTail X φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)

/-- A point of the limit `R` at a window time, as a point of the window limit flow. -/
def badRowWindowPoint [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (M : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
    (y : R.flow.Slice ⟨s, hs⟩) : (badRowWindow X φ R M a none).flow.SpaceTime :=
  ⟨⟨s, ⟨⟨hsw.2.le, hsw⟩, hs⟩⟩, y⟩

variable (E) in
/-- **Child (`Cor_RRstar_RR`, `R ⊆ R*`, Bamler III l.5264).** For every `𝔽`-limit
`(φ, R, C)` of bad rows with tolerances tending to zero, every window `Ioo a 0` and tail
`M` on which the standing assumptions `Setting` of Bamler II, Section 9.4 hold, every
regular point of the window limit flow is a point of smooth convergence. -/
def BadRowRegularStarStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (badRowWindow X φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (badRowWindow X φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (badRowWindow X φ R M a)),
      (badRowWindow X φ R M a none).flow.regularPart ⊆
        smoothSet (badRowWindowCorrespondence X φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat

variable (E) in
/-- **`ν^∞_s(ℛ_s ∖ ℛ*_s) = 0` on every window time.** Same hypotheses as
`BadRowRegularStarStatement`; for every window time `s` the regular points of `R_s` that
are not points of smooth convergence form a `ν^∞_s`-null set. -/
def RegularPartSmoothSetAeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (badRowWindow X φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (badRowWindow X φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (badRowWindow X φ R M a))
        (s : ℝ) (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0),
        (R.conjugate.probability ⟨s, hs⟩ : Measure (R.flow.Slice ⟨s, hs⟩))
          {y | (⟨⟨s, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ∧
            badRowWindowPoint X φ R M a hs hsw y ∉
              smoothSet (badRowWindowCorrespondence X φ R C M a) (∅ ∩ Ioo a 0)
                hI hIn hcompat} = 0

variable (E) in
/-- **`ν^∞_s` is carried by `ℛ*_s` for almost every window time.** Same hypotheses as
`BadRowRegularStarStatement`, together with `SingularNullAeBelowTop R`. -/
def SmoothSetCarriesAeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (badRowFamily X φ R o).flow)
        (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → SingularNullAeBelowTop R → ∀ (a : ℝ) (M : ℕ),
      Setting (badRowWindow X φ R M a) (badRowWindowCorrespondence X φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (badRowWindow X φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (badRowWindow X φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (badRowWindow X φ R M a)),
        ∀ᵐ s ∂(volume : Measure ℝ), ∀ (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0),
          (R.conjugate.probability ⟨s, hs⟩ : Measure (R.flow.Slice ⟨s, hs⟩))
            {y | badRowWindowPoint X φ R M a hs hsw y ∉
              smoothSet (badRowWindowCorrespondence X φ R C M a) (∅ ∩ Ioo a 0)
                hI hIn hcompat} = 0

/-- **Regular points of `R` at window times are regular in the window flow**
(`isRegularPoint_restrict_iff`; the window is open and order-connected in `R.times = Iic 0`
and every window time is a left-accumulation time). -/
theorem badRowWindowPoint_mem_regularPart [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) (M : ℕ) (a : ℝ) {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
    (y : R.flow.Slice ⟨s, hs⟩)
    (hy : (⟨⟨s, hs⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) :
    badRowWindowPoint X φ R M a hs hsw y ∈ (badRowWindow X φ R M a none).flow.regularPart := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (badRowWindowPoint X φ R M a hs hsw y)).mpr hy

/-- **`ν^∞_s(ℛ_s ∖ ℛ*_s) = 0`, closed over `Cor_RRstar_RR`.** The set is empty. -/
theorem regularPartSmoothSetAe_of_regularStar {n : ℕ}
    (hstar : BadRowRegularStarStatement.{u} E n) :
    RegularPartSmoothSetAeStatement.{u} E n := by
  intro _ hn Y X hlim φ R C hX a M hS hI hIn hcompat s hs hsw
  refine measure_mono_null (fun y hy => ?_) measure_empty
  exact hy.2 (hstar hn Y X hlim φ R C hX a M hS hI hIn hcompat
    (badRowWindowPoint_mem_regularPart X φ R hX.2.1 M a hs hsw y hy.1))

/-- **`ν^∞_s` is carried by `ℛ*_s` for almost every window time**, closed over
`Cor_RRstar_RR`: off `ℛ*` a point is singular, and the singular part is null. -/
theorem smoothSetCarriesAe_of_regularStar {n : ℕ}
    (hstar : BadRowRegularStarStatement.{u} E n) :
    SmoothSetCarriesAeStatement.{u} E n := by
  intro _ hn Y X hlim φ R C hX hnull a M hS hI hIn hcompat
  filter_upwards [hnull] with s hs0 hs hsw
  refine measure_mono_null (fun y hy => ?_) (hs0 hs hsw.2)
  intro hreg
  exact hy (hstar hn Y X hlim φ R C hX a M hS hI hIn hcompat
    (badRowWindowPoint_mem_regularPart X φ R hX.2.1 M a hs hsw y hreg))

end RicciFlow.Bamler.Structure
