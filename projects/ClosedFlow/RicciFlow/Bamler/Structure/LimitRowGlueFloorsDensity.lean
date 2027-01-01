/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsChildren
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-! # The floor of `v^∞` on compacta of `ℛ*` over pointwise positivity

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), with journal Theorem 9.12(d) for the density.

* `continuousAt_limitRowStarDensity`: `v^∞ = limitRowStarDensity R hR` is continuous at every
  point of `ℛ*`. In a regular chart `c` through `x = c(p, τ)`, `τ` interior to the chart times
  and `< 0`, the chart representation of `v^∞` solves the conjugate heat equation on a slab
  `[τ - η, τ + η/2]` (`isConjugateHeatOn_regularPartConjugateDensity`), so it is jointly
  continuous there, and `c` is an open embedding.
* `limitRowStarDensityFloor_of_pos`: `LimitRowStarDensityFloorStatement E` over the child
  `LimitRowStarDensityPosStatement E` (`v^∞ > 0` at every point of `ℛ*`): a continuous positive
  function has a positive minimum on a compact set.
* `limitRowStarDensityPos`: the child, proved. With `R.times = (-∞, 0]` the times
  `R.times ∩ (-∞, 0)` of `v^∞` are the non-terminal times of `R`, so `v^∞` is the canonical
  density `nonterminalDensity` (`regularPartConjugateDensity_congr_times`), which is positive on
  the regular part (`nonterminalDensity_pos_of_mem_regularPart`: strong maximum principle and
  full support), and `ℛ* ⊆ ℛ` (`limitRowStar_subset_regularPart`).
* `limitRowStarDensityFloor : LimitRowStarDensityFloorStatement E`, proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (`v^∞ > 0` on `ℛ*`).** In the situation of the gluing core, the limit density
`v^∞ = limitRowStarDensity R hR` is positive at every point of `ℛ*`.

*Why true* (journal Theorem 9.12(d) and Definition 5.1). Let `x = c(p, τ) ∈ ℛ*`, `c` a regular
chart, `τ < 0` interior to the chart times. In `c` the chart representation `w(σ, y)` of `v^∞`
is a nonnegative smooth solution of the conjugate heat equation of the chart Ricci flow
(`isConjugateHeatOn_regularPartConjugateDensity`, `regularPartConjugateDensity_nonneg`). If
`w(τ, p) = 0`, the strong maximum principle (`conjugateHeat_zero_on_of_zero`, on a connected
coordinate ball `U ∋ p`) gives `w = 0` on `[τ, τ + η) × U`. Then for `σ ∈ (τ, τ + η)` the measure
`ν^∞_σ` vanishes on the slice image `c_σ(U)` (`comap_eq_withDensity_regularPartConjugateDensity`),
an open nonempty subset of the slice; this contradicts the full support of `ν^∞_σ`
(`MetricFlowPair.fullSupport`). -/
def LimitRowStarDensityPosStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, 0 < limitRowStarDensity R hZ.2.1 x

/-! ## Continuity of `v^∞` on `ℛ*` -/

/-- **`v^∞` is continuous at the points of `ℛ*`.** See the module docstring. -/
theorem continuousAt_limitRowStarDensity [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) {x : R.flow.SpaceTime}
    (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ContinuousAt (limitRowStarDensity R hR) x := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  obtain ⟨c, hct, ⟨p, τ⟩, hpτ⟩ := limitRowStar_subset_regularPart hR hS hI hIn hcompat hx
  have hx0 : (x.time : ℝ) < 0 := hx.1.2
  have hτx : (τ : ℝ) = x.time := by rw [← hpτ, RegularChart.toSpaceTime_time]
  have hIic : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds hx0) fun r hr => hmem r hr
  rw [nhdsWithin_eq_nhds.2 hIic] at hct
  have hτi : (τ : ℝ) ∈ interior c.times ∩ Iio 0 := by
    rw [hτx]
    exact ⟨mem_interior_iff_mem_nhds.2 hct, hx0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio) _ hτi
  have hin : ∀ r : ℝ, |r - τ| < ε → r ∈ interior c.times ∩ Iio 0 := fun r hr =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hr)
  have hopen : ∀ r : ℝ, |r - τ| < ε → r ∈ c.openTimes := fun r hr =>
    ⟨interior_subset (hin r hr).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hin r hr).1)⟩
  have hJ : ∀ r : ℝ, |r - τ| < ε → r ∈ R.times ∩ Iio 0 := fun r hr =>
    ⟨hmem r (hin r hr).2.le, (hin r hr).2⟩
  have h1 : |((τ : ℝ) - ε / 2) - τ| < ε := by
    rw [show ((τ : ℝ) - ε / 2) - τ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have h2 : |((τ : ℝ) + ε / 4) - τ| < ε := by
    rw [show ((τ : ℝ) + ε / 4) - τ = ε / 4 by ring, abs_of_pos (by linarith)]
    linarith
  have h3 : |((τ : ℝ) + ε / 2) - τ| < ε := by
    rw [show ((τ : ℝ) + ε / 2) - τ = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    ((τ : ℝ) - ε / 2) ((τ : ℝ) + ε / 4) (hJ _ h1) (hopen _ h1) (hJ _ h2) (hopen _ h2)
    ⟨(τ : ℝ) + ε / 2, hJ _ h3, hopen _ h3, by linarith⟩ (by linarith)
  have hwc := hheat.jointCont.continuousAt (x := ((τ : ℝ), p))
    (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem)
  have hcomp : ContinuousAt ((limitRowStarDensity R hR) ∘ c.toSpaceTime) (p, τ) := by
    refine ContinuousAt.congr (hwc.comp (f := fun q : c.Carrier × c.times => ((q.2 : ℝ), q.1))
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousAt)
      (Eventually.of_forall fun q => ?_)
    exact (dite_eq_left q.2.2).trans rfl
  rw [← hpτ]
  exact c.isOpenEmbedding_toSpaceTime.continuousAt_iff.1 hcomp

/-! ## The floor -/

/-- **The floor of `v^∞` on compacta of `ℛ*` over pointwise positivity**: `v^∞` is continuous
on the compact `K ⊆ ℛ*` (`continuousAt_limitRowStarDensity`), so it attains its minimum at some
`x₀ ∈ K`, and `v^∞(x₀) > 0` by the child. -/
theorem limitRowStarDensityFloor_of_pos (hpos : LimitRowStarDensityPosStatement.{u} E) :
    LimitRowStarDensityFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat K hK hKs
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun x hx => absurd (hK0 ▸ hx) (notMem_empty x)⟩
  have hc : ContinuousOn (limitRowStarDensity R hZ.2.1) K := fun x hx =>
    (continuousAt_limitRowStarDensity hZ.2.1 hS hI hIn hcompat (hKs hx)).continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hc
  exact ⟨limitRowStarDensity R hZ.2.1 x₀,
    hpos Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat x₀ (hKs hx₀), fun x hx => hmin hx⟩

/-! ## Positivity of `v^∞` on `ℛ*` -/

/-- The density `regularPartConjugateDensity` depends on its time set only through the set:
equal time sets give equal densities. -/
theorem regularPartConjugateDensity_congr_times {I : Set ℝ} {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) {J₁ J₂ : Set ℝ} (h : J₁ = J₂) (hJI₁ : J₁ ⊆ I) (hJI₂ : J₂ ⊆ I)
    (hJc₁ : J₁.OrdConnected) (hJc₂ : J₂.OrdConnected) :
    regularPartConjugateDensity hJI₁ hJc₁ (ConjugateHeatFlow.restrict F μ hJI₁) =
      regularPartConjugateDensity hJI₂ hJc₂ (ConjugateHeatFlow.restrict F μ hJI₂) := by
  subst h
  rfl

/-- **`v^∞ > 0` on `ℛ*`** (`LimitRowStarDensityPosStatement`), proved. See the module
docstring. -/
theorem limitRowStarDensityPos : LimitRowStarDensityPosStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat x hx
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hI₀ : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hx0 : (x.time : ℝ) < 0 := hx.1.2
  have hpos := nonterminalDensity_pos_of_mem_regularPart R hI₀
    (limitRowStar_subset_regularPart hR hS hI hIn hcompat hx)
    ⟨(x.time : ℝ) - 1, hmem _ (by linarith), by linarith⟩ ⟨0, hmem 0 le_rfl, hx0⟩
  have hJ : R.times ∩ Iio 0 = nonterminalTimes R.times := by
    ext t
    refine ⟨fun h => ⟨h.1, 0, hmem 0 le_rfl, h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨r, hr, htr⟩ := h.2
    have hr0 : r ≤ 0 := by rw [hR] at hr; exact hr
    exact lt_of_lt_of_le htr hr0
  have heq : limitRowStarDensity R hZ.2.1 = nonterminalDensity hI₀ R.conjugate :=
    regularPartConjugateDensity_congr_times R.conjugate hJ _ _ _ _
  rw [heq]
  exact hpos

/-- **The floor of `v^∞` on compacta of `ℛ*`** (`LimitRowStarDensityFloorStatement`), proved:
`limitRowStarDensityFloor_of_pos` over `limitRowStarDensityPos`. -/
theorem limitRowStarDensityFloor : LimitRowStarDensityFloorStatement.{u} E :=
  limitRowStarDensityFloor_of_pos limitRowStarDensityPos

end RicciFlow.Bamler.Structure
