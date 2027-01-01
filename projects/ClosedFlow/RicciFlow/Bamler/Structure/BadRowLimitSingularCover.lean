/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowSingularNull

/-! # Centring the singular cover of a bad-row limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_SS_dimension_bound_limit`(a)
(lines 4988–4995) asks for centres `x'_i ∈ 𝒮 ∩ P*(x_∞; A, -T)`, while its proof (line 5014)
quotes `Prop_cover_sublevel_tdrrm` (line 4931), whose centres lie only in
`{r̃_Rm ≤ r} ∩ P*(x_∞; A, -T)`, not on `𝒮`. The passage between the two is a doubling of
radii, proved here.

## The child

* `BadRowLimitSingularFreeCoverGen E n` — `Prop_cover_sublevel_tdrrm` with `Δ = 1`
  (line 5893), letting `r̃_Rm ≤ r` contain `𝒮 ⊆ 𝒮* = {r̃_Rm = 0}`: every band `[u, v]`,
  `v < 0`, is exhausted by countably many pieces `U A`, and for small `r` the singular part
  of each piece is covered by at most `C₀ r^{-n-2+1-η}` neighbourhoods `P*(q; r)` with
  arbitrary centres `q`.

## What is proved

* `mem_parabolicNeighborhood_of_mem_half`: two points `z, y` of `P*(q; r/2)` satisfy
  `y ∈ P*(z; r)` (backward monotonicity of `W₁`, symmetry, and the two-centre containment
  `parabolicNeighborhood_subset_of_mem_of_le`).
* `badRowLimitSingularCoverGen_of_children`: the child `BadRowLimitSingularCoverGen` of
  `BadRowSingularNull.lean`, by applying the free cover at radius `r/2`, replacing each
  centre meeting `𝒮 ∩ U A` by such a point, and absorbing `2^{-e}` into the constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology

attribute [local instance] Classical.propDecidable

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (`Prop_cover_sublevel_tdrrm`, line 4931, with `Δ = 1`, line 5893).** On an
`𝔽`-limit of bad rows, every band `[u, v]` below the top is exhausted by countably many
pieces `U A` (the sets `P*(x_∞; A, u)` cut to the band), and for small `r` the singular
part of each piece is covered by at most `C₀ r^{-n-2+1-η}` parabolic neighbourhoods
`P*(q; r)`, with centres anywhere (the source's centres lie in `{r̃_Rm ≤ r}`, which
contains `𝒮* ⊇ 𝒮`). -/
def BadRowLimitSingularFreeCoverGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ {u v : ℝ}, u ≤ v → v < 0 →
        ∃ U : ℕ → Set R.flow.SpaceTime,
          (∀ A, ∀ z ∈ U A, (z.time : ℝ) ∈ Icc u v) ∧
          (∀ z ∈ R.flow.singularPart, (z.time : ℝ) ∈ Icc u v → ∃ A, z ∈ U A) ∧
          ∀ A, ∃ r₀ C₀ η : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < η ∧ η < 1 ∧
            ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
              ∃ c : Finset R.flow.SpaceTime,
                (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
                ∀ z ∈ U A, z ∈ R.flow.singularPart →
                  ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                    z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Doubling for parabolic neighbourhoods.** Two points `z, y` of `P*(q; r/2)` satisfy
`y ∈ P*(z; r)`. -/
theorem mem_parabolicNeighborhood_of_mem_half {I : Set ℝ} (F : MetricFlow.{u} I)
    (q z y : F.SpaceTime) (r : ℝ≥0) (hb : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I)
    (hb₂ : (z.time : ℝ) - (r ^ 2 / 2 : ℝ≥0) ∈ I) (hbz : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (hz : z ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb)
    (hy : y ∈ F.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb) :
    y ∈ F.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hbz := by
  have hr : (((r / 2) ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 / 4 := by push_cast; ring
  have hr2 : ((r ^ 2 / 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 / 2 := by push_cast; ring
  have hq : q ∈ F.parabolicNeighborhood z (r / 2) (r ^ 2 / 2) (r ^ 2 / 2) hb₂ := by
    rcases hz with ⟨hlow, hup, hcost⟩
    have hlow' : (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ≤ z.time := hlow
    rw [hr] at hlow' hup
    have hbq : (⟨(z.time : ℝ) - (r ^ 2 / 2 : ℝ≥0), hb₂⟩ : I) ≤ q.time := by
      change (z.time : ℝ) - (r ^ 2 / 2 : ℝ≥0) ≤ q.time
      rw [hr2]
      nlinarith [sq_nonneg (r : ℝ)]
    refine ⟨hbq, ?_, ?_⟩
    · rw [hr2]
      nlinarith [sq_nonneg (r : ℝ)]
    · let bz : I := ⟨(z.time : ℝ) - (r ^ 2 / 2 : ℝ≥0), hb₂⟩
      let bq : I := ⟨(q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0), hb⟩
      have hzq : bz ≤ bq := by
        change (z.time : ℝ) - (r ^ 2 / 2 : ℝ≥0) ≤ (q.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0)
        rw [hr, hr2]
        nlinarith [sq_nonneg (r : ℝ)]
      have hbqq : bq ≤ q.time := sub_le_self _ (NNReal.coe_nonneg _)
      calc
        _ ≤ wassersteinOnePrimal (F.kernelProbability bq z.time hlow z.point)
            (F.kernelProbability bq q.time hbqq q.point) :=
          F.wassersteinOnePrimal_kernel_mono_of_terminal_times bz bq z.time q.time hzq hlow
            hbqq z.point q.point
        _ = _ := wassersteinOnePrimal_comm _ _
        _ < _ := hcost
  refine F.parabolicNeighborhood_subset_of_mem_of_le q z (r / 2) (r / 2) ((r / 2) ^ 2)
    (r ^ 2 / 2) ((r / 2) ^ 2) (r ^ 2 / 2) r (r ^ 2) (r ^ 2) ?_ ?_ ?_ hb hb₂ hbz hq hy
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg (r : ℝ)]
  · rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg (r : ℝ)]

/-- **The centred cover over the free cover.** Apply the free cover at radius `r/2`, keep
the centres whose neighbourhood meets `𝒮 ∩ U A`, replace each by such a point, and use
`mem_parabolicNeighborhood_of_mem_half`; the factor `2^{-e}` goes into the constant. -/
theorem badRowLimitSingularCoverGen_of_children {n : ℕ}
    (hfree : BadRowLimitSingularFreeCoverGen.{u} E n) :
    BadRowLimitSingularCoverGen.{u} E n := by
  intro _ hdim Y X hlim φ R C hL u v huv hv
  have hRt : R.times = Iic 0 := hL.2.1
  obtain ⟨U, hUt, hUcov, hUc⟩ := hfree hdim Y X hlim φ R C hL huv hv
  refine ⟨U, hUt, hUcov, fun A => ?_⟩
  obtain ⟨r₀, C₀, η, hr₀, hC₀, hη, hη1, hc⟩ := hUc A
  refine ⟨r₀, C₀ / (2 : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - η), η, hr₀, by positivity,
    hη, hη1, fun r hr => ?_⟩
  have hr2 : ((r / 2 : ℝ≥0) : ℝ) ∈ Ioc (0 : ℝ) r₀ := by
    push_cast
    exact ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
  obtain ⟨c', hcard, hcov⟩ := hc (r / 2) hr2
  have hmemI : ∀ (z : R.flow.SpaceTime) (T : ℝ≥0), (z.time : ℝ) - T ∈ R.times := by
    have hle : ∀ x : ℝ, x ∈ R.times → x ≤ 0 := fun x hx => by
      rw [hRt] at hx
      exact hx
    have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => by
      rw [hRt]
      exact hx
    intro z T
    exact hmem _ ((sub_le_self _ T.coe_nonneg).trans (hle _ z.time.2))
  let good : R.flow.SpaceTime → Prop := fun q => ∃ z, z ∈ R.flow.singularPart ∩ U A ∧
    z ∈ R.flow.parabolicNeighborhood q (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) (hmemI q _)
  let pick : R.flow.SpaceTime → R.flow.SpaceTime := fun q =>
    if h : good q then h.choose else q
  have hpick : ∀ q (h : good q), pick q = h.choose := fun q h => dite_eq_left h
  refine ⟨(c'.filter good).image pick, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hgq : good q := (Finset.mem_filter.mp hq).2
    rw [hpick q hgq]
    exact hgq.choose_spec.1
  · have hle : (((c'.filter good).image pick).card : ℝ) ≤ c'.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine hle.trans (hcard.trans (le_of_eq ?_))
    push_cast
    rw [Real.div_rpow (NNReal.coe_nonneg r) zero_le_two]
    ring
  · intro z hzU hzS
    obtain ⟨q, hq, hb, hzq⟩ := hcov z hzU hzS
    have hgq : good q := ⟨z, ⟨hzS, hzU⟩, hzq⟩
    refine ⟨pick q, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hq, hgq⟩),
      hmemI _ _, ?_⟩
    rw [hpick q hgq]
    exact mem_parabolicNeighborhood_of_mem_half R.flow q _ z r (hmemI q _) (hmemI _ _)
      (hmemI _ _) hgq.choose_spec.2 hzq

end RicciFlow.Bamler.Structure
