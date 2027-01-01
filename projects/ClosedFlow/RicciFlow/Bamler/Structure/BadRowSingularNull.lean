/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.Structure.ParabolicCoverNullity

/-! # The singular part of a bad-row limit is null at almost every time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5893–5894: the `𝔽`-limit `eq_F_convergence_codim_2` of the bad rows has
`dim 𝒮 ≤ n + 1` in the sense of `Thm_SS_dimension_bound_limit` and
`ν^∞_t(𝒮_t) = 0` for almost every `t < 0`.

## Choice of formulation

The good-region consumer (`CodimTwoGoodRegionChildren.lean`) already splits the
row-level smallness of `{r_Rm < ρ}` into the limit-level statement
`CodimTwoLimitSingularNullGen` and the transfer to the rows (part 2 of
`RegularPartSmoothConvergenceStatement`, line 5895). We therefore freeze the
limit-level statement, verbatim:

* `BadRowSingularNullStatementGen E n` is literally `CodimTwoLimitSingularNullGen E n`
  (`badRowSingularNullStatementGen_iff`, by `Iff.rfl`): every `IsBadRowSlabLimit`
  satisfies `SingularNullAeBelowTop`.

## Children and their source lines

* `BadRowLimitParabolicMassGen E n` — `Lem_nu_Pstar_bound` (lines 4668–4673) for the
  pole measure: at times `s ∈ [u, v]`, `v < 0`, the limit conjugate measure of a
  parabolic neighbourhood `P*(z; r)` is at most `C r^n`. This is the bad-row instance
  of the proved model-generic factory
  `exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point`; only the
  translation of the slab pairs and a tail reindexing are missing.
* `BadRowLimitSingularCoverGen E n` — `Thm_SS_dimension_bound_limit`(a)
  (lines 4988–4995; `Prop_cover_sublevel_tdrrm`, lines 4931–4935) with `Δ = 1`
  (`dim 𝒮 ≤ n + 1`, line 5893): each band `[u, v]`, `v < 0`, is exhausted by
  countably many pieces `U A` (the sets `P*(x_∞; A, u)` cut to the band), and the
  singular part of each piece is covered by `N ≤ C r^{-n-1-η}` neighbourhoods `P*(q; r)`
  centred on it.

## What is proved

* `badRowLimit_singularNull_on_piece`: the sublevel-cover nullity
  (`radius_zero_local_nullity_of_sublevel_covers`, the proved model-free core of
  `radius_zero_local_nullity_of_original_sequence_sublevel_covers`), for model `E`, on
  bad-row limits with pole `0`, applied to the singular indicator radius.
  This is the generalization of the existing `𝓡 n` lemma, line 5017 ("(b) follows
  from (a) combined with `Lem_nu_Pstar_bound`").
* `badRowSingularNullStatementGen_of_children`: countable union over bands
  `[-(m+1), -1/(j+1)]` and pieces (`exists_conull_slice_mass_zero_of_countable_cover`).
* `codimTwoLimitSingularNullGen_of_children`: the consumer child of
  `CodimTwoGoodRegionChildren.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology

attribute [local instance] Classical.propDecidable

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The frozen statement -/

variable (E) in
/-- **Frozen (lines 5893–5894).** Every `𝔽`-limit of bad rows with tolerances tending
to zero satisfies `ν^∞_s(𝒮_s) = 0` for almost every `s < 0`. Verbatim the child
`CodimTwoLimitSingularNullGen` of the good-region consumer. -/
def BadRowSingularNullStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → SingularNullAeBelowTop R

/-- The frozen statement is the consumer's child. -/
theorem badRowSingularNullStatementGen_iff {n : ℕ} :
    BadRowSingularNullStatementGen.{u} E n ↔ CodimTwoLimitSingularNullGen.{u} E n :=
  Iff.rfl

/-! ## The children -/

variable (E) in
/-- **Child (`Lem_nu_Pstar_bound`, lines 4668–4673, for the pole measure).** On an
`𝔽`-limit of bad rows, for a band `[u, v]` below the top and a buffer `a < u`, the
limit conjugate measure at times of the band of a parabolic neighbourhood of radius
`r` (with `r² ≤ σ/4`) centred at time `≥ a + σ` is at most `C r^n`. -/
def BadRowLimitParabolicMassGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ {a u v σ : ℝ}, a < u → u ≤ v → v < 0 → 0 < σ →
        ∃ Cmass : ℝ, 0 < Cmass ∧
          ∀ z : R.flow.SpaceTime, a + σ ≤ (z.time : ℝ) →
            ∀ s : R.times, (s : ℝ) ∈ Icc u v →
              ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
                ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                  (R.conjugate.probability s : Measure (R.flow.Slice s))
                    {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
                      R.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb} ≤
                    ENNReal.ofReal (Cmass * (r : ℝ) ^ n)

variable (E) in
/-- **Child (`Thm_SS_dimension_bound_limit`(a), lines 4988–4995, with `Δ = 1`,
line 5893).** On an `𝔽`-limit of bad rows, every band `[u, v]` below the top is
exhausted by countably many pieces `U A`, and for small `r` the singular part of each
piece is covered by at most `C₀ r^{-n-2+1-η}` parabolic neighbourhoods `P*(q; r)`
centred on it. -/
def BadRowLimitSingularCoverGen (n : ℕ) : Prop :=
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
                (c : Set R.flow.SpaceTime) ⊆ R.flow.singularPart ∩ U A ∧
                (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
                ∀ z ∈ U A, z ∈ R.flow.singularPart →
                  ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                    z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-! ## The singular indicator radius -/

/-- The radius that vanishes exactly on the singular part and is infinite elsewhere. -/
def singularRadius {I : Set ℝ} (F : MetricFlow.{u} I) : F.SpaceTime → ℝ≥0∞ :=
  fun z => if z ∈ F.singularPart then 0 else ⊤

theorem singularRadius_le_coe_iff {I : Set ℝ} (F : MetricFlow.{u} I) (z : F.SpaceTime)
    (r : ℝ≥0) : singularRadius F z ≤ (r : ℝ≥0∞) ↔ z ∈ F.singularPart := by
  by_cases hz : z ∈ F.singularPart <;> simp [singularRadius, hz]

theorem singularRadius_eq_zero_iff {I : Set ℝ} (F : MetricFlow.{u} I) (z : F.SpaceTime) :
    singularRadius F z = 0 ↔ z ∈ F.singularPart := by
  by_cases hz : z ∈ F.singularPart <;> simp [singularRadius, hz]

/-- The points of the singular part strictly below the top. -/
def belowTopSingular {I : Set ℝ} (F : MetricFlow.{u} I) : Set F.SpaceTime :=
  {z | z ∈ F.singularPart ∧ (z.time : ℝ) < 0}

/-! ## The glue -/

/-- **Sublevel-cover nullity on one piece** (the model-`E`, pole-`0` form of
`radius_zero_local_nullity_of_original_sequence_sublevel_covers`). Given the mass
bound and a Minkowski cover of the singular part of a piece `U` of the band `[u, v]`,
the singular part of `U` is null at almost every time of the band. -/
theorem badRowLimit_singularNull_on_piece {n : ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hTimes : OrdConnected R.times) (hRt : R.times = Iic 0) {u v r₀ C₀ η : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hη1 : η < 1)
    (U : Set R.flow.SpaceTime) (hUt : ∀ z ∈ U, (z.time : ℝ) ∈ Icc u v)
    {Cmass : ℝ} (hCm : 0 < Cmass)
    (hmass : ∀ z : R.flow.SpaceTime, u - 1 + 1 ≤ (z.time : ℝ) →
      ∀ s : R.times, (s : ℝ) ∈ Icc u v →
        ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ 1 / 4 →
          ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
            (R.conjugate.probability s : Measure (R.flow.Slice s))
              {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
                R.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb} ≤
              ENNReal.ofReal (Cmass * (r : ℝ) ^ n))
    (hcov : ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
      ∃ c : Finset R.flow.SpaceTime,
        (c : Set R.flow.SpaceTime) ⊆ R.flow.singularPart ∩ U ∧
        (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
        ∀ z ∈ U, z ∈ R.flow.singularPart →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
            z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : R.times, (t : ℝ) ∈ G →
        (R.conjugate.probability t : Measure (R.flow.Slice t))
          {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈ belowTopSingular R.flow ∩ U} = 0 := by
  have ha : u - 1 ∈ R.times := by
    rw [hRt]
    exact mem_Iic.mpr (by linarith)
  have hU : ∀ z ∈ U, u - 1 + 1 ≤ (z.time : ℝ) := fun z hz => by
    linarith [(hUt z hz).1]
  obtain ⟨⟨G, hG, hGc, hG0⟩, -⟩ :=
    radius_zero_local_nullity_of_sublevel_covers R.flow R.conjugate (Δ := 1)
      hTimes ha one_pos hr₀ hC₀ hCm hη (by rw [Nat.cast_one]; exact hη1)
      (singularRadius R.flow) U (fun q hq s hs r hr => hmass q (hU q hq) s hs r hr) hU
      (fun r hr => by
        obtain ⟨c, hc, hcard, hcz⟩ := hcov r hr
        refine ⟨c, fun z hz => ?_, hcard, fun z hz hRz =>
          hcz z hz ((singularRadius_le_coe_iff _ _ r).mp hRz)⟩
        have hz' := hc hz
        exact (And.intro hz'.2 ((singularRadius_le_coe_iff _ _ r).mpr hz'.1) : _ ∧ _))
  refine ⟨G, hG, hGc, fun t ht => ?_⟩
  by_cases htb : (t : ℝ) ∈ Icc u v
  · refine measure_mono_null (fun y hy => ?_) (hG0 t htb ht)
    have hy' : (⟨t, y⟩ : R.flow.SpaceTime) ∈ belowTopSingular R.flow ∩ U := hy
    have hy1 : (⟨t, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart ∧
        (((⟨t, y⟩ : R.flow.SpaceTime).time : ℝ) < 0) := hy'.1
    exact (And.intro hy'.2 ((singularRadius_eq_zero_iff _ _).mpr hy1.1) : _ ∧ _)
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    have hy' : (⟨t, y⟩ : R.flow.SpaceTime) ∈ belowTopSingular R.flow ∩ U := hy
    exact (htb (hUt _ hy'.2)).elim

/-- **The frozen statement over its two children.** -/
theorem badRowSingularNullStatementGen_of_children {n : ℕ}
    (hmass : BadRowLimitParabolicMassGen.{u} E n)
    (hcov : BadRowLimitSingularCoverGen.{u} E n) :
    BadRowSingularNullStatementGen.{u} E n := by
  intro _ hdim Y X hlim φ R C hL
  have hL' := hL
  obtain ⟨-, hRt, -⟩ := hL'
  have hTimes : OrdConnected R.times := by
    rw [hRt]
    exact ordConnected_Iic
  have hband (m j : ℕ) : -((m : ℝ) + 1) ≤ -(1 / ((j : ℝ) + 1)) := by
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hneg (j : ℕ) : -(1 / ((j : ℝ) + 1)) < 0 := by
    have : 0 < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose U hUt hUcov hUc using fun m j => hcov hdim Y X hlim φ R C hL (hband m j) (hneg j)
  have hcover : belowTopSingular R.flow ⊆ ⋃ p : ℕ × ℕ × ℕ, U p.1 p.2.1 p.2.2 := by
    intro z hz
    have hz' : z ∈ R.flow.singularPart ∧ (z.time : ℝ) < 0 := hz
    obtain ⟨m, hm⟩ := exists_nat_ge (-(z.time : ℝ))
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (neg_pos.mpr hz'.2)
    obtain ⟨A, hA⟩ := hUcov m j z hz'.1 ⟨by linarith, by linarith⟩
    exact mem_iUnion.mpr ⟨(m, j, A), hA⟩
  have hlocal : ∀ p : ℕ × ℕ × ℕ, ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : R.times, (t : ℝ) ∈ G →
        (R.conjugate.probability t : Measure (R.flow.Slice t))
          {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈
            belowTopSingular R.flow ∩ U p.1 p.2.1 p.2.2} = 0 := by
    rintro ⟨m, j, A⟩
    obtain ⟨r₀, C₀, η, hr₀, hC₀, hη, hη1, hcovA⟩ := hUc m j A
    obtain ⟨Cm, hCm, hmassA⟩ := hmass hdim Y X hlim φ R C hL
      (by linarith : -((m : ℝ) + 1) - 1 < -((m : ℝ) + 1)) (hband m j) (hneg j) one_pos
    exact badRowLimit_singularNull_on_piece hTimes hRt (hband m j) (hneg j) hr₀ hC₀ hη hη1
      (U m j A) (hUt m j A) hCm hmassA hcovA
  obtain ⟨G, -, hGc, hzero⟩ :=
    exists_conull_slice_mass_zero_of_countable_cover R.flow R.conjugate
      (belowTopSingular R.flow) (fun p : ℕ × ℕ × ℕ => U p.1 p.2.1 p.2.2) hcover hlocal
  have hGae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ G := mem_ae_iff.mpr hGc
  unfold SingularNullAeBelowTop
  filter_upwards [hGae] with s hs hsT hsneg
  exact measure_mono_null (fun x hx => (And.intro hx hsneg : _ ∧ _)) (hzero ⟨s, hsT⟩ hs)

/-- **The consumer child** `CodimTwoLimitSingularNullGen` of
`CodimTwoGoodRegionChildren.lean`, over the two children of this file. -/
theorem codimTwoLimitSingularNullGen_of_children {n : ℕ}
    (hmass : BadRowLimitParabolicMassGen.{u} E n)
    (hcov : BadRowLimitSingularCoverGen.{u} E n) :
    CodimTwoLimitSingularNullGen.{u} E n :=
  badRowSingularNullStatementGen_iff.mp (badRowSingularNullStatementGen_of_children hmass hcov)

end RicciFlow.Bamler.Structure
