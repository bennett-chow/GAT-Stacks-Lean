/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergence
import RicciFlow.Bamler.Structure.RegularPartMass
import RicciFlow.Bamler.Structure.CodimTwoKernelTailAtAge

/-! # Compactness and nonemptiness of the regular slice `ℛ_{-a}` over named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, l.5430)
and Definition 9.30; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Thm_XX_reg_determines_XX_intro` (l.512–523), as used in the proof of `Prop_eps_reg_codim_2`
(l.5915–5949), with `k = n - 1`, `Δ = 1`.

Two frozen Lane C children of `CodimTwoBadRowSliceConvergence.lean` are closed here over three
new children:

* `CodimTwoBadRowRegularScaleSubconvergeStatement E n` (**subconvergence within `C`**): row
  points at time `T - a` with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` subconverge within `C` to some point of
  the limit;
* `CodimTwoBadRowRegularScaleLimitCompactStatement E n` (**regularity of the limits**): for
  every `ρ > 0` one compact `K ⊆ ℛ_{-a}` contains every such limit point;
* `CodimTwoBadRowRegularScalePointExistsStatement E n` (**existence of regular-scale row
  points**): for some `ρ > 0`, eventually the row at time `T - a` has a point with `r_Rm ≥ ρ`
  and `f ≤ ρ⁻¹`.

## Proved here

* `codimTwoBadRowRegularScaleCompactness_of_children`: the frozen
  `CodimTwoBadRowRegularScaleCompactnessStatement E n` from the first two;
* `codimTwoBadRowRegularSliceNonempty_of_compactness`: the frozen
  `CodimTwoBadRowRegularSliceNonemptyStatement E n` from the compactness statement and the third;
* `codimTwoBadRowRegularSliceNonempty_of_children`: the composite.

Bamler II's clause-(C) capture of Lane B (`LimitRowAlongCaptureSubconvergeStatement`) is not
used: it is stated for limit rows on `Setting` windows at relative times `≥ -1`, while here the
time is `-a ∈ (-2, -1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (subconvergence within `C` of regular-scale row points; Bamler I Gaussian upper
bound, Bamler II compactness of points within a correspondence).** Along an `𝔽`-limit
`(φ, R, C)` of bad rows with tolerances tending to zero, at an age `a ∈ (1, 2)`, row points
`x_k` of a subsequence `κ` with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at time `T - a` have a further
subsequence converging within `C` to a point of the limit.

Why true. Pass to a further subsequence along which `shiftStart < -a` (tolerances tend to `0`),
so the points lie in the slabs at the relative time `-a`. `f ≤ ρ⁻¹` is
`K(p, T; x_k, T - a) ≥ c(ρ, a, n) > 0`. The Nash entropy floor `N_{p,T}(1) ≥ -Y` and the lower
scalar bound on the long window give `N_{p,T}(a) ≥ -Y - (n/2) log 2`, so the Gaussian upper
bound bounds `d_{T-a}(x_k, z_k)` for `H_n`-centres `z_k`, hence `d_{W₁}(ν_{x_k}, ν_{p,T})`.
Compactness of conjugate heat flows within the correspondence (complete separable `C`-spaces,
future continuous limit) gives a further subsequence whose kernels converge within `C`, and the
curvature-radius floor (smooth convergence on `P(x_k; ρ)`, `Thm_conv_parab_nbhd`(b)) makes the
limit the kernel of a point of `R` at time `-a`. This is the bad-row form at the time `-a` of
Lane B's `LimitRowAlongCaptureSubconvergeStatement`, which only covers times `≥ -1`. -/
def CodimTwoBadRowRegularScaleSubconvergeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (X (φ (κ k))).M,
          (∀ k, ENNReal.ofReal ρ ≤
              curvatureRadius (X (φ (κ k))).S (x k) ((X (φ (κ k))).T - a) ∧
            (X (φ (κ k))).potential ((X (φ (κ k))).T - a) (x k) ≤ ρ⁻¹) →
          ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ p : R.flow.SpaceTime,
            LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C (κ ∘ κ')
              (fun _ => -a) (fun k => x (κ' k)) p

variable (E) in
/-- **Child (the limits of regular-scale row points lie in one compact subset of `ℛ_{-a}`;
Bamler II Definition 9.30, Theorem 9.31(a), (c), (e)).** In the
situation of `CodimTwoBadRowRegularScaleSubconvergeStatement`, for every `ρ > 0` there is a
compact `K ⊆ ℛ_{-a}` such that every within-`C` limit `p` of row points of a subsequence with
`r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at time `T - a` is (the inclusion of) a point of `K`.

Why true. The radius floor and volume noncollapsing give a witness of Definition 9.30 at `p`, so
`p ∈ ℛ*`, hence `p ∈ ℛ` by Bamler II Theorem 9.31(a) (`ℛ* ⊂ ℛ^∞`, synthflow31 l.5431;
no use of `ℛ = ℛ*` or Bamler III `Cor_RRstar_RR`), at time `-a` (convergence within `C`
preserves times), in an `n`-dimensional chart
(Theorem 9.31(a)), with `r_Rm(p) ≥ ρ` and `v^∞(p) ≥ c(ρ, a, n)` (Theorem 9.31(e), the kernel
densities converge). `K := {z ∈ ℛ_{-a} : r_Rm(z) ≥ ρ, v^∞(z) ≥ c}` is compact: closed (a limit of
points with `r_Rm ≥ ρ` lies in a regular ball of radius `ρ/2` about a near point), totally
bounded and bounded (disjoint `ρ/4`-balls about its points have `ν^∞_{-a}`-mass `≥ c' > 0`, and
the total mass is `1`), and complete in `𝒳_{-a}`. -/
def CodimTwoBadRowRegularScaleLimitCompactStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
        ∃ K : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K ∧
          ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (X (φ (κ k))).M,
            (∀ k, ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (κ k))).S (x k) ((X (φ (κ k))).T - a) ∧
              (X (φ (κ k))).potential ((X (φ (κ k))).T - a) (x k) ≤ ρ⁻¹) →
            ∀ p : R.flow.SpaceTime,
              LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ
                (fun _ => -a) x p →
              ∃ z ∈ K, sliceManifoldInclusion R.flow (-a) n z = p

variable (E) in
/-- **Child (existence of regular-scale row points at time `T - a`; Bamler III
`Thm_XX_reg_determines_XX_intro`(b), Bamler II Theorem 9.31(a)).** In the situation of
`CodimTwoBadRowRegularScaleSubconvergeStatement`, there is `ρ > 0` such that, eventually, the
row `X (φ k)` has a point with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at time `T - a`.

Why true. `ν^∞_{-a}(𝒮_{-a}) = 0` (Bamler III, Theorem 2.4(b), for every `t ∈ (-T∞, 0)`), so
`ν^∞_{-a}(ℛ_{-a}) = 1` and, by inner regularity, a compact `K ⊆ ℛ_{-a}` has `ν^∞_{-a}(K) ≥ 1/2`;
on `K` the limit curvature radius and density are bounded below. Theorem 9.31(a) carries `K`
into the rows: eventually `ψ_k(K)` has kernel mass `≥ 1/4`, with `r_Rm ≥ ρ₀` and kernel density
`≥ c > 0` there (`C⁰` convergence of `v_k ∘ ψ_k` to `v^∞`). Taking `ρ` below `ρ₀` and
`(|log c| + (n/2) |log(4πa)| + 1)⁻¹` gives the points. -/
def CodimTwoBadRowRegularScalePointExistsStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ᶠ k in atTop, ∃ x : (X (φ k)).M,
          ENNReal.ofReal ρ ≤ curvatureRadius (X (φ k)).S x ((X (φ k)).T - a) ∧
            (X (φ k)).potential ((X (φ k)).T - a) x ≤ ρ⁻¹

variable (E) in
/-- **Child (the singular slice does not carry all of the mass; Bamler III
`Thm_XX_reg_determines_XX_intro`(b), l.519, weakened).** In the situation of
`CodimTwoBadRowRegularScaleSubconvergeStatement`, `ν^∞_{-a}(𝒮_{-a}) < 1`.

Why true. Bamler III, Theorem 2.4(b), for every `t ∈ (-T∞, 0)`, gives `ν^∞_{-a}(𝒮_{-a}) = 0`.
This child asks only that the regular part `ℛ_{-a}` has positive `ν^∞_{-a}`-mass. -/
def CodimTwoBadRowSingularSliceNotFullStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ht : -a ∈ R.times,
        (R.conjugate.probability ⟨-a, ht⟩ : Measure (R.flow.Slice ⟨-a, ht⟩))
          {x | (⟨⟨-a, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} < 1

/-! ## Existence of regular-scale row points -/

/-- **Existence of regular-scale row points over the compact capture child and the
non-fullness of the singular slice.** A compact `K ⊆ ℛ_{-a}` of positive mass `m` (inner
regularity) is captured by `{r_Rm ≥ r₀}` up to `m/4`, the kernel tail `{K < δ}` has mass
`≤ m/4` (`codimTwoKernelTailAtAgeGen`), so `{r_Rm ≥ r₀, K ≥ δ}` is nonempty. -/
theorem codimTwoBadRowRegularScalePointExists_of_capture {n : ℕ}
    (hcap : RegularPartCompactCaptureStatement.{u} E n)
    (hfull : CodimTwoBadRowSingularSliceNotFullStatement.{u} E n) :
    CodimTwoBadRowRegularScalePointExistsStatement.{u} E n := by
  intro _ hdim Y X hlim φ R C hX a ha
  have ha0 : 0 < a := zero_lt_one.trans ha.1
  have ht : -a ∈ R.times := by
    rw [hX.2.1]
    exact mem_Iic.2 (by linarith)
  let ν : Measure (R.flow.Slice ⟨-a, ht⟩) := (R.conjugate.probability ⟨-a, ht⟩ : Measure _)
  let S : Set (R.flow.Slice ⟨-a, ht⟩) :=
    {x | (⟨⟨-a, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}
  have hS : ν S < 1 := hfull hdim Y X hlim φ R C hX a ha ht
  have hS'm := measurableSet_toMeasurable ν S
  have hcpos : 0 < ν (toMeasurable ν S)ᶜ := by
    rw [measure_compl hS'm (measure_ne_top ν _), measure_toMeasurable, measure_univ]
    exact tsub_pos_of_lt hS
  obtain ⟨K, hKsub, hKc, hKpos⟩ :=
    hS'm.compl.exists_lt_isCompact_of_ne_top (measure_ne_top ν _) hcpos
  have hKreg : ∀ y ∈ K, (⟨⟨-a, ht⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    intro y hy
    by_contra h
    exact hKsub hy (subset_toMeasurable ν S h)
  obtain ⟨r₀, hr₀, hev⟩ := hcap hdim Y X hlim φ R C hX a ha0 ht K hKc hKreg
  have hmtop : ν K ≠ ⊤ := measure_ne_top ν K
  have hm : 0 < (ν K).toReal := ENNReal.toReal_pos hKpos.ne' hmtop
  set η : ℝ := (ν K).toReal / 4 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, htail⟩ := codimTwoKernelTailAtAgeGen E n hdim Y X hlim a ha η hη
  have htail' := hX.1.tendsto_atTop.eventually htail
  refine ⟨min r₀ (|-Real.log δ - (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (4 * Real.pi * a)| + 1)⁻¹, lt_min hr₀ (inv_pos.2 (by positivity)), ?_⟩
  filter_upwards [hev η hη, htail'] with k hk hk'
  have hex : ∃ x, x ∈ (X (φ k)).regularScaleSet r₀ δ ((X (φ k)).T - a) := by
    by_contra hne
    simp only [not_exists] at hne
    have hsub : {x | ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ k)).S x ((X (φ k)).T - a)} ⊆
        {x | (X (φ k)).K (X (φ k)).p (X (φ k)).T x ((X (φ k)).T - a) < δ} := by
      intro x hx
      by_contra h
      exact hne x ⟨hx, not_lt.1 h⟩
    have h1 : ν K ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
      hk.trans (add_le_add ((measure_mono hsub).trans hk') le_rfl)
    rw [← ENNReal.ofReal_add hη.le hη.le, ENNReal.le_ofReal_iff_toReal_le hmtop (by positivity)]
      at h1
    linarith
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, (X (φ k)).regularScaleSet_subset_potential hr₀ hδ hx⟩

/-! ## Assemblies -/

/-- **The frozen compactness child over subconvergence and regularity of the limits.** -/
theorem codimTwoBadRowRegularScaleCompactness_of_children {n : ℕ}
    (hsub : CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n)
    (hreg : CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n) :
    CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha ρ hρ
  obtain ⟨K, hK, hKp⟩ := hreg hdim Y X htol φ R C hRC a ha ρ hρ
  refine ⟨K, hK, fun κ hκ x hx => ?_⟩
  obtain ⟨κ', hκ', p, hp⟩ := hsub hdim Y X htol φ R C hRC a ha ρ hρ κ hκ x hx
  obtain ⟨z, hzK, hz⟩ := hKp (κ ∘ κ') (hκ.comp hκ') (fun k => x (κ' k))
    (fun k => hx (κ' k)) p hp
  exact ⟨κ', hκ', z, hzK, hz ▸ hp⟩

/-- **The frozen nonemptiness child over compactness and the existence of regular-scale row
points.** -/
theorem codimTwoBadRowRegularSliceNonempty_of_compactness {n : ℕ}
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hex : CodimTwoBadRowRegularScalePointExistsStatement.{u} E n) :
    CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha
  obtain ⟨ρ, hρ, hev⟩ := hex hdim Y X htol φ R C hRC a ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose x hx using fun k => hN (k + N) (Nat.le_add_left N k)
  obtain ⟨K, -, hK⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ hρ
  obtain ⟨-, -, z, -, -⟩ := hK (fun k => k + N) (fun _ _ h => Nat.add_lt_add_right h N) x hx
  exact ⟨z⟩

/-- **The frozen nonemptiness child over its children**: subconvergence, regularity of the
limits, the compact capture child of Theorem 9.31 and the non-fullness of `𝒮_{-a}`. -/
theorem codimTwoBadRowRegularSliceNonempty_of_children {n : ℕ}
    (hsub : CodimTwoBadRowRegularScaleSubconvergeStatement.{u} E n)
    (hreg : CodimTwoBadRowRegularScaleLimitCompactStatement.{u} E n)
    (hcap : RegularPartCompactCaptureStatement.{u} E n)
    (hfull : CodimTwoBadRowSingularSliceNotFullStatement.{u} E n) :
    CodimTwoBadRowRegularSliceNonemptyStatement.{u} E n :=
  codimTwoBadRowRegularSliceNonempty_of_compactness
    (codimTwoBadRowRegularScaleCompactness_of_children hsub hreg)
    (codimTwoBadRowRegularScalePointExists_of_capture hcap hfull)

end RicciFlow.Bamler.Structure
