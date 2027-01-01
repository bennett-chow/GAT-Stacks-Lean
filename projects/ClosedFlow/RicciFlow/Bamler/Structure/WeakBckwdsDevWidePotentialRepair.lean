/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1PointLimitSplit
import RicciFlow.Bamler.Structure.LimitRowUpperPassAlongProof

/-! # Repair of (PW-P): the point limit (LR-P) over almost-static, almost-selfsimilar rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_weak_bckwds_pseudo` (l.7165–7175,
hypotheses (ii) `(εᵢ, 1)`-selfsimilar and (iii) `(εᵢ, 1)`-static), the static product
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` of its limit (l.7196–7200), `Thm_limit_from_static` (l.5453–5466),
Claim `Cl_x_pp_no_expansion` (l.7240–7294), `Thm_loc_reg_XX_intro` (b) (l.926–930) and
`Lem_tdrrm` (a), (g) (l.4745–4761); Bamler II, arXiv:2008.09298v2, `Thm_conv_parab_nbhd`
(Theorem 9.58), `Ex_neckpinch_continuity`.

**Why (K) needs repair (refuter J86).** `LimitRowRadiusW1PointKernelStatement` (K) assumes, at
the row points `(xs n, T - s n)`, the radius floor `r_Rm ≥ r` and the `W₁` bound `D₁` only.
Neither excludes a regular region of the limit that dies at `-a` (l.926–930, l.4757–4761): in a
neckpinch-type sequence the bulb away from the pole has `|Rm| ≤ r⁻²` at every time, stays at
bounded `W₁`-distance from the pole kernel through the neck, but carries pole density `→ 0` after
the pinch time `-a`; points of the bulb at times `-s n ↗ -a` have no limit point at `-a`.

**The call-site data does not repair it through radii.** `curvatureRadius` is two-sided in time
(`IsParabolicBoundRadius`: `|s - t| ≤ r²`), so the floor at `(xs n, T - s n)` already bounds
`|Rm|` on `B(xs n, r) × [T - s n - r², T - s n + r²]`. The region floor (PW-R) on all ages in
`[σ, 100]` adds radius floors on the whole worldline; the bulb above satisfies all of them, and
`Lem_tdrrm`(a), (g) keep death with `r̃_Rm = lim r_Rm ≥ r`. Neither (PW-R) nor (PW-W) at more
ages, nor S1's almost Euclidean charts at ages `[120, 130]`, excludes death in a generic limit.

**What excludes death non-circularly.** The source's limit is static: `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`
(l.7196–7200), and l.7286 flows `U* ⊂ ℛ_{t*}` isometrically to every `t < 0`. This comes from
the hypotheses (ii), (iii) of `Lem_weak_bckwds_pseudo`, i.e. the binders `h.selfsimilar`,
`h.static` of `WeakBckwdsRowHyps`, not from any kernel floor. So the primed siblings carry the
row-level hypothesis `LimitRowsAlmostStaticSelfsimilar Z`: the limit rows are
`(δᵢ, 1)`-static and `(δᵢ, 1)`-selfsimilar at their poles with `δᵢ → 0`. Selfsimilarity also
answers the entropy-scale caveat: `LimitRow.entropy` bounds `𝒩_{p,T}(1)` only, while (G) and
Theorem 9.58 at ages up to `100` need `𝒩_{p,T}(a + r²) ≥ -Y'`; almost selfsimilarity keeps
`𝒩_{p,T}(τ) ≥ -Y - 2δᵢ` for `τ ≤ δᵢ⁻¹` (`τ𝒩(τ) = ∫₀^τ 𝒲`, `|𝒲 - 𝒩(1)| ≤ δᵢ` on the band).

**Results.**

* `LimitRowRadiusW1PointKernelStatement'` (K′), `LimitRowRadiusW1LimitRegularStatement'` (G′):
  (K), (G) with the extra row hypothesis; (K) ⇒ (K′) and (G) ⇒ (G′) are immediate.
* `limitRowRadiusW1PointLimit'_of_children`: (LR-P′) over (T), (K′), (G′) (J63's closer).
* `limitRowRadiusW1PotentialFloor'_of_pointLimit`: (LR-PF′) over (LR-P′) and the proved (LR-U).
* `WeakBckwdsDevSlabRowsAlmostStaticStatement` (call-site child): the slab rows
  `weakBckwdsDevSlabRows` satisfy the row hypothesis (from `h.static`, `h.selfsimilar`).
* `weakBckwdsDevNoExpansionCurvPastWidePotential'_of_children`: the FROZEN (PW-P) over (PW-R),
  (PW-W), the call-site child and (LR-PF′); `..._of_leaves'` over (T), (K′), (G′) in place of
  (LR-PF′). Downstream binders are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The row hypothesis -/

/-- **Almost-static, almost-selfsimilar limit rows** (Bamler III `Lem_weak_bckwds_pseudo` (ii),
(iii), l.7169–7171). Some tolerances `δᵢ → 0` make every row `(δᵢ, 1)`-static and
`(δᵢ, 1)`-selfsimilar at its pole `(p, T)`. Not vacuous: static flat rows. -/
def LimitRowsAlmostStaticSelfsimilar {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
    IsScaleNormalizedAlmostStatic (Z i).S (Z i).K (Z i).T (δ i) 1 (Z i).p ∧
    IsAlmostSelfsimilar (Z i).S (Z i).K (Z i).T (δ i) 1 (Z i).p

/-! ## The primed children -/

variable (E) in
/-- **Child (K′): (K) over almost-static, almost-selfsimilar rows** (Bamler II
`Thm_compactness_sequence_pts`, journal Remark 6.21, `Thm_conv_parab_nbhd`; Bamler III
`Thm_limit_from_static` l.5453–5466, `Lem_tdrrm`(g) l.4757–4761, l.7262–7286). The statement of
`LimitRowRadiusW1PointKernelStatement` with the extra hypothesis
`LimitRowsAlmostStaticSelfsimilar Z`.

*Why true (route).* (K)'s route (window route of `limitRowRegularScalePointLimit'`): at `t₀ < -a`
near `-a`, `μ_{t₀}` has mass `≥ 1/2` near a point `z ∈ ℛ*` with an unscathed neighbourhood
`P°(z; r/2, -T⁻, T*)` (Theorem 9.58). The one gap of (K), the alternative `T* < r²` with death
(l.926–930, l.4757–4761), is excluded because the slab limit is static: `Ric = 0` on `ℛ` and the
heat kernel is time-translation invariant (`Thm_limit_from_static`, eq. `eq_K_dt_invariant`,
l.5462), so `K(x₁; x₀)` along `∂_𝔱`-worldlines depends on the time difference only and cannot tend
to `0` at a finite time as `Lem_tdrrm`(g) requires; as at l.7286, regions of `ℛ` flow to all
later times `< 0`. The survivor of `z` at `-a` is then the point whose kernel is `μ`.

*Not circular.* The hypothesis is a property of the rows (Lemma hypotheses (ii), (iii)), supplied
at the (PW-P) call site by `h.static`, `h.selfsimilar`; no kernel floor or potential bound enters,
so (LR-PF) is not used.

*Refute note / risk.* Not vacuous (static flat rows). The global product `ℛ = M∞ × (-T∞, 0)` of
`Thm_limit_from_static` is stated for `Δ ≥ 3` (l.5466; l.7150 notes it is unavailable at that stage
of the source); the death exclusion above uses only `Ric = 0` and the translation property, which
hold without `Δ ≥ 3`. Check this step (refute first) before proof work. Size: 400+, split. -/
def LimitRowRadiusW1PointKernelStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ (r D₁ : ℝ), 0 < r →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, ENNReal.ofReal r ≤ curvatureRadius (Z (φ (σ n))).S
          (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T - s n)) →
        (∀ n, ∫⁻ w, riemannianEDistOf ((Z (φ (σ n))).S.base.metric ((Z (φ (σ n))).T - s n))
            (show (Z (φ (σ n))).M from (xs n).point.val) w
            ∂conjugateKernelMeasure (Z (φ (σ n))).S.base.metric (Z (φ (σ n))).K
              (Z (φ (σ n))).T (Z (φ (σ n))).p ((Z (φ (σ n))).T - s n) ≤ ENNReal.ofReal D₁) →
      ∀ (ha' : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure
            (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
        ∃ p : R.flow.Slice ⟨-a, ha'⟩,
          μ = MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ p inter_subset_left fun _ hs => hs.2.le

variable (E) in
/-- **Child (G′): (G) over almost-static, almost-selfsimilar rows** (Bamler II
`Thm_conv_parab_nbhd`, `Thm_smooth_convergence`; Bamler I, the Nash entropy under `d_{W₁}` and
the volume floor; Bamler III `Prop_NN_almost_constant_selfsimilar`, l.2337). The statement of
`LimitRowRadiusW1LimitRegularStatement` with the extra hypothesis
`LimitRowsAlmostStaticSelfsimilar Z`.

*Why true (route).* (G)'s route. The extra hypothesis settles the entropy-scale caveat: the volume
floor `|B(x k, r)| ≥ c rⁿ` needs `𝒩_{p,T}(α k + r²) ≥ -Y'`, and `LimitRow.entropy` bounds only
`𝒩_{p,T}(1)`; almost selfsimilarity gives `𝒩_{p,T}(τ) ≥ -Y - 2δᵢ` for `τ ≤ δᵢ⁻¹`, which covers
`α k + r² ≤ 2a + r²` eventually.

*Not circular.* Row hypotheses only; no potential floor. Size: 200–300 lines. -/
def LimitRowRadiusW1LimitRegularStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (a r D₁ : ℝ), 0 < a → 0 < r →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ α : ℕ → ℝ, Tendsto α atTop (𝓝 a) →
    ∀ x : ∀ k, (Z (φ (κ k))).M,
      (∀ k, ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T - α k)) →
      (∀ k, ∫⁻ w, riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - α k))
          (x k) w ∂conjugateKernelMeasure (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
            (Z (φ (κ k))).T (Z (φ (κ k))).p ((Z (φ (κ k))).T - α k) ≤ ENNReal.ofReal D₁) →
      ∀ p : R.flow.SpaceTime, LimitRowAlongPointsConverge C κ (fun k => -α k) x p →
        p ∈ R.flow.regularPart

variable (E) in
/-- **(LR-P′): (LR-P) over almost-static, almost-selfsimilar rows.** The statement of
`LimitRowRadiusW1PointLimitStatement` with the extra hypothesis
`LimitRowsAlmostStaticSelfsimilar Z` (Bamler III l.7240–7286; Bamler II Theorems 6.45, 9.58). -/
def LimitRowRadiusW1PointLimitStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (a r D₁ : ℝ), 0 < a → 0 < r →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ α : ℕ → ℝ, Tendsto α atTop (𝓝 a) →
    ∀ x : ∀ k, (Z (φ (κ k))).M,
      (∀ k, ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T - α k)) →
      (∀ k, ∫⁻ w, riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - α k))
          (x k) w ∂conjugateKernelMeasure (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
            (Z (φ (κ k))).T (Z (φ (κ k))).p ((Z (φ (κ k))).T - α k) ≤ ENNReal.ofReal D₁) →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ xinf : R.flow.SpaceTime,
        xinf ∈ R.flow.regularPart ∧ (xinf.time : ℝ) = -a ∧
        LimitRowAlongPointsConverge C (κ ∘ κ') (fun k => -α (κ' k)) (fun k => x (κ' k)) xinf

variable (E) in
/-- **(LR-PF′): (LR-PF) over almost-static, almost-selfsimilar rows.** The statement of
`LimitRowRadiusW1PotentialFloorStatement` with the extra hypothesis
`LimitRowsAlmostStaticSelfsimilar Z` (Bamler II Theorems 6.45, 6.49, 9.31, 9.58). -/
def LimitRowRadiusW1PotentialFloorStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (σ b r D₁ : ℝ), 0 < σ → 0 < r →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ a ∈ Icc σ b, ∀ x : (Z i).M,
      ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) →
      ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
          ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
            ((Z i).T - a) ≤ ENNReal.ofReal D₁ →
      kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x ≤ ρ⁻¹

/-- **(K) gives (K′)** (the extra hypothesis is dropped). -/
theorem limitRowRadiusW1PointKernel'_of_unprimed
    (hpk : LimitRowRadiusW1PointKernelStatement.{u} E) :
    LimitRowRadiusW1PointKernelStatement'.{u} E :=
  fun Y Z hlim _ => hpk Y Z hlim

/-- **(G) gives (G′)** (the extra hypothesis is dropped). -/
theorem limitRowRadiusW1LimitRegular'_of_unprimed
    (hreg : LimitRowRadiusW1LimitRegularStatement.{u} E) :
    LimitRowRadiusW1LimitRegularStatement'.{u} E :=
  fun Y Z hlim _ => hreg Y Z hlim

/-! ## The closers -/

/-- **(LR-P′) over (T), (K′) and (G′).** J63's closer `limitRowRadiusW1PointLimit_of_children`
with the row hypothesis passed to (K′) and (G′): a tail with ages in `[a/2, 2a]`, the points in
the slab pairs, journal Theorem 6.20 with (T), (K′) identifies the limit flow, (G′) puts the
limit point in `ℛ`. -/
theorem limitRowRadiusW1PointLimit'_of_children
    (htr : LimitRowRadiusW1TransportStatement.{u} E)
    (hpk : LimitRowRadiusW1PointKernelStatement'.{u} E)
    (hreg : LimitRowRadiusW1LimitRegularStatement'.{u} E) :
    LimitRowRadiusW1PointLimitStatement'.{u} E := by
  intro _ Y Z hlim hst φ R C hZ a r D₁ ha hr κ hκ s hs x hxr hxw
  have hφ : StrictMono φ := hZ.1
  have hR : R.times = Iic 0 := hZ.2.1
  have hev1 : ∀ᶠ k in atTop, (Z (φ (κ k))).shiftStart ≤ -4 * a :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hφ.comp hκ).tendsto_atTop).eventually (eventually_le_atBot _)
  have hev2 : ∀ᶠ k in atTop, s k ∈ Icc (a / 2) (2 * a) :=
    hs.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
  let κ₁ : ℕ → ℕ := fun k => κ (k + N)
  have hκ₁ : StrictMono κ₁ := hκ.comp fun _ _ h => Nat.add_lt_add_right h N
  have hstart : ∀ n, (Z (φ (κ₁ n))).shiftStart ≤ -4 * a := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).1
  have hsI : ∀ n, s (n + N) ∈ Icc (a / 2) (2 * a) := fun n =>
    (hN (n + N) (Nat.le_add_left N n)).2
  have htmem : ∀ n, -s (n + N) ∈ Icc (Z (φ (κ₁ n))).shiftStart 0 := fun n =>
    ⟨by linarith [hstart n, (hsI n).2], by linarith [(hsI n).1]⟩
  have hsupp : ∀ n, x (n + N) ∈ ((Z (φ (κ₁ n))).slabConjugate.probability ⟨-s (n + N), htmem n⟩ :
      Measure ((Z (φ (κ₁ n))).slabFlow.Slice ⟨-s (n + N), htmem n⟩)).support := fun n => by
    rw [(Z (φ (κ₁ n))).thm1528Pole_slabConjugate_support_eq_univ
      ⟨-s (n + N), by linarith [hstart n, (hsI n).2], by linarith [(hsI n).1]⟩]
    exact mem_univ _
  let xs₀ : ∀ n, (Z (φ (κ₁ n))).slabPair.flow.SpaceTime := fun n =>
    ⟨⟨-s (n + N), htmem n⟩, ⟨x (n + N), hsupp n⟩⟩
  have hDn : ∀ n, wassersteinOnePrimal (Measure.dirac (xs₀ n).point).toProbabilityMeasure
      ((Z (φ (κ₁ n))).slabPair.conjugate.probability (xs₀ n).time) ≤ ENNReal.ofReal D₁ :=
    fun n => htr Y (Z (φ (κ₁ n))) (s (n + N)) D₁ (by linarith [(hsI n).1]) (htmem n)
      (xs₀ n).point (hxw (n + N))
  have hT : Tendsto (fun n => ((xs₀ n).time : ℝ)) atTop (𝓝 (-a)) :=
    (hs.comp (tendsto_add_atTop_nat N)).neg
  have hconv := hZ.2.2.2.2.2.2.2
  have hQ := hconv.comp_strictMono hκ₁
  have hH : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ₁)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
    | some n =>
      exact (Z (φ (κ₁ n))).slabFlow_isHConcentrated.restrictSupport _
  have hneg : -a ∈ Iic (0 : ℝ) := by
    change -a ≤ 0
    linarith only [ha]
  obtain ⟨κ', hκ', μ, hvar, hμ⟩ := hQ.exists_kernelFlowFrom_limit
    (ordConnected_Iic (a := (0 : ℝ))) hH (fun n => (xs₀ n).time) (tlim := -a) hT hneg
    ⟨-a - 1, by change -a - 1 ≤ 0; linarith only [ha], by linarith only⟩
    (fun n => (xs₀ n).point) hDn
  have ha' : -a ∈ R.times := by
    rw [hR]
    exact hneg
  let σ : ℕ → ℕ := fun n => κ₁ (κ' n)
  have hconv' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C) (f := fun o => (o.map κ').map κ₁)
    (g := Option.map σ) (funext fun o => by cases o <;> rfl)
    (S' := fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
      Iio (o.elim (-a) fun n => ((xs₀ (κ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs₀ (κ' n)).time (xs₀ (κ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hμ
  obtain ⟨p, hp⟩ := hpk Y Z hlim hst φ R C hZ a ha r D₁ hr σ (hκ₁.comp hκ')
    (fun n => s (κ' n + N)) ((hs.comp (tendsto_add_atTop_nat N)).comp hκ'.tendsto_atTop)
    (fun n => xs₀ (κ' n)) (fun _ => rfl) (fun n => hxr (κ' n + N)) (fun n => hxw (κ' n + N))
    ha' μ hvar
    (conjugateFlowConvergesWithinOnCompacts_reindex_congr (P := limitRowFamily Z φ R)
      (C := C) rfl rfl (fun o => by cases o <;> exact HEq.rfl) hconv')
  have hpc : LimitRowAlongPointsConverge C (κ ∘ fun n => κ' n + N)
      (fun k => -s (κ' k + N)) (fun k => x (κ' k + N)) ⟨⟨-a, ha'⟩, p⟩ := by
    refine ⟨fun n => xs₀ (κ' n), fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [MetricFlow.Correspondence.pointConvergesWithin_iff]
    refine ⟨hT.comp hκ'.tendsto_atTop, ?_⟩
    refine conjugateFlowConvergesWithinOnCompacts_reindex_congr rfl
      (funext fun o => by cases o <;> rfl) (fun o => ?_) hconv'
    cases o with
    | none => exact heq_of_eq hp
    | some n => exact HEq.rfl
  have hκN : StrictMono fun n => κ' n + N := fun _ _ h => Nat.add_lt_add_right (hκ' h) N
  refine ⟨fun n => κ' n + N, hκN, ⟨⟨-a, ha'⟩, p⟩, ?_, rfl, hpc⟩
  exact hreg Y Z hlim hst φ R C hZ a r D₁ ha hr (κ ∘ fun n => κ' n + N) (hκ.comp hκN)
    (fun k => s (κ' k + N)) ((hs.comp (tendsto_add_atTop_nat N)).comp hκ'.tendsto_atTop)
    (fun k => x (κ' k + N)) (fun k => hxr (κ' k + N)) (fun k => hxw (κ' k + N)) _ hpc

/-- **(LR-PF′) over (LR-P′)**, with the proved (LR-U) `limitRowUpperPassAlong`. The closer
`limitRowRadiusW1PotentialFloor_of_children` with the row hypothesis passed to (LR-P′): bad points
with `f > k + 1` subconverge by (LR-P′) to `x∞ ∈ ℛ` at `-a < 0`, the kernels `→ 0` pass by (LR-U)
to `v^∞(x∞) ≤ c` for all `c > 0`, against `v^∞ > 0` on `ℛ`. -/
theorem limitRowRadiusW1PotentialFloor'_of_pointLimit
    (hP : LimitRowRadiusW1PointLimitStatement'.{u} E) :
    LimitRowRadiusW1PotentialFloorStatement'.{u} E := by
  have hU : LimitRowUpperPassAlongStatement.{u} E := limitRowUpperPassAlong
  intro _ Y Z hlim hst σ b r D₁ hσ hr
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop, ∃ a ∈ Icc σ b, ∃ x : (Z i).M,
      ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) ∧
      ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
          ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
            ((Z i).T - a) ≤ ENNReal.ofReal D₁ ∧
      (k : ℝ) + 1 <
        kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x := by
    intro k
    have h1 : ¬ ∀ᶠ i in atTop, ∀ a ∈ Icc σ b, ∀ x : (Z i).M,
        ENNReal.ofReal r ≤ curvatureRadius (Z i).S x ((Z i).T - a) →
        ∫⁻ w, riemannianEDistOf ((Z i).S.base.metric ((Z i).T - a)) x w
            ∂conjugateKernelMeasure (Z i).S.base.metric (Z i).K (Z i).T (Z i).p
              ((Z i).T - a) ≤ ENNReal.ofReal D₁ →
        kernelPotential (Z i).S.base.metric (Z i).K ((Z i).T - a) (Z i).T (Z i).p x ≤
          ((k : ℝ) + 1)⁻¹⁻¹ :=
      fun hev => hne ⟨((k : ℝ) + 1)⁻¹, by positivity, hev⟩
    rw [Filter.not_eventually] at h1
    refine h1.mono fun i hi => ?_
    push Not at hi
    obtain ⟨a, ha, x, h1, h2, h3⟩ := hi
    rw [inv_inv] at h3
    exact ⟨a, ha, x, h1, h2, h3⟩
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_frequently hfreq
  choose α hα x hxr hxw hxf using hκP
  obtain ⟨φ, hφ, R, C, hZ⟩ := limitRowSubseqSlabLimit Y Z hlim κ hκ
  obtain ⟨a, haI, μ, hμ, hαa⟩ := isCompact_Icc.tendsto_subseq (fun k => hα (φ k))
  have ha0 : 0 < a := lt_of_lt_of_le hσ haI.1
  obtain ⟨κ', hκ', xinf, hreg, htime, hconv⟩ := hP Y Z hlim hst (κ ∘ φ) R C hZ a r D₁ ha0 hr μ hμ
    (fun k => α (φ (μ k))) hαa (fun k => x (φ (μ k))) (fun k => hxr (φ (μ k)))
    (fun k => hxw (φ (μ k)))
  have hpos := limitRowStarDensity_pos_of_mem_regularPart R hZ.2.1 hreg
    (by rw [htime]; linarith)
  have hle : ∀ c : ℝ, 0 < c → limitRowStarDensity R hZ.2.1 xinf ≤ c := by
    intro c hc
    refine hU Y Z hlim (κ ∘ φ) R C hZ (μ ∘ κ') (hμ.comp hκ') (fun k => -α (φ (μ (κ' k))))
      (-a) (fun k => x (φ (μ (κ' k)))) xinf hreg htime (by linarith)
      ((hαa.comp hκ'.tendsto_atTop).neg) hconv c ?_
    set B : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * σ) with hB
    obtain ⟨N, hN⟩ := exists_nat_gt (-B - Real.log c)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hmk : k ≤ φ (μ (κ' k)) := ((hφ.comp hμ).comp hκ').id_le k
    have hf := hxf (φ (μ (κ' k)))
    have hσα : σ ≤ α (φ (μ (κ' k))) := (hα (φ (μ (κ' k)))).1
    have e1 : (Z (κ (φ (μ (κ' k))))).T + -α (φ (μ (κ' k))) =
        (Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))) := (sub_eq_add_neg _ _).symm
    change (Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p (Z (κ (φ (μ (κ' k))))).T
      (x (φ (μ (κ' k)))) ((Z (κ (φ (μ (κ' k))))).T + -α (φ (μ (κ' k)))) ≤ c
    rw [e1]
    unfold kernelPotential at hf
    rw [sub_sub_cancel] at hf
    rcases le_or_gt ((Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p
      (Z (κ (φ (μ (κ' k))))).T (x (φ (μ (κ' k))))
      ((Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))))) 0 with hK0 | hK0
    · exact hK0.trans hc.le
    have hlogα : B ≤ (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (4 * Real.pi * α (φ (μ (κ' k)))) := by
      rw [hB]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hσα (by positivity))) (by positivity)
    have hNm : (N : ℝ) ≤ (φ (μ (κ' k)) : ℝ) := by exact_mod_cast hk.trans hmk
    have hlog : Real.log ((Z (κ (φ (μ (κ' k))))).K (Z (κ (φ (μ (κ' k))))).p
        (Z (κ (φ (μ (κ' k))))).T (x (φ (μ (κ' k))))
        ((Z (κ (φ (μ (κ' k))))).T - α (φ (μ (κ' k))))) < Real.log c := by
      linarith
    exact ((Real.log_lt_log_iff hK0 hc).1 hlog).le
  linarith [hle _ (half_pos hpos)]

/-! ## The (PW-P) call site -/

section CallSite
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Call-site child: the slab rows are almost static and almost selfsimilar** (Bamler III
`Lem_weak_bckwds_pseudo` (ii), (iii), l.7169–7171). For rows with `WeakBckwdsRowHyps` and a cone
limit `L`, the limit rows `weakBckwdsDevSlabRows h L hξ hD` along `L.subsequence ∘ ξ` satisfy
`LimitRowsAlmostStaticSelfsimilar`.

*Why true (route).* Take `δ j = max (ε i) (D i)⁻¹` at `i = L.subsequence (ξ j)`; `δ → 0` since
`ε → 0`, `D → ∞`, and `δ < 1` since `ε i < 1`, `D i > 1`. `h.static i`, `h.selfsimilar i` at
`ε i` pass to `δ j` (`IsScaleNormalizedAlmostStatic.mono`, `IsAlmostSelfsimilar.mono`). The slab
row is `(X i).data.S.timeRestrict` on `[kernelStart, time]` with the same kernel, pole and time
(`WeakBckwdsRowHyps.limitRow`, reducible); its band `[T - δ⁻¹, T] ⊆ [T - D i, T]` lies in the slab
(`h.kernel_start`), and on the slab the restricted metric is the source metric, so every field
transfers.

*Not circular.* Only the row binders `h.static`, `h.selfsimilar`, `h.kernel_start`,
`h.window_tendsto`, `h.tolerance_tendsto` enter; no radius, kernel or potential bound.
Size: 60–120 lines (a `timeRestrict` transfer for the two predicates). -/
def WeakBckwdsDevSlabRowsAlmostStaticStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (n : ℕ) (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ (t : ℕ → ℝ) (L : SplitConeLimitGen n (n - 2) 1 X y t),
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    LimitRowsAlmostStaticSelfsimilar (weakBckwdsDevSlabRows h L hξ hD)

/-- **The frozen (PW-P) over (PW-R), (PW-W), the slab-row child and (LR-PF′).** The closer
`weakBckwdsDevNoExpansionCurvPastWidePotential_of_children` with (LR-PF′) in place of (LR-PF):
(PW-R) gives the radius floor `ρ₁` and (PW-W) the `W₁` bound `D₁` on the region, the call-site
child the row hypothesis of the slab rows, and (LR-PF′) at `b = 100`, `r = ρ₁` the potential
bound. The binders of `WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement` are unchanged. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential'_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hst : WeakBckwdsDevSlabRowsAlmostStaticStatement.{u} E)
    (hF : LimitRowRadiusW1PotentialFloorStatement'.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₂, h₂⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨D₁, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨ρ, hρ, hfl₃⟩ := hF Y (weakBckwdsDevSlabRows hrows L hξ hD) htol
    (hst n Y X D ε y U ψ hrows t L ξ hξ hD) σ 100 ρ₁ D₁ hσ.1 hρ₁
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hfl₁, hfl₂, hfl₃] with j h1 h2 h3 a ha z hz
  exact h3 a ha z (h1 a ha z hz) (h2 a ha z hz)

/-- **The frozen (PW-P) over its leaves**: (PW-R), (PW-W), the slab-row child, (T), (K′), (G′);
(LR-U) is the proved `limitRowUpperPassAlong`. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotential_of_leaves'
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement.{u} E)
    (hst : WeakBckwdsDevSlabRowsAlmostStaticStatement.{u} E)
    (htr : LimitRowRadiusW1TransportStatement.{u} E)
    (hpk : LimitRowRadiusW1PointKernelStatement'.{u} E)
    (hreg : LimitRowRadiusW1LimitRegularStatement'.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvPastWidePotential'_of_children hrad hW hst
    (limitRowRadiusW1PotentialFloor'_of_pointLimit
      (limitRowRadiusW1PointLimit'_of_children htr hpk hreg))

end CallSite

end RicciFlow.Bamler.Structure
