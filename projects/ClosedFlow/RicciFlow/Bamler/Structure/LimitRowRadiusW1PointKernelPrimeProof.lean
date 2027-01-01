/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWidePotentialRepair
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueCapture
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular
import RicciFlow.Bamler.Structure.Thm1560SurvivalLeavesProof
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWARebind
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic

/-! # (K′), the point kernel over almost-static rows, over one capture child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_limit_from_static` (l.5453–5466, the
`Δ`-free part: `Ric = 0` and `eq_K_dt_invariant`), the death exclusion of l.5515–5519, Claim
`Cl_x_pp_no_expansion` (l.7240–7294); Bamler II, arXiv:2008.09298v2, `Thm_conv_parab_nbhd`
(Theorem 9.58) and journal Theorem 6.20 / Remark 6.21.

* `thm1560RicciEnergyVanishes_of_almostStaticSelfsimilar` (**proved**): the row hypothesis
  `LimitRowsAlmostStaticSelfsimilar Z` (tolerances `δᵢ → 0`) gives the Ricci-energy hypothesis
  (B) `eq_intint_Ric_to_0` (the `δ`-variant of `thm1560RicciEnergyVanishes_of_static`).
* `limitRowsAlmostStaticSelfsimilar_noEarlyDeath` (**proved**): no worldline of `ℛ` dies before
  `0` with vanishing kernels (l.5515–5519), from `thm1560NoEarlyDeath_of_translation`, the proved
  `thm1560KernelTranslation`, `Ric = 0` and the kernel identity. No `Δ ≥ 3` input.
* `LimitRowRadiusW1PointCaptureStatement'` (**child (K′-C)**): a further subsequence of the row
  points converges within `C` to a point of `R` at `-a`.
* `limitRowRadiusW1PointKernel'_of_capture` (**proved glue**): (K′) over (K′-C): within-`C` limits
  of conjugate flows are unique, so `μ` agrees below `-a` with the kernel of the captured point,
  and the reproduction formula gives `μ = ν_p` (as in
  `limitRowRegularScalePointLimitLocal'_of_fullCapture`, which needs the potential floor only to
  call its capture child).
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
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The Ricci energy and no early death over almost-static rows -/

/-- **(A′) ⇒ (B).** If the rows are `(δᵢ, 1)`-static (scale normalized) at their poles with
`δᵢ → 0`, the Ricci energy vanishes on every compact subinterval of `(-∞, 0)`
(`eq_intint_Ric_to_0`). The proof of `thm1560RicciEnergyVanishes_of_static` with `δᵢ` in place of
the row tolerance. -/
theorem thm1560RicciEnergyVanishes_of_almostStaticSelfsimilar {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hA : LimitRowsAlmostStaticSelfsimilar Z) :
    Thm1560RicciEnergyVanishes Z := by
  obtain ⟨δ, hδlim, hδ⟩ := hA
  have hS : ∀ i, IsAlmostStatic (Z i).S (Z i).K (Z i).T (δ i) 1 (Z i).p := fun i =>
    (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1 (hδ i).1
  intro t₁ t₂ ht₂
  set η : ℝ := min (-t₂) (1 / (|t₁| + 1)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, δ i < η := hδlim.eventually (gt_mem_nhds hη0)
  have hup : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  have hε0 : 0 < δ i := (hS i).epsilon_pos
  have hε2 : δ i ≤ -t₂ := hi.le.trans (min_le_left _ _)
  have hε1 : δ i ≤ 1 / (|t₁| + 1) := hi.le.trans (min_le_right _ _)
  have hinv : |t₁| + 1 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε0]
    simpa using hε1
  have hsub : Icc ((Z i).T + t₁) ((Z i).T + t₂) ⊆
      Icc (splittingStart (Z i).T (δ i) 1) (splittingEnd (Z i).T (δ i) 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      have := neg_abs_le t₁
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hE := (hS i).ricci_energy
  simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
  exact (lintegral_mono_set hsub).trans hE

/-- **No early death over almost-static rows** (Bamler III l.5515–5519, the `Δ`-free part of
`Thm_limit_from_static`). Along an `𝔽`-limit of almost-static, almost-selfsimilar limit rows, a
worldline `y` of `ℛ` surviving on `[t(y), T)`, `T < 0`, cannot have `K(x''; y(s)) → 0` as
`s ↗ T` for every `x''` with `T < t(x'') < 0`. From `thm1560NoEarlyDeath_of_translation` with the
proved translation identity, `Ric = 0` and the kernel identity. -/
theorem limitRowsAlmostStaticSelfsimilar_noEarlyDeath [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hA : LimitRowsAlmostStaticSelfsimilar Z) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (y : R.flow.regularPart) (T : ℝ) (hyT : ((y : R.flow.SpaceTime).time : ℝ) < T)
    (hT0 : T < 0)
    (hsurv : Ico ((y : R.flow.SpaceTime).time : ℝ) T ⊆
      (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y)
    (hvan : ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
      (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero {y} T
        (fun z => R.flow.regularPartHeatKernel x'' z)) : False :=
  thm1560NoEarlyDeath_of_translation thm1560KernelTranslation
    (thm1560RicciFlat_of_glue_star (limitRowSpacetimeGlueAlong (E := E))
      (limitRowRegularStar E))
    thm1560KernelIdentity Y Z hlim
    (thm1560RicciEnergyVanishes_of_almostStaticSelfsimilar hA) φ R C hZ hI hIn hcompat y T hyT
    hT0 hsurv hvan

section Capture

attribute [local instance] borelOf

variable (E) in
/-- **Child (K′-C): capture of the row points at `-a`** (Bamler II `Thm_conv_parab_nbhd`,
Theorem 9.58, with Theorem 9.21(c); Bamler III l.7262–7286, `Lem_tdrrm` (a), (e), (f), (g)
l.4745–4761, death excluded as at l.5515–5519). In the setting of
`LimitRowRadiusW1PointKernelStatement' E`, a further subsequence `σ'` of the row points converges
within `C` to a point `p` of `R` at time `-a`.

*Why true (route).* The window route of the proved `limitRowRegularScaleFullCapture'_of_children`
(`L1` base point, `L3` survival past `-a`, `L4a″` atlas-chart capture), with the potential floor
`f ≤ ρ⁻¹` replaced by the `W₁` bound and the row hypothesis. `L1`: at `t₀ < -a` close to `-a`,
`μ_{t₀}` has mass `≥ 1/2` in `B(z, C√(-a - t₀))` (variance `≤ H_n(-a - t₀)`), and points
`zᵢ → z` within `C` lie in `P(xs i; r)` (`r_Rm ≥ r`), so `z ∈ ℛ*` with `r̃ ≥ r` (`Lem_tdrrm`
(a), (e), (f)). `L3`: Theorem 9.58 at `z` gives an unscathed `P°(z; r/2, -T⁻, T*)`; the
alternative `T* ≤ -a - t₀` is whole-ball death with `K(x''; ·) → 0` (`Lem_tdrrm`(g)), which is
excluded by `limitRowsAlmostStaticSelfsimilar_noEarlyDeath` (proved above; it needs a regular
`x''` in `(t*, 0)` with a forward worldline and `K(x''; ·) > 0`, both supplied inside the proved
`thm1560NoEarlyDeath_of_dense`). `L4a″`: the chart point at `-a` on the worldline of `z` is the
`C`-limit of the row points (Theorem 9.21(c), `limitRowGlueLocalTendsto`).

*Truth.* Given the other hypotheses, this conclusion is equivalent to (K′)'s (the glue below and
`pointConvergesWithin_iff` for the converse), so it is true by refuter J116 (NO-OBJECTION on
(K′): `Δ ≥ 3` not needed). Size: 300–450 (port `L1`, `L3`, `L4a″` with the `W₁` binders; `L3`'s
death exclusion is the lemma above). -/
def LimitRowRadiusW1PointCaptureStatement' : Prop :=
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
      ∀ (_ : -a ∈ R.times)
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
        ∃ σ' : ℕ → ℕ, StrictMono σ' ∧ ∃ p : R.flow.SpaceTime, (p.time : ℝ) = -a ∧
          LimitRowPointsConvergeWithin C (σ ∘ σ') (fun n => -s (σ' n))
            (fun n => (show (Z (φ (σ (σ' n)))).M from (xs (σ' n)).point.val)) p

/-- **(K′) over the capture child (K′-C).** -/
theorem limitRowRadiusW1PointKernel'_of_capture
    (hcap : LimitRowRadiusW1PointCaptureStatement'.{u} E) :
    LimitRowRadiusW1PointKernelStatement'.{u} E := by
  intro _ Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ
  obtain ⟨σ', hσ', p, hp, xs₁, hxs₁, hconv⟩ :=
    hcap Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ
  set κ : ℕ → ℕ := fun n => σ (σ' n) with hκ
  have hR : R.times = Iic 0 := hZ.2.1
  have hCs : ∀ t, TopologicalSpace.SeparableSpace (C.Space t) := hZ.2.2.2.2.2.2.1
  have hX : ∀ n, xs₁ n = xs (σ' n) := fun n =>
    LimitRow.slabPair_spaceTime_ext (Z (φ (σ (σ' n)))) ((hxs₁ n).1.trans (hxt (σ' n)).symm)
      (hxs₁ n).2
  have hT : ∀ o : Option ℕ,
      ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ o).time : ℝ) =
        o.elim (-a) fun n => ((xs (σ' n)).time : ℝ) := by
    intro o
    cases o with
    | none => exact hp
    | some n => exact congrArg (fun y => ((MetricFlow.SpaceTime.time y : ℝ))) (hX n)
  have hk := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).2
  -- the kernels of the row points converge to `μ` along `κ`
  have hμ' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C)
    (f := fun o => (o.map σ').map σ) (g := Option.map κ)
    (funext fun o => by cases o <;> rfl)
    (S' := fun o => (limitRowFamily Z φ R (o.map κ)).times ∩
      Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs (σ' n)).time (xs (σ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl)
    (fun a' b' hab => (hμ a' b' hab).comp_strictMono hσ')
  have hS'S : ∀ o : Option ℕ,
      (limitRowFamily Z φ R (o.map κ)).times ∩
        Iio ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ o).time : ℝ) ⊆
      (limitRowFamily Z φ R (o.map κ)).times ∩
        Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ)) := fun o t ht =>
    ⟨ht.1, by rw [← hT o]; exact ht.2⟩
  have hloc : ∀ a₁ b₁ : ℝ, Icc a₁ b₁ ⊆
      (limitRowFamily Z φ R (Option.map κ none)).times ∩
        Iio ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ none).time : ℝ) →
      ∀ o : Option ℕ,
      ((limitRowFamily Z φ R (o.map κ)).times ∩
        Iio ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ o).time : ℝ)) ∩
          Icc a₁ b₁ =
      ((limitRowFamily Z φ R (o.map κ)).times ∩
        Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ))) ∩ Icc a₁ b₁ := by
    intro a₁ b₁ _ o
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hS'S o h1, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by rw [hT o]; exact h2⟩, h3⟩
  have hμW := lrpl_conjugateFlowConvergesWithinOnCompacts_mono (C.reindex (Option.map κ))
    (fun _ => inter_subset_left) hS'S _ ∅ hloc hμ'
  have hsome : ∀ n, lrplRestrict (MetricFlow.kernelFlowFrom _ (xs (σ' n)).time
      (xs (σ' n)).point inter_subset_left fun _ hs => hs.2.le) (hS'S (some n)) =
      MetricFlow.kernelFlowFrom _ (xs₁ n).time (xs₁ n).point inter_subset_left
        fun _ hs => hs.2.le := by
    intro n
    apply MetricFlow.ConjugateHeatFlow.ext
    intro t
    exact (lrpl_kernelProbability_congr _ _ (hX n) _ _).symm
  have heq := MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
    (C := C.reindex (Option.map κ)) (fun t => hCs t) hμW hk hsome ?_
  swap
  · intro t ht
    have ht1 : t < ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ none).time :
      ℝ) := ht.2
    rw [hT none] at ht1
    change t < -a at ht1
    refine ⟨t, (t + -a) / 2, le_rfl, by linarith, fun r hr => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change r ∈ R.times
      rw [hR]
      exact mem_Iic.2 (by linarith [hr.2])
    · change r < ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ none).time : ℝ)
      rw [hT none]
      change r < -a
      linarith [hr.2]
    · exact mem_Iic.2 (by linarith [hr.2])
  -- read off the point
  have hkey : ∀ t (ht : t ∈ R.times ∩ Iio (-a)),
      μ.probability ⟨t, ht⟩ = R.flow.kernelProbability ⟨t, ht.1⟩ p.time
        (show t ≤ (p.time : ℝ) from hp ▸ ht.2.le) p.point := by
    intro t ht
    have htW : t ∈ (limitRowFamily Z φ R (Option.map κ none)).times ∩
        Iio ((extend (P := fun o => limitRowFamily Z φ R (o.map κ)) p xs₁ none).time : ℝ) := by
      refine ⟨ht.1, ?_⟩
      change t < (p.time : ℝ)
      rw [hp]
      exact ht.2
    exact congrArg (fun m => MetricFlow.ConjugateHeatFlow.probability m ⟨t, htW⟩) heq
  obtain ⟨⟨pt, hpt⟩, pp⟩ := p
  change pt = -a at hp
  subst hp
  refine ⟨pp, conjugateHeatFlow_eq_kernelFlowFrom_of_local R.flow ha' pp μ
    fun c hc => ⟨c, ⟨?_, hc⟩, le_rfl, hkey c ⟨?_, hc⟩⟩⟩
  · rw [hR]
    exact mem_Iic.2 (by linarith)
  · rw [hR]
    exact mem_Iic.2 (by linarith)

end Capture

end RicciFlow.Bamler.Structure
