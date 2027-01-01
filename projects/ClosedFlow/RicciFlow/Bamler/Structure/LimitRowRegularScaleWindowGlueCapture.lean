/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly
import RicciFlow.Bamler.Structure.LimitRowGlueLocalTendstoTransfer

/-! # The point limit over `L1`, `L3` and an atlas-chart capture, through `limitRowGlueLocalTendsto`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.21(c) (`Thm_smooth_convergence`) and
`Thm_conv_parab_nbhd` (l.6202, `thm924`); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
l.7248–7285.

An add-only alternative to the window route of `LimitRowRegularScaleWindowStageAssembly.lean`
that needs no time-shift child: `limitRowGlueLocalTendsto` (Theorem 9.21(c) for one atlas member,
row points at varying times `s_k → t(x)`, closed) turns a chart capture into convergence of the
row points within the slab correspondence.

* `LimitRowRegularScaleFullCaptureStatement'`: a subsequence of the row points converges within
  `C` (`LimitRowPointsConvergeWithin`) to a limit point at time `-a`;
* `limitRowRegularScalePointLimitLocal'_of_fullCapture`: the local identification from it;
* `LimitRowRegularScaleWindowGlueChartStatement'` (child `L4a″`): the binders of `L4a`; an atlas
  member `K` of the window family with a chart point `x` at time `-a` whose stage images are
  `g_k`-close to the row points;
* `limitRowRegularScaleFullCapture'_of_children`: the full capture over `L1`, `L3`, `L4a″`;
* `limitRowRegularScalePointLimit'_of_glueChildren`: the frozen statement over them.

This file imports `LimitRowGlueLocalTendstoTransfer`, whose proof consumes the proved transfer
lemmas `lrpl_*` of `LimitRowRegularScalePointLimitProof.lean`; that module does not import this
one, so there is no import cycle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Transport of point convergence along a reindexing of the family** (the unrestricted form of
`lrwc_window_transport`). -/
theorem lrgc_transport {A J : Set ℝ} {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    (κ f g : Option ℕ → Option ℕ) (hg : (fun o => κ (f o)) = g)
    {I₁ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    (hI : I₁ = fun o => I (κ o)) (hP : HEq P₁ (fun o => P (κ o)))
    (hC : HEq C₁ (C.reindex κ))
    {X₁ : ∀ o, (P₁ (f o)).flow.SpaceTime} {X : ∀ o, (P (g o)).flow.SpaceTime}
    (hX : HEq X₁ X)
    (h : (C₁.reindex f).PointConvergesWithin (fun o => (X₁ o).time) (fun o => (X₁ o).point) J) :
    (C.reindex g).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  subst hg
  obtain rfl := eq_of_heq hX
  exact h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Full capture.** In the setting of `LimitRowRegularScalePointLimitStatement' E`, a further
subsequence `σ'` of the row points converges within `C` to a limit point at time `-a`. -/
def LimitRowRegularScaleFullCaptureStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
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

/-- **The local identification over the full capture.** -/
theorem limitRowRegularScalePointLimitLocal'_of_fullCapture
    (hcap : LimitRowRegularScaleFullCaptureStatement'.{u} E) :
    LimitRowRegularScalePointLimitLocalStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨σ', hσ', p, hp, xs₁, hxs₁, hconv⟩ :=
    hcap Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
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
  refine ⟨pp, fun c hc => ⟨c, ⟨?_, hc⟩, le_rfl, hkey c ⟨?_, hc⟩⟩⟩
  · rw [hR]
    exact mem_Iic.2 (by linarith)
  · rw [hR]
    exact mem_Iic.2 (by linarith)

variable (E) in
/-- **Child `L4a″` (atlas-chart capture of the row points).** The binders of `L4a`; along a
further subsequence `τ` of the window family of `φ ∘ σ`, with `-s (τ k + M) ∈ [shiftStart, 0)`,
an atlas member `K` of Theorem 9.21 has a chart point `x` at time `-a` whose stage images
`lrglMap K k x` are `g_k(T_k - a)`-close to the row points `xs (τ k + M)`. -/
def LimitRowRegularScaleWindowGlueChartStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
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
      ∀ (a₀ : ℝ), a₀ < -a → ∀ (M : ℕ),
        (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      ∀ (hS : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∀ (hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial),
      ∀ (ρ' e t₀ : ℝ), 0 < ρ' → ρ' ^ 2 ≤ 1 → (Module.finrank ℝ E : ℝ) * ρ' ≤ e →
        a₀ + ρ' ^ 2 < t₀ → t₀ < -ρ' ^ 2 → t₀ < -a → -a - t₀ < (ρ' / 2) ^ 2 →
      ∀ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ →
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) →
        (∀ᶠ k in atTop, ENNReal.ofReal e <
          selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) →
        (∀ᶠ k in atTop, riemannianEDistOf
          ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + t₀))
          (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
          (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) <
            ENNReal.ofReal (ρ' / 8)) →
      ∀ (h : z ∈ (lrwcP Z φ R σ M a₀ none).flow.regularPart) (Tstar : ℝ),
        Tstar ∈ Ioc 0 ((ρ' / 2) ^ 2) →
        Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2)
          ((ρ' / 2) ^ 2) Tstar ⊆ smoothSet (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
            hS.ordConnected_times hIn hS.regularPartsCompatible' →
        (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar →
        (lrwcRS hS hIn).RmBoundedOn
          ((lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar)
          ((ρ' / 2) ^ 2)⁻¹ →
        -a - t₀ < Tstar →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧
          (∀ k, -s (τ k + M) ∈ Ico (Z (φ (σ (τ k + M)))).shiftStart 0) ∧
          ∃ K : ConvergenceChart (fun o => limitRowWindow Z (φ ∘ σ) R M a₀ (o.map τ))
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map τ)) (∅ ∩ Ioo a₀ 0),
          ∃ x ∈ lrglChartDom K, (x.time : ℝ) = -a ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
              riemannianEDistOf (I := 𝓘(ℝ, E))
                ((Z (φ (σ (τ k + M)))).S.base.metric ((Z (φ (σ (τ k + M)))).T + x.time))
                (show (Z (φ (σ (τ k + M)))).M from (xs (τ k + M)).point.val)
                (lrglMap K k x) < ENNReal.ofReal ε

/-- **The full capture over `L1`, `L3`, `L4a″`** (with `L2 = selbr_window_rows_thm924`,
Theorem 9.24 and `limitRowGlueLocalTendsto`). -/
theorem limitRowRegularScaleFullCapture'_of_children
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowGlueChartStatement'.{u} E) :
    LimitRowRegularScaleFullCaptureStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' (-a - 1)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have ha₀ : -a - 1 < -a := by linarith
  -- `L1`: the base point
  obtain ⟨ρ', e, t₀, hρ', hρ1, hne, hlo, hhi, ht₀, hgap, z, zs, hzt, hconv, hrad, hprox⟩ :=
    h1 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ (-a - 1) ha₀ M hlt hS
  have hIn : ∀ o, (lrwcP Z φ R σ M (-a - 1) o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (extend z zs o).time.2⟩
  -- `L2`: the row hypotheses of Theorem 9.24
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim hZ' hS hIn (extend z zs) hconv hρ' hρ1
    hne (by change -a - 1 + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  -- Theorem 9.24 at `z`
  have htop : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo (-a - 1) 0, (z.time : ℝ) < s' :=
    ⟨t₀ / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
  obtain ⟨-, h, Tstar, hTs, hsub, hU, hRm, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' z zs hconv htop (ρ' / 2) ((ρ' / 2) ^ 2) ((ρ' / 2) ^ 2)
    ((ρ' / 2) ^ 2)⁻¹ α (by positivity) (by positivity) (by positivity) hα hP
  -- `L3`: survival past `-a`
  have hsurv := h3 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ (-a - 1) ha₀
    M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs
    fun hlt' hg D' hD' vInf hv => ((hab hlt' hg).2 D' hD').2.1 vInf hv
  -- `L4a″`: the chart capture
  obtain ⟨τ, hτ, hsI, K, x, hx, hxt', hprox'⟩ := h4 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt
    hxf ha' μ hvar hμ (-a - 1) ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt
    hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  have hmono : StrictMono fun k => τ k + M := fun i j h => Nat.add_lt_add_right (hτ h) M
  have hs' : Tendsto (fun k => -s (τ k + M)) atTop (𝓝 (x.time : ℝ)) := by
    rw [hxt']
    exact (hs.comp hmono.tendsto_atTop).neg
  -- Theorem 9.21(c) for `K` at varying times (`limitRowGlueLocalTendsto`)
  obtain ⟨xs₁, hxs₁, hc⟩ := limitRowGlueLocalTendsto (E := E) Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) hZ' (-a - 1) M hlt hS τ hτ K x hx
    (fun k => -s (τ k + M)) hs' hsI (fun k => (xs (τ k + M)).point.val) hprox'
  -- transport from `(φ ∘ σ, C_σ)` back to `(φ, C)`
  have hc' := lrgc_transport (J := ∅) C (Option.map σ) (Option.map fun k => τ k + M)
    (Option.map (σ ∘ fun k => τ k + M)) (funext fun o => by cases o <;> rfl)
    (thm1528_subseq_domains_eq Z φ σ) (thm1528_subseq_family_heq Z φ σ R)
    (thm1528SubseqCorrespondence_heq Z φ R C σ)
    (X₁ := extend (P := fun o => limitRowFamily Z (φ ∘ σ) R (o.map fun k => τ k + M)) x xs₁)
    (X := extend (P := fun o => limitRowFamily Z φ R (o.map (σ ∘ fun k => τ k + M))) x xs₁)
    (Function.hfunext rfl fun o o' h => by
      obtain rfl := eq_of_heq h
      cases o <;> rfl) hc
  exact ⟨fun k => τ k + M, hmono, x, hxt', xs₁, hxs₁, hc'⟩

/-- **The frozen point-limit statement over `L1`, `L3`, `L4a″`.** -/
theorem limitRowRegularScalePointLimit'_of_glueChildren
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowGlueChartStatement'.{u} E) :
    LimitRowRegularScalePointLimitStatement'.{u} E :=
  limitRowRegularScalePointLimit'_of_local <|
    limitRowRegularScalePointLimitLocal'_of_fullCapture <|
      limitRowRegularScaleFullCapture'_of_children h1 h3 h4

end RicciFlow.Bamler.Structure
