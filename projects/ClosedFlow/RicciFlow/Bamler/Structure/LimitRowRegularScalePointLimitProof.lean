/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScalePointKernelProof

/-! # The point limit of regular-scale row points, over a local identification child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.10 (kernel form), `Thm_conv_parab_nbhd`
(l.6202); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285.

`limitRowRegularScalePointLimit'_of_local` proves the frozen
`LimitRowRegularScalePointLimitStatement' E` from the child
`LimitRowRegularScalePointLimitLocalStatement' E` (**local identification**: a point `p` of `R`
at `-a` with `μ_t = ν_{p;t}` at times `t` arbitrarily close below `-a`). Glue: by the
reproduction formula agreement at `t` gives agreement at every `s ≤ t`, so `μ = ν_p`, and with
`-s n → -a` this is the convergence of the row points to `p` (`pointConvergesWithin_iff`).

`limitRowRegularScalePointLimitLocal'_of_windowCapture` proves the local child from
`LimitRowRegularScaleWindowCaptureStatement' E` (**window capture**: a further subsequence of
the row points converges to a point at `-a` within the correspondence restricted to a window
`(a₀, 0)`, `a₀ < -a`). Glue: the window kernel convergence passes to `C` on truncations inside
the window (`lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed`), the given
convergence to `μ` shrinks to the same truncations
(`lrpl_conjugateFlowConvergesWithinOnCompacts_mono`), and within-`C` limits are unique
(`eq_none_of_eq_some`). Window convergence does not by
itself give convergence in `C` (pasts below the window); the given `μ` supplies it.

No statement downstream of `LimitRowRegularScaleSubconvergeStatement'` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (local identification of the kernel limit).** In the setting of
`LimitRowRegularScalePointLimitStatement' E` there is a point `p` of `R` at `-a` such that for
every `c < -a` some time `t ∈ [c, -a)` has `μ_t = ν_{p;t}`. -/
def LimitRowRegularScalePointLimitLocalStatement' : Prop :=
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
      ∀ (ha' : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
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
        ∃ p : R.flow.Slice ⟨-a, ha'⟩, ∀ c < -a, ∃ t : ℝ, ∃ ht : t ∈ R.times ∩ Iio (-a),
          c ≤ t ∧ μ.probability ⟨t, ht⟩ =
            R.flow.kernelProbability ⟨t, ht.1⟩ ⟨-a, ha'⟩ ht.2.le p


/-! ## Two transfers of conjugate-flow convergence -/

section Transfer

open MetricFlow MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ}

/-- Restrict a conjugate heat flow on the truncation `S` to a smaller truncation `S'`. -/
def lrplRestrict {J : Set ℝ} {F : MetricFlow.{u} J} {S S' : Set ℝ} {hS : S ⊆ J}
    (μ : (F.restrict hS).ConjugateHeatFlow) (h : S' ⊆ S) :
    (F.restrict (h.trans hS)).ConjugateHeatFlow where
  probability t := μ.probability ⟨t, h t.2⟩
  reproduction s t hst := μ.reproduction ⟨s, h s.2⟩ ⟨t, h t.2⟩ hst

/-- **Shrinking the truncations.** Convergence on compacts passes to smaller truncations `S'`
that agree with `S` on every compact interval of `S' none`. -/
theorem lrpl_conjugateFlowConvergesWithinOnCompacts_mono {F : ∀ o, MetricFlow.{u} (I o)}
    {A : Set ℝ} (C : Correspondence.{u, u} F A) {S S' : Option ℕ → Set ℝ}
    (hS : ∀ o, S o ⊆ I o) (hS'S : ∀ o, S' o ⊆ S o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (J : Set ℝ)
    (hloc : ∀ a b : ℝ, Icc a b ⊆ S' none → ∀ o, S' o ∩ Icc a b = S o ∩ Icc a b)
    (h : C.ConjugateFlowConvergesWithinOnCompacts S hS μ J) :
    C.ConjugateFlowConvergesWithinOnCompacts S' (fun o => (hS'S o).trans (hS o))
      (fun o => lrplRestrict (μ o) (hS'S o)) J := by
  intro a b hab
  obtain ⟨-, hJn, E, hE, hgood, hvol, hw⟩ := h a b (hab.trans (hS'S none))
  have hset (o : Option ℕ) : S' o ∩ (A ∩ Icc a b) = S o ∩ (A ∩ Icc a b) := by
    have h1 := hloc a b hab o
    ext t
    constructor
    · intro ht
      exact ⟨hS'S o ht.1, ht.2⟩
    · intro ht
      have : t ∈ S o ∩ Icc a b := ⟨ht.1, ht.2.2⟩
      rw [← h1] at this
      exact ⟨this.1, ht.2⟩
  refine ⟨fun t ht => hab ht.2, ?_, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hJn] with n hn
    intro t ht
    have h2 : t ∈ S (some n) ∩ Icc a b := ⟨hn ht, ht.2⟩
    rw [← hloc a b hab (some n)] at h2
    exact h2.1
  · filter_upwards [hgood] with n hn
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have h3 := hn.1 ⟨ht.1, hS'S none ht.2⟩
      change t ∈ (S' (some n) ∩ (A ∩ Icc a b)) \ E n
      rw [hset]
      exact h3
    · rw [hset, hset]
      exact hn.2.1
    · intro t ht
      have ht' : t ∈ (S none ∩ (A ∩ Icc a b)) \ E n := by
        change t ∈ (S' none ∩ (A ∩ Icc a b)) \ E n at ht
        rw [hset] at ht
        exact ht
      exact hn.2.2 ht'
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro t ht₁ ht₀ hc hE'
    exact hn t (hS'S _ ht₁) (hS'S _ ht₀) hc hE'

/-- **From a window to the whole correspondence, inside the window.** Convergence on compacts
in the correspondence restricted to a window `W` gives convergence in the original
correspondence, for conjugate heat flows on truncations inside the window. -/
theorem lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) {S : Option ℕ → Set ℝ}
    (hS : ∀ o, S o ⊆ ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times)
    (μ : ∀ o, (((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).flow.restrict
      (hS o)).ConjugateHeatFlow) (J : Set ℝ)
    (h : (restrictIndexedCorrespondence P C W).ConjugateFlowConvergesWithinOnCompacts S hS μ J) :
    C.ConjugateFlowConvergesWithinOnCompacts S (fun o => (hS o).trans inter_subset_right) μ J := by
  intro a b hab
  have hW : ∀ o, ∀ t ∈ S o, t ∈ W := fun o t ht => (hS o ht).1.2
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hw⟩ := h a b hab
  have hamb : (A ∩ W) ∩ Icc a b = A ∩ Icc a b := by
    ext t
    exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, hW none t (hab ht.2)⟩, ht.2⟩⟩
  refine ⟨hJ0, hJn, E, fun n => ⟨(hE n).1, fun t ht => ?_⟩, ?_, hvol, ?_⟩
  · have h1 := (hE n).2 ht
    rw [hamb] at h1
    exact h1
  · filter_upwards [hgood] with n hn
    obtain ⟨h1, h2, h3⟩ := hn
    have e1 : ∀ o, (S o ∩ ((A ∩ W) ∩ Icc a b)) \ E n = (S o ∩ (A ∩ Icc a b)) \ E n :=
      fun o => by rw [hamb]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have h4 := h1 ht
      rw [e1] at h4
      exact h4
    · rw [← e1, ← e1]
      exact h2
    · intro t ht
      rw [← e1] at ht
      have h4 := h3 ht
      exact ⟨⟨h4.1.1.1.1, h4.1.2.1.1, h4.1.2.2⟩, ⟨h4.2.1.1.1, h4.2.2.1.1, h4.2.2.2⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro t hn' h0 hc hE'
    have hc' : t ∈ ((restrictIndexedCorrespondence P C W).restrictTime
        (inter_subset_left : (A ∩ W) ∩ Icc a b ⊆ A ∩ W)).commonTimes (some n) none :=
      ⟨⟨⟨⟨hc.1.1, hS _ hn'⟩, hc.1.2.1, hW _ t hn'⟩, ⟨hc.1.2.1, hW _ t hn'⟩, hc.1.2.2⟩,
        ⟨⟨⟨hc.2.1, hS _ h0⟩, hc.2.2.1, hW _ t h0⟩, ⟨hc.2.2.1, hW _ t h0⟩, hc.2.2.2⟩⟩
    exact hn t hn' h0 hc' hE'

/-- Kernel rows of equal space-time points agree. -/
theorem lrpl_kernelProbability_congr {J : Set ℝ} (F : MetricFlow.{u} J) (r : J)
    {y z : F.SpaceTime} (h : y = z) (h₁ : r ≤ y.time) (h₂ : r ≤ z.time) :
    F.kernelProbability r y.time h₁ y.point = F.kernelProbability r z.time h₂ z.point := by
  subst h
  rfl

end Transfer

variable (E) in
/-- **Child (window capture).** In the setting of `LimitRowRegularScalePointLimitStatement' E`,
for some window `(a₀, 0)` with `a₀ < -a`, a further subsequence `σ'` of the row points
converges, within the correspondence restricted to the window, to a point of the window limit
at time `-a`.

Why true. Bamler II, `Thm_conv_parab_nbhd` on the window `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict`): take `t₀ ∈ (-a - ρ²/4, -a)` and a point `z`
of the window limit at `t₀` near which `μ_{t₀}` has mass, with approximants `z_i` within `C`
(`Setting.exists_pointConvergesWithin_extend`) close to `x_i(t₀)` in `P(x_i; ρ)`, where
`|Rm| ≤ ρ⁻²`; `thm924` at `z` gives an unscathed `P°(z; D, -T⁻, T*)` in `ℛ*`; the potential
floor `f ≤ ρ⁻¹` bounds the density of `μ` near the worldline of `z` from below up to `-a`, so
by (b) `T* > -a - t₀`; the row points lie over a compact set of a chart of the atlas
(`thm921_atlas_of_setting`), and `ConvergenceChart.converges_iff` gives the window limit. -/
def LimitRowRegularScaleWindowCaptureStatement' : Prop :=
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
        (∀ t, metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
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
        ∃ a₀ < -a, ∃ σ' : ℕ → ℕ, StrictMono σ' ∧
          ∃ X : ∀ o, ((limitRowFamily Z φ R (Option.map (fun n => σ (σ' n)) o)).restrict
              (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime,
            ((X none).time : ℝ) = -a ∧
            (∀ n, ((X (some n)).time : ℝ) = -s (σ' n) ∧
              (show (Z (φ (σ (σ' n)))).M from Subtype.val (X (some n)).point) =
                (show (Z (φ (σ (σ' n)))).M from (xs (σ' n)).point.val)) ∧
            (restrictIndexedCorrespondence
              (fun o => limitRowFamily Z φ R (Option.map (fun n => σ (σ' n)) o))
              (C.reindex (Option.map fun n => σ (σ' n))) (Ioo a₀ 0)).PointConvergesWithin
              (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a₀ 0)

/-- **The local identification over the window capture.** -/
theorem limitRowRegularScalePointLimitLocal'_of_windowCapture
    (hcap : LimitRowRegularScaleWindowCaptureStatement'.{u} E) :
    LimitRowRegularScalePointLimitLocalStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨a₀, ha₀, σ', hσ', X, hX0, hXn, hconv⟩ :=
    hcap Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  set κ : ℕ → ℕ := fun n => σ (σ' n) with hκ
  have hR : R.times = Iic 0 := hZ.2.1
  have hCs : ∀ t, TopologicalSpace.SeparableSpace (C.Space t) := hZ.2.2.2.2.2.2.1
  -- the terminal times
  have hT : ∀ o : Option ℕ, ((X o).time : ℝ) = o.elim (-a) fun n => ((xs (σ' n)).time : ℝ) := by
    intro o
    cases o with
    | none => exact hX0
    | some n => exact (hXn n).1.trans (hxt (σ' n)).symm
  -- the window kernels converge in `C` along `κ`
  have hk := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).2
  have hν := lrpl_conjugateFlowConvergesWithinOnCompacts_of_restrictIndexed
    (fun o => limitRowFamily Z φ R (Option.map κ o)) (C.reindex (Option.map κ)) (Ioo a₀ 0) _ _ _ hk
  rw [Set.empty_inter] at hν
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
  -- shrink the truncations to the window
  have hS'S : ∀ o : Option ℕ,
      (((limitRowFamily Z φ R (Option.map κ o)).restrict
        (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).times ∩ Iio ((X o).time : ℝ)) ⊆
      (limitRowFamily Z φ R (o.map κ)).times ∩
        Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ)) := fun o t ht =>
    ⟨ht.1.2, by rw [← hT o]; exact ht.2⟩
  have hloc : ∀ a₁ b₁ : ℝ, Icc a₁ b₁ ⊆
      (((limitRowFamily Z φ R (Option.map κ none)).restrict
        (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).times ∩ Iio ((X none).time : ℝ)) →
      ∀ o : Option ℕ,
      (((limitRowFamily Z φ R (Option.map κ o)).restrict
        (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).times ∩ Iio ((X o).time : ℝ)) ∩ Icc a₁ b₁ =
      ((limitRowFamily Z φ R (o.map κ)).times ∩
        Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ))) ∩ Icc a₁ b₁ := by
    intro a₁ b₁ hab o
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hS'S o h1, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hb := hab ⟨h3.1.trans h3.2, le_rfl⟩
      have ha := hab ⟨le_rfl, h3.1.trans h3.2⟩
      have e1 : a₀ < a₁ := ha.1.1.2.1
      have e2 : b₁ < 0 := hb.1.1.2.2
      refine ⟨⟨⟨⟨(limitRowFamily Z φ R (Option.map κ o)).subset h1,
        lt_of_lt_of_le e1 h3.1, lt_of_le_of_lt h3.2 e2⟩, h1⟩, ?_⟩, h3⟩
      change t < ((X o).time : ℝ)
      rw [hT o]
      exact h2
  have hμW := lrpl_conjugateFlowConvergesWithinOnCompacts_mono (C.reindex (Option.map κ))
    (fun _ => inter_subset_left) hS'S _ ∅ hloc hμ'
  -- the two limits agree
  have hsome : ∀ n, lrplRestrict (MetricFlow.kernelFlowFrom _ (xs (σ' n)).time
      (xs (σ' n)).point inter_subset_left fun _ hs => hs.2.le) (hS'S (some n)) =
      MetricFlow.kernelFlowFrom _ (X (some n)).time (X (some n)).point inter_subset_left
        fun _ hs => hs.2.le := by
    intro n
    have hY : ((limitRowFamily Z φ R (some (κ n))).flow.restrictSpaceTimeEquiv
        inter_subset_right (X (some n))).val = xs (σ' n) :=
      LimitRow.slabPair_spaceTime_ext (Z (φ (σ (σ' n))))
        ((hXn n).1.trans (hxt (σ' n)).symm) (hXn n).2
    apply MetricFlow.ConjugateHeatFlow.ext
    intro t
    exact (lrpl_kernelProbability_congr _ _ hY _ _).symm
  have heq := MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
    (C := C.reindex (Option.map κ)) (fun t => hCs t) hμW hν hsome ?_
  swap
  · intro t ht
    have ht1 : t < ((X none).time : ℝ) := ht.2
    rw [hX0] at ht1
    refine ⟨t, (t + -a) / 2, le_rfl, by linarith, fun r hr => ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · exact mem_Iic.2 (by linarith [hr.2])
    · exact lt_of_lt_of_le ht.1.1.2.1 hr.1
    · linarith [hr.2]
    · change r ∈ R.times
      rw [hR]
      exact mem_Iic.2 (by linarith [hr.2])
    · change r < ((X none).time : ℝ)
      rw [hX0]
      linarith [hr.2]
    · exact mem_Iic.2 (by linarith [hr.2])
  -- read off the point
  obtain ⟨y, hy, hkey⟩ : ∃ y : R.flow.SpaceTime, ∃ hy : (y.time : ℝ) = -a,
      ∀ t (ht : t ∈ R.times ∩ Iio (-a)), a₀ < t →
        μ.probability ⟨t, ht⟩ = R.flow.kernelProbability ⟨t, ht.1⟩ y.time
          (show t ≤ (y.time : ℝ) from hy ▸ ht.2.le) y.point := by
    refine ⟨(R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val, hX0, ?_⟩
    intro t ht hta
    have hta' : t < -a := ht.2
    have htW : t ∈ ((limitRowFamily Z φ R (Option.map κ none)).restrict
        (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).times ∩ Iio ((X none).time : ℝ) := by
      refine ⟨⟨⟨mem_Iic.2 (by linarith), hta, by linarith⟩, ht.1⟩, ?_⟩
      change t < ((X none).time : ℝ)
      rw [hX0]
      exact ht.2
    exact congrArg (fun m => MetricFlow.ConjugateHeatFlow.probability m ⟨t, htW⟩) heq
  obtain ⟨⟨yt, hyt⟩, yp⟩ := y
  change yt = -a at hy
  subst hy
  refine ⟨yp, fun c hc => ⟨max c ((a₀ + -a) / 2), ⟨?_, ?_⟩, le_max_left _ _, ?_⟩⟩
  · rw [hR]
    exact mem_Iic.2 (max_le (by linarith) (by linarith))
  · exact max_lt hc (by linarith)
  · exact hkey _ _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))

/-- **Local agreement with a point kernel is global agreement** (reproduction formula). -/
theorem conjugateHeatFlow_eq_kernelFlowFrom_of_local {I : Set ℝ} (F : MetricFlow.{u} I)
    {T : ℝ} (hT : T ∈ I) (p : F.Slice ⟨T, hT⟩)
    (μ : (F.restrict (inter_subset_left : I ∩ Iio T ⊆ I)).ConjugateHeatFlow)
    (hloc : ∀ c < T, ∃ t : ℝ, ∃ ht : t ∈ I ∩ Iio T,
      c ≤ t ∧ μ.probability ⟨t, ht⟩ = F.kernelProbability ⟨t, ht.1⟩ ⟨T, hT⟩ ht.2.le p) :
    μ = MetricFlow.kernelFlowFrom F ⟨T, hT⟩ p inter_subset_left fun _ hs => hs.2.le := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro r
  obtain ⟨t, ht, hrt, heq⟩ := hloc r r.2.2
  have hle : r ≤ (⟨t, ht⟩ : ↥(I ∩ Iio T)) := hrt
  apply toMeasure_injective
  rw [μ.reproduction r ⟨t, ht⟩ hle,
    (MetricFlow.kernelFlowFrom F ⟨T, hT⟩ p inter_subset_left fun _ hs => hs.2.le).reproduction
      r ⟨t, ht⟩ hle]
  rw [heq]
  rfl

/-- **The frozen point-limit statement over the local identification child.** -/
theorem limitRowRegularScalePointLimit'_of_local
    (hloc : LimitRowRegularScalePointLimitLocalStatement'.{u} E) :
    LimitRowRegularScalePointLimitStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨p, hp⟩ := hloc Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  have hμp := conjugateHeatFlow_eq_kernelFlowFrom_of_local R.flow ha' p μ hp
  subst hμp
  refine ⟨id, strictMono_id, ⟨⟨-a, ha'⟩, p⟩, xs, fun n => ⟨hxt n, rfl⟩, ?_⟩
  refine (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact (hs.neg).congr fun n => (hxt n).symm
  · refine conjugateFlowConvergesWithinOnCompacts_reindex_congr
      (P := limitRowFamily Z φ R) (C := C) (f := Option.map σ)
      (g := Option.map fun n => σ (id n)) rfl
      (funext fun o => by cases o <;> rfl) (fun o => by cases o <;> exact HEq.rfl) hμ

end RicciFlow.Bamler.Structure
