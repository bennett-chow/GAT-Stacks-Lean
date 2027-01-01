/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor
import RicciFlow.Bamler.Structure.LimitRowRegularScaleTransportProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying

/-! # Child (P) of 3a-D, point compactness from a `W₁` bound, over one identification child

Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`: `Thm_compactness_sequence_pts`
(journal Theorem 6.20, l.4050) and the remark after it (journal Remark 6.21), Definition 6.10,
`Thm_conv_parab_nbhd` (Theorem 9.58, l.6202) and `Thm_smooth_convergence` (Theorem 9.31(a)).

`weakBckwdsDevAnchorPointLimit_of_children` proves the frozen
`WeakBckwdsDevAnchorPointLimitStatement` (`WeakBckwdsDevAnchorDensityFloor.lean`) over one
open child. The three steps:

* **(P1) kernel subconvergence from the `W₁` bound, proved here.** The row `W₁` integral is the
  transport distance from `δ_x` to the pole kernel of the slab pair
  (`LimitRow.wassersteinOnePrimal_dirac_slabConjugate_eq_lintegral`), and Theorem 6.20
  (`ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit`) gives a further subsequence whose
  backward kernels converge within `C` to a conjugate heat flow `μ` on the open past of `s₀`
  with `Var(μ_t) ≤ H_n (s₀ - t)`. No density floor enters: point *kernel* compactness does come
  from the `W₁` bound alone.
* **(P-ID) the kernel limit is a point kernel** (`WeakBckwdsDevAnchorPointLimitKernelStatement`,
  **open**): with the radius floor and the `W₁` bound, `μ` is the backward kernel of a point of
  `R` at `s₀`. This is the density-free sibling of the proved
  `LimitRowRegularScalePointKernelStatement'`, whose proof
  (`limitRowRegularScalePointLimit'`) uses the potential floor `f ≤ ρ⁻¹` substantively (the
  worldline density bound `limitRowStaticWorldlineKernelLower`, feeding the survival argument of
  Theorem 9.58(b)).
* **(P2) regularity, proved here** (`weakBckwdsDevAnchorPointLimit_regular`): a within-`C`
  limit at a negative time of row points with a radius floor lies in `ℛ` (Definition 9.30,
  Theorem 9.31(a)). The proof is the first half of `limitRowRegularScaleLimitSlice'`, which only
  reads the radius part of its floor.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` input; neither `ℛ = ℛ*` nor `ℛ* ⊆ ℛ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The open child -/

variable (E) in
/-- **Child (P-ID): the kernel limit of radius-floor row points at bounded `W₁` is a point
kernel** (Bamler II, Theorem 9.58 and Definition 6.10; the obstruction is journal Remark 6.21).

Along an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to zero, let row points
`xs n` of the slab pairs along `φ ∘ σ` at the fixed relative time `s₀ ∈ (-1, 0)` have
`r_Rm ≥ r` at `T + s₀` and transport distance `≤ D₁` to the pole kernel, and let their backward
kernels converge within `C` (reindexed along `σ`, on compact intervals) to a conjugate heat flow
`μ` of `R` on the open past of `s₀` with `Var(μ_t) ≤ H_n (s₀ - t)`. Then `μ` is the backward
kernel of a point of `R` at `s₀`.

*Why believed (route).* Hamilton compactness on the two-sided `P(xs n; r)` gives a smooth limit
piece through the worldline of the limit; the kernels of `xs n` concentrate in it near `s₀`.
The missing step is that this piece is not discarded by `R` at or just after `s₀`.

*Refute verdict: open, high risk.* Not vacuous (static flat rows, `xs n` the basepoints). The
generic metric-flow form is false (Remark 6.21: a kernel based in a component discarded at
`s₀`). Theorem 9.58(b) shows that discarding forces the pole density to tend to `0` near the
worldline, which is exactly the situation of the contradiction argument of 3a-D, so this child
is not weaker than the density floor it is meant to prove: (P-ID), (P1), (P2), (U) and the
positivity of `v^∞` on `ℛ` give `K(p, T; x, T + s₀) ≥ δ(r, D₁, s₀)` for radius-floor points at
bounded `W₁`. The proved sibling `LimitRowRegularScalePointKernelStatement'` assumes that
density floor. Bamler III's proof of `Lem_weak_bckwds_pseudo` does not argue this way: it finds
the limit point through the Euclidean splitting of `ℛ_{t*}` and pseudolocality forward to time
`0`, data not carried by this child. No counterexample with limit rows was found (a bottleneck
would have to stay thin over a time `|s₀|` in smooth, noncollapsed rows). -/
def WeakBckwdsDevAnchorPointLimitKernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (s₀ r D₁ : ℝ), s₀ ∈ Ioo (-1 : ℝ) 0 → 0 < r →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = s₀) →
        (∀ n, ENNReal.ofReal r ≤ curvatureRadius (Z (φ (σ n))).S
          (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T + s₀)) →
        (∀ n, wassersteinOnePrimal (Measure.dirac (xs n).point).toProbabilityMeasure
          ((Z (φ (σ n))).slabPair.conjugate.probability (xs n).time) ≤ ENNReal.ofReal D₁) →
      ∀ (hs₀ : s₀ ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio s₀ ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure
            (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (s₀ - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim s₀ fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
        ∃ p : R.flow.Slice ⟨s₀, hs₀⟩,
          μ = MetricFlow.kernelFlowFrom R.flow ⟨s₀, hs₀⟩ p inter_subset_left fun _ hs => hs.2.le

/-! ## (P1): the row `W₁` integral is the slab transport distance -/

/-- **The transport distance from `δ_w` to the pole kernel of the slab pair is the row
integral `∫ d_{T+t}(w, ·) dν_{p,T; T+t}`.** -/
theorem LimitRow.wassersteinOnePrimal_dirac_slabConjugate_eq_lintegral
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y) (t : X.slabPair.times)
    (w : X.slabPair.flow.Slice t) :
    wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
        (X.slabPair.conjugate.probability t) =
      ∫⁻ z, riemannianEDistOf (X.S.base.metric (X.T + t)) (show X.M from w.val) z
        ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t) := by
  let t' : Icc X.shiftStart 0 := t
  have hmetric : X.shiftMetric t' = X.S.base.metric (X.T + t') := X.shiftMetric_apply t'
  rw [wassersteinOnePrimal_dirac]
  have hiso := X.slabConjugate.restrictSupport_isometry t'
  have hme := X.slabConjugate.restrictSupport_measurableEmbedding t'
  have hfm : Measurable fun v : X.slabFlow.Slice t' =>
      edist (α := X.slabFlow.Slice t') w.val v :=
    (continuous_const.edist continuous_id).measurable
  calc ∫⁻ y, edist w y ∂(X.slabPair.conjugate.probability t :
        Measure (X.slabPair.flow.Slice t))
      = ∫⁻ y, edist (α := X.slabFlow.Slice t') w.val y.val
          ∂(X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t)) := by
        refine lintegral_congr fun y => ?_
        exact (hiso.edist_eq w y).symm
    _ = ∫⁻ v, edist (α := X.slabFlow.Slice t') w.val v
          ∂(Measure.map (α := X.slabPair.flow.Slice t) (β := X.slabFlow.Slice t')
            (fun y => y.val)
            (X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t))) :=
        (lintegral_map hfm hme.measurable).symm
    _ = ∫⁻ v : X.M, edist (α := X.slabFlow.Slice t') w.val v
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) := by
        rw [← X.slabConjugate_probability t',
          ← ofConjugateHeatFlowSupport_map_probability X.slabConjugate t']
        rfl
    _ = _ := by
        refine lintegral_congr fun v => ?_
        change riemannianEDistOf (X.shiftMetric t') w.val v = _
        rw [hmetric]

/-! ## (P2): regularity of radius-floor limits -/

/-- **Within-`C` limits at negative times of row points with a radius floor lie in `ℛ`**
(Definition 9.30, Theorem 9.31(a)). The first half of the proof of
`limitRowRegularScaleLimitSlice'`, which reads only the radius floor. -/
theorem weakBckwdsDevAnchorPointLimit_regular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {r : ℝ} (hr : 0 < r) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {τ : ℕ → ℝ} {x : ∀ k, (Z (φ (κ k))).M}
    (hx : ∀ k, ENNReal.ofReal r ≤
      curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + τ k))
    {p : R.flow.SpaceTime} (hp0 : (p.time : ℝ) < 0)
    (hp : LimitRowAlongPointsConverge C κ τ x p) : p ∈ R.flow.regularPart := by
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨M', -, hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily' Y Z hlim φ R C hZ κ hκ τ x p hp0 hp
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  have hfloor : ∀ k, ENNReal.ofReal r ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := hx (k + M')
    rw [← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r', α, hr', hα, hc⟩ := (limitRowWindowChartRealization_of_children
    limitRowWindowRowChart limitRowWindowParabolicNeighborhood) Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr' hα hc
  have hregW :
      X none ∈ (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS' _ _ _ (X none) hsm (limitRowWindow_htop (X none))).1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
        Set R.times) =
        {t : R.times | ((p.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((p.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(((p.time : ℝ) - 1) + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (((p.time : ℝ) - 1) + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (((p.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith
  have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (X none)).mp hregW
  rw [← hX0]
  exact h

/-! ## The closure -/

/-- **`WeakBckwdsDevAnchorPointLimitStatement` (child (P) of 3a-D) over (P-ID).** (P1): the
`W₁` integrals are slab transport distances, and Theorem 6.20 gives a kernel limit `μ`; (P-ID)
makes `μ` the kernel of a point `p` at `s₀`, which is convergence within `C`
(`pointConvergesWithin_iff`); (P2) puts `p` in `ℛ`. -/
theorem weakBckwdsDevAnchorPointLimit_of_children
    (hK : WeakBckwdsDevAnchorPointLimitKernelStatement.{u} E) :
    WeakBckwdsDevAnchorPointLimitStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ s₀ r D₁ hs₀ hr κ hκ x hx hw
  have hφ : StrictMono φ := hZ.1
  have hR : R.times = Iic 0 := hZ.2.1
  have hev1 : ∀ᶠ k in atTop, (Z (φ (κ k))).shiftStart ≤ 4 * s₀ :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hφ.comp hκ).tendsto_atTop).eventually (eventually_le_atBot _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev1
  let κ₁ : ℕ → ℕ := fun k => κ (k + N)
  have hκ₁ : StrictMono κ₁ := hκ.comp fun _ _ h => Nat.add_lt_add_right h N
  have hstart : ∀ n, (Z (φ (κ₁ n))).shiftStart ≤ 4 * s₀ := fun n =>
    hN (n + N) (Nat.le_add_left N n)
  have htmem : ∀ n, s₀ ∈ Icc (Z (φ (κ₁ n))).shiftStart 0 := fun n =>
    ⟨by linarith [hstart n, hs₀.2], hs₀.2.le⟩
  have hsupp : ∀ n, x (n + N) ∈ ((Z (φ (κ₁ n))).slabConjugate.probability ⟨s₀, htmem n⟩ :
      Measure ((Z (φ (κ₁ n))).slabFlow.Slice ⟨s₀, htmem n⟩)).support := fun n => by
    rw [(Z (φ (κ₁ n))).thm1528Pole_slabConjugate_support_eq_univ
      ⟨s₀, by linarith [hstart n, hs₀.2], hs₀.2⟩]
    exact mem_univ _
  let xs₀ : ∀ n, (Z (φ (κ₁ n))).slabPair.flow.SpaceTime := fun n =>
    ⟨⟨s₀, htmem n⟩, ⟨x (n + N), hsupp n⟩⟩
  have hDn : ∀ n, wassersteinOnePrimal (Measure.dirac (xs₀ n).point).toProbabilityMeasure
      ((Z (φ (κ₁ n))).slabPair.conjugate.probability (xs₀ n).time) ≤ ENNReal.ofReal D₁ :=
    fun n => ((Z (φ (κ₁ n))).wassersteinOnePrimal_dirac_slabConjugate_eq_lintegral
      (xs₀ n).time (xs₀ n).point).trans_le (hw (n + N))
  have hT : Tendsto (fun n => ((xs₀ n).time : ℝ)) atTop (𝓝 s₀) :=
    (tendsto_const_nhds (x := s₀)).congr fun _ => rfl
  have hconv := hZ.2.2.2.2.2.2.2
  have hQ := hconv.comp_strictMono hκ₁
  have hH : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ₁)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
    | some n =>
      exact (Z (φ (κ₁ n))).slabFlow_isHConcentrated.restrictSupport _
  have hneg : s₀ ∈ Iic (0 : ℝ) := hs₀.2.le
  obtain ⟨κ', hκ', μ, hvar, hμ⟩ := hQ.exists_kernelFlowFrom_limit
    (ordConnected_Iic (a := (0 : ℝ))) hH (fun n => (xs₀ n).time) (tlim := s₀) hT hneg
    ⟨s₀ - 1, by change s₀ - 1 ≤ 0; linarith only [hs₀.2], by linarith only⟩
    (fun n => (xs₀ n).point) hDn
  have hs₀R : s₀ ∈ R.times := by
    rw [hR]
    exact hneg
  let σ : ℕ → ℕ := fun n => κ₁ (κ' n)
  have hconv' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C) (f := fun o => (o.map κ').map κ₁)
    (g := Option.map σ) (funext fun o => by cases o <;> rfl)
    (S' := fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
      Iio (o.elim s₀ fun n => ((xs₀ (κ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs₀ (κ' n)).time (xs₀ (κ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hμ
  obtain ⟨p, hp⟩ := hK Y Z hlim φ R C hZ s₀ r D₁ hs₀ hr σ (hκ₁.comp hκ')
    (fun n => xs₀ (κ' n)) (fun _ => rfl) (fun n => hx (κ' n + N)) (fun n => hDn (κ' n))
    hs₀R μ hvar
    (conjugateFlowConvergesWithinOnCompacts_reindex_congr (P := limitRowFamily Z φ R)
      (C := C) rfl rfl (fun o => by cases o <;> exact HEq.rfl) hconv')
  have hpc : LimitRowAlongPointsConverge C (κ ∘ fun n => κ' n + N) (fun _ => s₀)
      (fun k => x (κ' k + N)) ⟨⟨s₀, hs₀R⟩, p⟩ := by
    refine ⟨fun n => xs₀ (κ' n), fun _ => ⟨rfl, rfl⟩, ?_⟩
    rw [MetricFlow.Correspondence.pointConvergesWithin_iff]
    refine ⟨hT.comp hκ'.tendsto_atTop, ?_⟩
    refine conjugateFlowConvergesWithinOnCompacts_reindex_congr rfl
      (funext fun o => by cases o <;> rfl) (fun o => ?_) hconv'
    cases o with
    | none => exact heq_of_eq hp
    | some n => exact HEq.rfl
  have hκ'' : StrictMono fun n => κ' n + N := fun _ _ h => Nat.add_lt_add_right (hκ' h) N
  refine ⟨fun n => κ' n + N, hκ'', ⟨⟨s₀, hs₀R⟩, p⟩, ?_, rfl, hpc⟩
  exact weakBckwdsDevAnchorPointLimit_regular Z hlim hZ hr (hκ.comp hκ'')
    (fun k => hx (κ' k + N)) (show s₀ < 0 from hs₀.2) hpc

end RicciFlow.Bamler.Structure
