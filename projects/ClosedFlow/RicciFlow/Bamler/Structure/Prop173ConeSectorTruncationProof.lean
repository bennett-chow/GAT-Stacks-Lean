/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeSectorGen

/-! # The truncated cone sector tests of Proposition 17.3, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777), as used in the proof of `Prop_eps_reg_codim_4_weaker` (line 7316).

The frozen `NConeSectorTruncationStatementGen E n` (`Prop173ConeSectorGen.lean`) is closed
here over two named children, at the steps the source argument takes:

* `NConeSectorFixedTruncationStatementGen`: the tests on each fixed truncation
  `sector ∩ {r > b} ∩ Φ⁻¹ (S.domain i)`, `b > 0`, where the cone charts do not degenerate;
* `NConeSectorRowVertexStatementGen`: the row masses near the vertex are small, uniformly
  in the truncation radius.

Proved here (the glue `nConeSectorTruncationGen_of_children`):

* the truncated domains `nSectorTrunc` are measurable and `S.chart i ∘ Φ` is a measurable
  embedding on them (Lusin–Souslin, `MeasurableSet.image_of_continuousOn_injOn`);
* the truncated row measures restrict to each other (`nSectorRowMeasure_restrict`);
* the cone density bound `≤ C r` and hence the vertex estimate and local finiteness of
  `nSplitConeMeasure`;
* the diagonal choice of truncation radii `ε i → 0` (`exists_diagonal_seq`);
* the `η / 2 + η / 2` convergence argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The diagonal choice -/

/-- **Diagonal choice of truncation radii.** If for every `j` and every fixed `a > 0` the
property `Q j a i` holds eventually in `i`, there are radii `ε i > 0`, `ε i → 0`, with
`Q j (ε i) i` eventually in `i` for every `j`. -/
theorem exists_diagonal_seq {Q : ℕ → ℝ → ℕ → Prop}
    (h : ∀ j, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop, Q j a i) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ j, ∀ᶠ i in atTop, Q j (ε i) i := by
  classical
  let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ha : ∀ m, 0 < a m := fun m => by positivity
  have hQ : ∀ m, ∀ᶠ i in atTop, ∀ j ∈ Iic m, Q j (a m) i := fun m =>
    (eventually_all_finite (finite_Iic m)).2 fun j _ => h j (a m) (ha m)
  choose N hN using fun m => eventually_atTop.1 (hQ m)
  let P : ℕ → ℕ → Prop := fun i m => ∀ m' ≤ m, N m' ≤ i
  let M : ℕ → ℕ := fun i => Nat.findGreatest (P i) i
  have key : ∀ m i, (Finset.range (m + 1)).sup N ≤ i → m ≤ i → m ≤ M i ∧ P i (M i) := by
    intro m i hi hmi
    have hPm : P i m := fun m' hm' =>
      le_trans (Finset.le_sup (f := N) (Finset.mem_range.2 (Nat.lt_succ_of_le hm'))) hi
    exact ⟨Nat.le_findGreatest hmi hPm, Nat.findGreatest_spec hmi hPm⟩
  have hM : Tendsto M atTop atTop := tendsto_atTop.2 fun m => eventually_atTop.2
    ⟨max ((Finset.range (m + 1)).sup N) m, fun i hi =>
      (key m i (le_of_max_le_left hi) (le_of_max_le_right hi)).1⟩
  refine ⟨fun i => a (M i), fun i => ha _, ?_, fun j => ?_⟩
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hM
  · refine eventually_atTop.2 ⟨max ((Finset.range (j + 1)).sup N) j, fun i hi => ?_⟩
    obtain ⟨hjM, hPM⟩ := key j i (le_of_max_le_left hi) (le_of_max_le_right hi)
    exact hN (M i) i (hPM (M i) le_rfl) j hjM

/-! ## The cone density near the vertex -/

/-- The cone density is at most `(4πτ)^{-(k+2)/2} e^{-W} b` where `r ≤ b`. -/
theorem nSplitConeDensity_le {k : ℕ} {ℓ W τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b)
    {p : NSplitConeModel k} (hp : p.2.1 ≤ b) :
    nSplitConeDensity k ℓ W τ p ≤
      (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) * b := by
  have h1 : (Ico 0 ℓ).indicator (1 : ℝ → ℝ) p.1 ≤ 1 := by
    unfold Set.indicator
    split_ifs <;> simp
  have hc : 0 < (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have he : Real.exp (-nSplitConePotential W τ p) ≤ Real.exp (-W) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * τ) := by positivity
    unfold nSplitConePotential
    linarith
  have hm : max p.2.1 0 ≤ b := max_le hp hb
  have hX0 : 0 ≤ (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) *
      Real.exp (-nSplitConePotential W τ p) * max p.2.1 0 := by positivity
  have hX : (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) *
      Real.exp (-nSplitConePotential W τ p) * max p.2.1 0 ≤
      (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) * b :=
    mul_le_mul (mul_le_mul_of_nonneg_left he hc.le) hm (le_max_right _ _) (by positivity)
  unfold nSplitConeDensity
  calc _ ≤ 1 * ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) *
        Real.exp (-nSplitConePotential W τ p) * max p.2.1 0) :=
        mul_le_mul_of_nonneg_right h1 hX0
    _ ≤ _ := by rw [one_mul]; exact hX

/-- The cone measure of a measurable set in `{r ≤ b}` is at most `C b` times its volume. -/
theorem nSplitConeMeasure_le_of_subset {k : ℕ} {ℓ W τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b)
    {A : Set (NSplitConeModel k)} (hA : MeasurableSet A) (hAb : ∀ p ∈ A, p.2.1 ≤ b) :
    nSplitConeMeasure k ℓ W τ A ≤
      ENNReal.ofReal ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) * b) *
        volume A := by
  rw [nSplitConeMeasure, withDensity_apply _ hA]
  calc ∫⁻ p in A, ENNReal.ofReal (nSplitConeDensity k ℓ W τ p) ≤
        ∫⁻ _ in A, ENNReal.ofReal
          ((4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W) * b) :=
        setLIntegral_mono' hA fun p hp =>
          ENNReal.ofReal_le_ofReal (nSplitConeDensity_le hτ hb (hAb p hp))
    _ = _ := setLIntegral_const _ _

/-- Points of the closed ball of radius `R` have `r ≤ max R 0`. -/
theorem nSplitCone_r_le_of_mem_closedBall {k : ℕ} {R : ℝ} {p : NSplitConeModel k}
    (hp : p ∈ Metric.closedBall (0 : NSplitConeModel k) R) : p.2.1 ≤ max R 0 := by
  rw [mem_closedBall_zero_iff] at hp
  have h1 : ‖p.2.1‖ ≤ ‖p.2‖ := norm_fst_le p.2
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  rw [Real.norm_eq_abs] at h1
  exact le_max_of_le_left ((le_abs_self _).trans (h1.trans (h2.trans hp)))

/-- The cone measure is finite on closed balls. -/
theorem nSplitConeMeasure_closedBall_lt_top {k : ℕ} {ℓ W τ : ℝ} (hτ : 0 < τ) (R : ℝ) :
    nSplitConeMeasure k ℓ W τ (Metric.closedBall 0 R) < ⊤ :=
  (nSplitConeMeasure_le_of_subset hτ (le_max_right R 0) Metric.isClosed_closedBall.measurableSet
    fun _ hp => nSplitCone_r_le_of_mem_closedBall hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall 0 R).measure_lt_top)

/-- **The vertex estimate for the cone measure** (density `~ r`): on a closed ball the cone
measure of `{r ≤ b}` is small for small `b`. -/
theorem nSplitConeMeasure_vertex_small {k : ℕ} {ℓ W τ : ℝ} (hτ : 0 < τ) (R : ℝ)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ b : ℝ, 0 < b ∧
      nSplitConeMeasure k ℓ W τ (Metric.closedBall 0 R ∩ {p | p.2.1 ≤ b}) ≤ η := by
  set C := (4 * Real.pi * τ) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-W)
  set V := volume (Metric.closedBall (0 : NSplitConeModel k) R)
  have hV : V ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  have ht : Tendsto (fun b : ℝ => ENNReal.ofReal (C * b) * V) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ => ENNReal.ofReal (C * b)) (𝓝 0)
        (𝓝 (ENNReal.ofReal (C * 0))) :=
      ENNReal.tendsto_ofReal ((continuous_const_mul C).tendsto 0)
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hV)
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), ENNReal.ofReal (C * b) * V < η ∧ b ∈ Ioi 0 :=
    (((tendsto_order.1 ht).2 η hη).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin
  obtain ⟨b, hbη, hb⟩ := hev.exists
  have hmeas : MeasurableSet (Metric.closedBall (0 : NSplitConeModel k) R ∩
      {p | p.2.1 ≤ b}) :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le measurable_snd.fst measurable_const)
  refine ⟨b, hb, ?_⟩
  calc _ ≤ ENNReal.ofReal (C * b) * volume (Metric.closedBall (0 : NSplitConeModel k) R ∩
        {p | p.2.1 ≤ b}) :=
        nSplitConeMeasure_le_of_subset hτ (le_of_lt hb) hmeas fun p hp => hp.2
    _ ≤ ENNReal.ofReal (C * b) * V := by gcongr; exact measure_mono inter_subset_left
    _ ≤ η := hbη.le

/-- A test with values in `[0, 1]`, vanishing off the closed ball of radius `R`, integrates
over `A` to at most the mass of the ball inside `A`. -/
theorem setLIntegral_ofReal_le_measure {α : Type*} [MeasurableSpace α] [PseudoMetricSpace α]
    [OpensMeasurableSpace α] (m : Measure α) {h : α → ℝ} {x₀ : α} {R : ℝ}
    (hsupp : ∀ p, p ∉ Metric.closedBall x₀ R → h p = 0) (h1 : ∀ p, h p ≤ 1) (A : Set α) :
    ∫⁻ p in A, ENNReal.ofReal (h p) ∂m ≤ m (Metric.closedBall x₀ R ∩ A) := by
  calc ∫⁻ p in A, ENNReal.ofReal (h p) ∂m ≤
        ∫⁻ p in A, (Metric.closedBall x₀ R).indicator 1 p ∂m := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ Metric.closedBall x₀ R
        · rw [indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (h1 p)
        · rw [indicator_of_notMem hp, hsupp p hp, ENNReal.ofReal_zero]
    _ = m (Metric.closedBall x₀ R ∩ A) := by
        rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]

/-! ## The truncated sector domains -/

/-- The truncated sector domain `{θ ∈ [0, ℓ), r > a} ∩ Φ⁻¹ (S.domain i)`. -/
def nSectorTrunc {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimitGen n k 1 X y t)
    (γ : ℝ → S.Link) (ℓ a : ℝ) (i : ℕ) : Set (NSplitConeModel k) :=
  (({p | 0 < p.2.1} ∩ nConeSectorMap S γ ⁻¹' S.domain i) ∩ {p | p.1 ∈ Ico 0 ℓ}) ∩
    {p | a < p.2.1}

/-- The row conjugate measure read on the truncated sector domain through `S.chart i ∘ Φ`. -/
def nSectorRowMeasure {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimitGen n k 1 X y t)
    (γ : ℝ → S.Link) (ℓ a : ℝ) (i : ℕ) : Measure (NSplitConeModel k) :=
  Measure.map Subtype.val
    ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
      (X (S.subsequence i)).kernel (X (S.subsequence i)).time
      (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
        ((nSectorTrunc S γ ℓ a i).domRestrict (S.chart i ∘ nConeSectorMap S γ)))

section Trunc
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimitGen n k 1 X y t)
  {ℓ : ℝ} {γ : ℝ → S.Link}

/-- The cone sector map is continuous off the vertex. -/
theorem nConeSectorMap_continuousOn (hγ : IsArcLengthCircle S.linkMetric ℓ γ) :
    ContinuousOn (nConeSectorMap S γ) {p : NSplitConeModel k | 0 < p.2.1} := by
  have hin : Continuous fun p : NSplitConeModel k => (γ p.1, p.2.1, p.2.2) :=
    (hγ.smooth.continuous.comp continuous_fst).prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd)
  exact S.cone_continuousOn.comp hin.continuousOn fun p hp => hp

/-- The cone sector map is injective on the fundamental sector. -/
theorem nConeSectorMap_injOn (hγ : IsArcLengthCircle S.linkMetric ℓ γ) :
    InjOn (nConeSectorMap S γ) ({p : NSplitConeModel k | 0 < p.2.1} ∩ {p | p.1 ∈ Ico 0 ℓ}) := by
  intro p hp q hq hpq
  have h := S.cone_injOn (show (γ p.1, p.2.1, p.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1}
    from hp.1) (show (γ q.1, q.2.1, q.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1} from hq.1) hpq
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hγ.injOn hp.2 hq.2 h.1) (Prod.ext h.2.1 h.2.2)

theorem nSectorTrunc_sub {a : ℝ} {i : ℕ} {p : NSplitConeModel k}
    (hp : p ∈ nSectorTrunc S γ ℓ a i) :
    p ∈ {p : NSplitConeModel k | 0 < p.2.1} ∩ {p | p.1 ∈ Ico 0 ℓ} :=
  ⟨hp.1.1.1, hp.1.2⟩

/-- The truncated sector domains are measurable. -/
theorem nSectorTrunc_measurableSet (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (a : ℝ)
    (i : ℕ) : MeasurableSet (nSectorTrunc S γ ℓ a i) := by
  have hU : IsOpen {p : NSplitConeModel k | 0 < p.2.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have ho := (nConeSectorMap_continuousOn S hγ).isOpen_inter_preimage hU (S.domain_open i)
  exact (ho.measurableSet.inter (measurable_fst measurableSet_Ico)).inter
    (measurableSet_lt measurable_const measurable_snd.fst)

/-- **`S.chart i ∘ Φ` is a measurable embedding of each truncated sector domain**
(Lusin–Souslin). -/
theorem nSectorTrunc_measurableEmbedding (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (a : ℝ)
    (i : ℕ) : MeasurableEmbedding
      ((nSectorTrunc S γ ℓ a i).domRestrict (S.chart i ∘ nConeSectorMap S γ)) := by
  let : MeasurableSpace S.Limit := borel S.Limit
  have : BorelSpace S.Limit := ⟨rfl⟩
  set T := nSectorTrunc S γ ℓ a i with hTdef
  have hTm : MeasurableSet T := nSectorTrunc_measurableSet S hγ a i
  have hΦc := nConeSectorMap_continuousOn S hγ
  have hΦi := nConeSectorMap_injOn S hγ (ℓ := ℓ)
  have hTsec : T ⊆ {p : NSplitConeModel k | 0 < p.2.1} ∩ {p | p.1 ∈ Ico 0 ℓ} :=
    fun p hp => nSectorTrunc_sub S hp
  have hTpos : T ⊆ {p : NSplitConeModel k | 0 < p.2.1} := fun p hp => (hTsec hp).1
  let g : T → S.domain i := fun p => ⟨nConeSectorMap S γ p, p.2.1.1.2⟩
  have hg : MeasurableEmbedding g := by
    refine ⟨fun p q hpq => Subtype.ext (hΦi (hTsec p.2) (hTsec q.2)
      (congrArg Subtype.val hpq)), ?_, fun s hs => ?_⟩
    · exact Continuous.measurable ((hΦc.mono hTpos).domRestrict.subtype_mk _)
    · have hs' : MeasurableSet (Subtype.val '' s : Set (NSplitConeModel k)) :=
        hTm.subtype_image hs
      have hL : MeasurableSet (nConeSectorMap S γ '' (Subtype.val '' s)) :=
        hs'.image_of_continuousOn_injOn
          (hΦc.mono ((image_subset_range _ _).trans (by simpa using hTpos)))
          (hΦi.mono ((image_subset_range _ _).trans (by simpa using hTsec)))
      have he : g '' s = Subtype.val ⁻¹' (nConeSectorMap S γ '' (Subtype.val '' s)) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
          exact ⟨p, hp, Subtype.ext hx⟩
      rw [he]
      exact measurable_subtype_coe hL
  exact (S.chart_embedding i).comp hg

/-- The truncated row measure as an image measure. -/
theorem nSectorRowMeasure_apply (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (a : ℝ) (i : ℕ)
    {s : Set (NSplitConeModel k)} (hs : MeasurableSet s) :
    nSectorRowMeasure S γ ℓ a i s =
      conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
        (X (S.subsequence i)).kernel (X (S.subsequence i)).time
        (X (S.subsequence i)).data.basepoint (t (S.subsequence i))
        ((S.chart i ∘ nConeSectorMap S γ) '' (s ∩ nSectorTrunc S γ ℓ a i)) := by
  rw [nSectorRowMeasure, Measure.map_apply measurable_subtype_coe hs,
    (nSectorTrunc_measurableEmbedding S hγ a i).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, ⟨hp, p.2⟩, rfl⟩
  · rintro ⟨p, ⟨hps, hpT⟩, rfl⟩
    exact ⟨⟨p, hpT⟩, hps, rfl⟩

/-- **Restriction of truncations**: for `a ≤ b` the truncation at `b` is the truncation at `a`
restricted to `{r > b}`. -/
theorem nSectorRowMeasure_restrict (hγ : IsArcLengthCircle S.linkMetric ℓ γ) {a b : ℝ}
    (hab : a ≤ b) (i : ℕ) :
    nSectorRowMeasure S γ ℓ b i =
      (nSectorRowMeasure S γ ℓ a i).restrict {p | b < p.2.1} := by
  have hB : MeasurableSet {p : NSplitConeModel k | b < p.2.1} :=
    measurableSet_lt measurable_const measurable_snd.fst
  ext s hs
  rw [Measure.restrict_apply hs, nSectorRowMeasure_apply S hγ b i hs,
    nSectorRowMeasure_apply S hγ a i (hs.inter hB)]
  congr 2
  ext p
  simp only [nSectorTrunc, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hps, hpA, hpb⟩
    exact ⟨⟨hps, hpb⟩, hpA, lt_of_le_of_lt hab hpb⟩
  · rintro ⟨⟨hps, hpb⟩, hpA, -⟩
    exact ⟨hps, hpA, hpb⟩

end Trunc

/-! ## The children -/

/-- **Child (the tests on a fixed truncation), dimension `n`.** Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, and the `𝔽`-convergence at line 7316.

For every fixed truncation radius `b > 0`, the row measures read on
`sector ∩ {r > b} ∩ Φ⁻¹ (S.domain i)` converge on tests to the cone measure on `{r > b}`.

Why true: on `{r ≥ b}` the cone sector map is a homeomorphism of the open sector
`(0, ℓ) × (b, ∞) × ℝ^{n-2}` onto an open subset of `S.Limit` with compact pieces mapped to
compact sets, and by the measure identity (the hypothesis) the limit Gaussian measure there is
the pushforward of `nSplitConeMeasure`. A test `h · 1_{r > b}` splits into a continuous
compactly supported part inside the open sector, handled by `S.tests` (its support is
eventually inside `S.domain i`, and `{r > b} ∩ Φ⁻¹(S.domain i)` then contains it), and a
remainder supported near the `θ`-cut and near `r = b`. Those sets are null for the cone
measure; their images lie in compact subsets of `S.Limit`, so their row masses are bounded
in the limit by `S.tests` applied to Urysohn majorants of small limit mass (a majorant of
positive limit mass also gives eventual finiteness of the lintegrals). -/
def NConeSectorFixedTruncationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    (letI : MeasurableSpace S.Limit := borel S.Limit
    ∀ f : S.Limit → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
        ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))) →
    ∀ b : ℝ, 0 < b →
    ∀ h : CompactlySupportedContinuousMap (NSplitConeModel (n - 2)) ℝ, 0 ≤ h →
      (∀ p, h p ≤ 1) →
      Tendsto (fun i => ∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ b i) atTop
        (𝓝 (∫⁻ p in {p | b < p.2.1}, ENNReal.ofReal (h p)
          ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age))

/-- **Child (row masses near the vertex), dimension `n`.** Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777 (the cone density `~ r`), as used at line 7316.

For every radius `R` and `η > 0` there is `b > 0` such that, for every truncation radius
`a > 0`, the truncated row masses of `{r ≤ b}` in the ball of radius `R` are eventually at
most `η`.

Why true: for `a ≤ b` the set `{a < r ≤ b, θ ∈ [0, ℓ), ‖p‖ ≤ R}` maps under `Φ` into the
compact set `K = Φ ([a, b] × range γ × closedBall 0 R)` of `S.Limit` (for `a > b` the set is
empty). By `S.tests` with an Urysohn majorant `φ ≥ 1_K`, `0 ≤ φ ≤ 1`, supported in
`Φ ({a/2 < r < 2b, ‖u‖ < R + 1})`, the row masses are eventually at most `∫ φ dν∞ + η / 2`,
and by the measure identity and the density `~ r` this limit mass is `≤ C(R) b²`,
independently of `a`; choose `b` with `C(R) b² ≤ η / 2`. -/
def NConeSectorRowVertexStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    (letI : MeasurableSpace S.Limit := borel S.Limit
    ∀ f : S.Limit → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
        ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))) →
    ∀ (R : ℝ) (η : ℝ≥0∞), 0 < η → ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a →
      ∀ᶠ i in atTop,
        nSectorRowMeasure S γ ℓ a i (Metric.closedBall 0 R ∩ {p | p.2.1 ≤ b}) ≤ η

/-! ## The glue -/

/-- **The truncated sector tests, dimension `n`** (Bamler III, `Thm_limit_from_almost_cone`,
lines 5742–5777, as used at line 7316): the frozen `NConeSectorTruncationStatementGen E n`,
over the fixed-truncation tests and the row vertex estimate.

The proof chooses the radii `ε i → 0` diagonally, takes `domain i = nSectorTrunc … (ε i) i`,
proves the measurable embedding (Lusin–Souslin), splits each test integral at the radius
`b` adapted to the test's support and accuracy, and bounds the vertex parts of the rows (by the
diagonal choice) and of the cone measure (by the density `~ r`). -/
theorem nConeSectorTruncationGen_of_children (n : ℕ)
    (hA : NConeSectorFixedTruncationStatementGen.{u} E n)
    (hB : NConeSectorRowVertexStatementGen.{u} E n) :
    NConeSectorTruncationStatementGen.{u} E n := by
  intro hn X y t S ℓ γ hγ hMeas
  set ν := nSplitConeMeasure (n - 2) ℓ S.entropy S.age with hνdef
  have hmB : ∀ b : ℝ, MeasurableSet {p : NSplitConeModel (n - 2) | b < p.2.1} := fun b =>
    measurableSet_lt measurable_const measurable_snd.fst
  have hcompl : ∀ b : ℝ, {p : NSplitConeModel (n - 2) | b < p.2.1}ᶜ = {p | p.2.1 ≤ b} :=
    fun b => by ext p; simp
  -- the radii adapted to the support radius `j` and the accuracy `j⁻¹`
  have hbj : ∀ j : ℕ, ∃ b : ℝ, 0 < b ∧
      ν (Metric.closedBall 0 (j : ℝ) ∩ {p | p.2.1 ≤ b}) ≤ (j : ℝ≥0∞)⁻¹ ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        nSectorRowMeasure S γ ℓ a i (Metric.closedBall 0 (j : ℝ) ∩ {p | p.2.1 ≤ b}) ≤
          (j : ℝ≥0∞)⁻¹ := by
    intro j
    have hj : (0 : ℝ≥0∞) < (j : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j)
    obtain ⟨b1, hb1, h1⟩ := nSplitConeMeasure_vertex_small (k := n - 2) (ℓ := ℓ)
      (W := S.entropy) S.age_pos (j : ℝ) hj
    obtain ⟨b2, hb2, h2⟩ := hB hn X y t S ℓ γ hγ hMeas (j : ℝ) _ hj
    have hmono : ∀ b' : ℝ, min b1 b2 ≤ b' →
        Metric.closedBall (0 : NSplitConeModel (n - 2)) (j : ℝ) ∩ {p | p.2.1 ≤ min b1 b2} ⊆
          Metric.closedBall 0 (j : ℝ) ∩ {p | p.2.1 ≤ b'} :=
      fun b' hb' p hp => ⟨hp.1, le_trans hp.2 hb'⟩
    refine ⟨min b1 b2, lt_min hb1 hb2, ?_, fun a ha => (h2 a ha).mono fun i hi => ?_⟩
    · exact (measure_mono (hmono b1 (min_le_left _ _))).trans h1
    · exact (measure_mono (hmono b2 (min_le_right _ _))).trans hi
  choose b hb0 hbν hbρ using hbj
  -- the diagonal choice of truncation radii
  obtain ⟨ε, -, hεlim, hεQ⟩ := exists_diagonal_seq (Q := fun j a i =>
    nSectorRowMeasure S γ ℓ a i (Metric.closedBall 0 (j : ℝ) ∩ {p | p.2.1 ≤ b j}) ≤
      (j : ℝ≥0∞)⁻¹) fun j a ha => hbρ j a ha
  refine ⟨fun i => nSectorTrunc S γ ℓ (ε i) i, fun i => inter_subset_left,
    fun i => nSectorTrunc_measurableEmbedding S hγ (ε i) i, ?_⟩
  intro h h0 h1
  change Tendsto (fun i => ∫ p, h p ∂nSectorRowMeasure S γ ℓ (ε i) i) atTop (𝓝 (∫ p, h p ∂ν))
  have hpos : ∀ p, 0 ≤ h p := fun p => by
    simpa using CompactlySupportedContinuousMap.le_def.1 h0 p
  have hconv : ∀ m : Measure (NSplitConeModel (n - 2)),
      ∫ p, h p ∂m = (∫⁻ p, ENNReal.ofReal (h p) ∂m).toReal := fun m =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) h.continuous.aestronglyMeasurable
  simp_rw [hconv]
  obtain ⟨R0, hR0⟩ := h.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ R : ℝ, R0 ≤ R → ∀ p, p ∉ Metric.closedBall 0 R → h p = 0 :=
    fun R hR p hp => image_eq_zero_of_notMem_tsupport fun hp' =>
      hp (Metric.closedBall_subset_closedBall hR (hR0 hp'))
  set L := ∫⁻ p, ENNReal.ofReal (h p) ∂ν with hLdef
  have hL : L ≠ ⊤ := by
    have hball := nSplitConeMeasure_closedBall_lt_top (k := n - 2) (ℓ := ℓ) (W := S.entropy)
      S.age_pos R0
    refine ne_top_of_le_ne_top hball.ne ?_
    have := setLIntegral_ofReal_le_measure ν (hsupp R0 le_rfl) h1 univ
    rwa [Measure.restrict_univ, inter_univ] at this
  refine (ENNReal.tendsto_toReal hL).comp ?_
  rw [ENNReal.tendsto_nhds hL]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨j1, hj1⟩ := ENNReal.exists_inv_nat_lt hη2.ne'
  obtain ⟨j2, hj2⟩ := exists_nat_ge R0
  set j := max j1 j2
  have hjη : (j : ℝ≥0∞)⁻¹ ≤ η / 2 :=
    (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (le_max_left _ _))).trans hj1.le
  have hsj := hsupp (j : ℝ) (hj2.trans (Nat.cast_le.2 (le_max_right _ _)))
  set B := b j
  -- the cone measure near the vertex
  have hLsplit := lintegral_add_compl (fun p => ENNReal.ofReal (h p)) (μ := ν) (hmB B)
  have hνsmall : ∫⁻ p in {p | B < p.2.1}ᶜ, ENNReal.ofReal (h p) ∂ν ≤ η / 2 := by
    refine (setLIntegral_ofReal_le_measure ν hsj h1 _).trans ?_
    rw [hcompl]
    exact (hbν j).trans hjη
  -- the fixed truncation at `B`
  set LB := ∫⁻ p in {p | B < p.2.1}, ENNReal.ofReal (h p) ∂ν
  have hLB : LB ≠ ⊤ := ne_top_of_le_ne_top hL (setLIntegral_le_lintegral _ _)
  have hAB := hA hn X y t S ℓ γ hγ hMeas B (hb0 j) h h0 h1
  have hA' := (ENNReal.tendsto_nhds hLB).1 hAB (η / 2) hη2
  filter_upwards [hA', hεQ j, hεlim.eventually (eventually_le_nhds (hb0 j))]
    with i hiA hiQ hiε
  have hsplit : ∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ (ε i) i =
      ∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ B i +
        ∫⁻ p in {p | B < p.2.1}ᶜ, ENNReal.ofReal (h p)
          ∂nSectorRowMeasure S γ ℓ (ε i) i := by
    rw [nSectorRowMeasure_restrict S hγ hiε i]
    exact (lintegral_add_compl _ (hmB B)).symm
  have hrow : ∫⁻ p in {p | B < p.2.1}ᶜ, ENNReal.ofReal (h p)
      ∂nSectorRowMeasure S γ ℓ (ε i) i ≤ η / 2 := by
    refine (setLIntegral_ofReal_le_measure _ hsj h1 _).trans ?_
    rw [hcompl]
    exact hiQ.trans hjη
  rw [hsplit]
  constructor
  · rw [tsub_le_iff_right]
    calc L = LB + ∫⁻ p in {p | B < p.2.1}ᶜ, ENNReal.ofReal (h p) ∂ν := hLsplit.symm
      _ ≤ (∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ B i + η / 2) + η / 2 :=
          add_le_add (tsub_le_iff_right.1 hiA.1) hνsmall
      _ = ∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ B i + η := by
          rw [add_assoc, ENNReal.add_halves]
      _ ≤ _ := by gcongr; exact le_self_add
  · calc _ ≤ (LB + η / 2) + η / 2 := add_le_add hiA.2 hrow
      _ = LB + η := by rw [add_assoc, ENNReal.add_halves]
      _ ≤ L + η := by gcongr; exact setLIntegral_le_lintegral _ _

/-- **The sector tests, dimension `n`**, over the measure transfer, the fixed-truncation tests
and the row vertex estimate. -/
theorem nConeSectorTestsGen_of_truncation_children (n : ℕ)
    (hMeas : NConeSectorMeasureStatementGen.{u} E n)
    (hA : NConeSectorFixedTruncationStatementGen.{u} E n)
    (hB : NConeSectorRowVertexStatementGen.{u} E n) :
    NConeSectorTestsStatementGen.{u} E n :=
  nConeSectorTestsGen_of_children n hMeas (nConeSectorTruncationGen_of_children n hA hB)

end RicciFlow.Bamler.Structure
