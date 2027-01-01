/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevTimewiseKernelConvergenceProof
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence

/-! # (TW-b-M) and (TW-b-W) (job J687)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(line 7200, "the convergence … is time-wise at time `t*`"); Bamler II (arXiv 2008.09298v2)
Claim 9.23.1 (`Cl_CHF_W1_conv`).

* (TW-b-M) `weakBckwdsDevTimewiseRowMapMeasurable` (proved): eventually the row map is the
  correspondence isometry after `w ↦ slabPointAt w`, which is continuous because the slice
  distance of `g(Tₖ + s)` induces the manifold topology (`RiemannianSlice`, definitionally) and
  the slab slice is the full-support subtype; hence it is Borel measurable.
* (TW-b-W) `weakBckwdsDevTimewiseKernelW1` (proved), glued
  (`weakBckwdsDevTimewiseKernelW1_of_bridge`) from
  - (W-i) `limitRowSlabKernelBridge` (proved, `LimitRowSlabKernelBridgeStatement`): the slab-pair
    kernel of a limit row is the translated row kernel read in the slab slice
    (`ofConjugateHeatFlowSupport_map_kernel`, `metricFlowOfRicciFlowOn_kernel`,
    `conjugateKernelMeasure_rescaled` at scale `1`, full support before the pole);
  - (W-ii) `weakBckwdsDevTimewiseSlabKernelW1` (proved): the slab-level `W₁` estimate, the proof
    of Claim 9.23.1 (`ConvergesWithinOnCompacts.eventually_wassersteinOnePrimal_le_of_onCompacts`)
    run directly on the time-wise convergence at `{s}` and the point convergence
    `CentredLimitPointsConverge`, with first moments from the `H`-concentration of the limit.
* (TW-b) `weakBckwdsDevTimewiseKernelConvergence` (proved): J672's
  `weakBckwdsDevTimewiseKernelConvergence_of_measurable_w1` with both children.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
any spine box, `d_s|ℛ = d_g` or time-shift invariance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology BoundedContinuousFunction
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The slab-slice reading is continuous -/

/-- A row point read in the slab slice of the slab pair at a slab time `τ < 0`
(`LimitRow.slabPointAt`). -/
def LimitRow.slabSliceRead [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (hτ : (τ : ℝ) < 0) (w : Z.M) : Z.slabPair.flow.Slice τ :=
  (Z.slabPointAt τ hτ w).point

/-- The reading of a row in its slab slice at `τ < 0` (the full-support subtype of the
Riemannian slice of `g(T + τ)`) is continuous for the manifold topology. -/
theorem LimitRow.continuous_slabSliceRead [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times) (hτ : (τ : ℝ) < 0) :
    Continuous (Z.slabSliceRead τ hτ) := by
  have hid : Continuous fun w : Z.M => (w : Z.slabFlow.Slice ⟨τ, τ.2⟩) := continuous_id
  exact ((ofConjugateHeatFlowSupportSliceIsometry Z.slabConjugate ⟨τ, τ.2⟩
    (Z.slabConjugate_support_eq_univ_of_lt ⟨τ, τ.2⟩ hτ) :
      Z.slabPair.flow.Slice τ ≃ᵢ Z.slabFlow.Slice ⟨τ, τ.2⟩)).symm.continuous.comp hid

/-- At an embedded time `s < 0` of row `j`, the row map is the correspondence embedding after
the slab-slice reading. -/
theorem limitRowTimewiseMap_eq_comp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) {s : ℝ} (hs : s ∈ Iic (0 : ℝ)) (z₀ : C.Space ⟨s, hs⟩) {j : ℕ}
    (hj : s ∈ C.times (some j)) (hs0 : s < 0) :
    limitRowTimewiseMap C s hs z₀ j = C.embedding (some j) ⟨s, hj⟩ ∘
      (Z (φ j)).slabSliceRead ⟨s, C.subset_domain (some j) hj⟩ hs0 :=
  funext (limitRowTimewiseMap_of_mem C hs z₀ hj hs0)

/-- At an embedded time `s < 0` of row `j`, the row map is measurable. -/
theorem limitRowTimewiseMap_measurable_of_mem [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) {s : ℝ} (hs : s ∈ Iic (0 : ℝ)) (z₀ : C.Space ⟨s, hs⟩) {j : ℕ}
    (hj : s ∈ C.times (some j)) (hs0 : s < 0) :
    Measurable (limitRowTimewiseMap C s hs z₀ j) := by
  rw [limitRowTimewiseMap_eq_comp C hs z₀ hj hs0]
  exact ((C.isometry_embedding (some j) _).continuous.comp
    (LimitRow.continuous_slabSliceRead _ _ hs0)).measurable

/-! ## (TW-b-M) proved -/

/-- **(TW-b-M) proved: eventually the row maps are measurable.** -/
theorem weakBckwdsDevTimewiseRowMapMeasurable :
    WeakBckwdsDevTimewiseRowMapMeasurableStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone z₀
  have hIcc : Icc (s : ℝ) s ⊆ ((none : Option ℕ).map κ).elim (Iic (0 : ℝ))
      (fun k => Icc (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ k)).shiftStart 0) := by
    intro x hx
    change x ∈ Iic (0 : ℝ)
    exact mem_Iic.2 (by linarith [hx.2, hqt.2])
  have hs0 : (s : ℝ) < 0 := by linarith [hqt.2]
  filter_upwards [(htw s s hIcc).2.1] with k hk
  exact limitRowTimewiseMap_measurable_of_mem Cr _ z₀
    (hk.2 ⟨mem_singleton _, le_rfl, le_rfl⟩).1 hs0

/-! ## (TW-b-W): children -/

variable (E) in
/-- **Child (W-i): the kernel bridge of a limit row.** For slab times `τ ≤ σ` with `τ < 0` and a
point `x` of the slab slice at `σ`, the translated row kernel `ν_{x, T + σ; T + τ}`, read in the
slab slice at `τ` (`w ↦ slabPointAt τ w`), is the slab-pair kernel from `x`.

*Proof.* `ofConjugateHeatFlowSupport_map_kernel`: the `Subtype.val` image of the slab-pair
kernel is the `slabFlow` kernel, which is `conjugateKernelMeasure (shiftMetric) (shiftKernel) σ x τ`
(`metricFlowOfRicciFlowOn_kernel`), equal to `conjugateKernelMeasure g K (T + σ) x (T + τ)` by
`conjugateKernelMeasure_rescaled` at `c = 1`, `t₀ = T`. At `τ < 0` the support is everything
(`LimitRow.slabConjugate_support_eq_univ_of_lt`), so `Subtype.val` is the measurable equivalence
`ofConjugateHeatFlowSupportSliceIsometry`, whose inverse is the reading. Proved below. -/
def LimitRowSlabKernelBridgeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (τ σ : Z.slabPair.times)
    (hτσ : τ ≤ σ) (hτ : (τ : ℝ) < 0) (x : Z.slabPair.flow.Slice σ),
    Measure.map (Z.slabSliceRead τ hτ)
        (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + σ) (Subtype.val x) (Z.T + τ)) =
      Z.slabPair.flow.kernel τ σ hτσ x

/-! ## (W-i) proved -/

/-- **(W-i) proved: the kernel bridge of a limit row.** -/
theorem limitRowSlabKernelBridge : LimitRowSlabKernelBridgeStatement.{u} E := by
  intro _ Y Z τ σ hτσ hτ x
  let e : Z.slabPair.flow.Slice τ ≃ᵢ Z.slabFlow.Slice ⟨τ, τ.2⟩ :=
    ofConjugateHeatFlowSupportSliceIsometry Z.slabConjugate ⟨τ, τ.2⟩
      (Z.slabConjugate_support_eq_univ_of_lt ⟨τ, τ.2⟩ hτ)
  have hval : Measure.map e (Z.slabPair.flow.kernel τ σ hτσ x) =
      Z.slabFlow.kernel ⟨τ, τ.2⟩ ⟨σ, σ.2⟩ hτσ (Subtype.val x) :=
    ofConjugateHeatFlowSupport_map_kernel Z.slabConjugate ⟨τ, τ.2⟩ ⟨σ, σ.2⟩ hτσ x
  have hslab : Z.slabFlow.kernel ⟨τ, τ.2⟩ ⟨σ, σ.2⟩ hτσ (Subtype.val x) =
      conjugateKernelMeasure Z.shiftMetric Z.shiftKernel σ (Subtype.val x) τ :=
    metricFlowOfRicciFlowOn_kernel ordConnected_Icc Z.shift_isRicciFlowOn
      Z.shift_isEvolvingHeatKernelOn hτσ _
  have hres := conjugateKernelMeasure_rescaled Z.S.base.metric Z.K one_pos Z.T (Z.T + σ)
    (Z.T + τ) (Subtype.val x)
  rw [show (1 : ℝ) * (Z.T + σ - Z.T) = σ by ring,
    show (1 : ℝ) * (Z.T + τ - Z.T) = τ by ring] at hres
  rw [← hres]
  calc Measure.map (Z.slabSliceRead τ hτ)
        (conjugateKernelMeasure Z.shiftMetric Z.shiftKernel σ (Subtype.val x) τ)
      = Measure.map e.symm (Measure.map e (Z.slabPair.flow.kernel τ σ hτσ x)) := by
        rw [hval, hslab]
        rfl
    _ = Z.slabPair.flow.kernel τ σ hτσ x := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
          IsometryEquiv.symm_comp_self, Measure.map_id]

variable (E) in
/-- **Child (W-ii): the slab-level `W₁` estimate (Claim 9.23.1).** Eventually `s` is an embedded
time of row `κ k`, the slab point over `qₖ` at `tₖ - Tₖ` lies after `s`, and the embedded slab
kernel from it at `s` is `W₁`-close to the embedded limit kernel from `qlim`. Proved below. -/
def WeakBckwdsDevTimewiseSlabKernelW1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
    ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl (o.map κ))
      (Cr.reindex (Option.map κ)) {(s : ℝ)} →
  ∀ (hnone : (s : ℝ) ∈ Cr.times none),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∃ (hsk : (s : ℝ) ∈ Cr.times (some (κ k)))
        (σ : (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ k))).slabPair.times)
        (hsσ : (⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ :
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ k))).slabPair.times) ≤ σ)
        (x : (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ k))).slabPair.flow.Slice σ),
        (σ : ℝ) = t (L.subsequence (ξ (κ₀ (κ k)))) -
          (X (L.subsequence (ξ (κ₀ (κ k))))).time ∧
        Subtype.val x = q k ∧
        wassersteinOnePrimal
          (((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ k))).slabPair.flow.kernelProbability
              ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ σ hsσ x).map
            (Cr.embedding (some (κ k)) ⟨(s : ℝ), hsk⟩))
          ((Rl.flow.kernelProbability s qlim.time hs qlim.point).map
            (Cr.embedding none ⟨(s : ℝ), hnone⟩)) < ENNReal.ofReal ε

/-! ## (W-ii) proved -/

/-- **(W-ii) proved**: the proof of Claim 9.23.1 run on the time-wise convergence at `{s}`. -/
theorem weakBckwdsDevTimewiseSlabKernelW1 :
    WeakBckwdsDevTimewiseSlabKernelW1Statement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone δ hδ
  obtain ⟨xs, hxs, hpt⟩ := hconv
  obtain ⟨-, hμ⟩ := (Correspondence.pointConvergesWithin_iff _ _ _ _).mp hpt
  have hH : Rl.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hRt : Rl.times = Iic (0 : ℝ) := hlim.2.1
  have hsb : Icc (s : ℝ) (((s : ℝ) + qlim.time) / 2) ⊆ Rl.times ∩ Iio (qlim.time : ℝ) := by
    intro r hr
    refine ⟨?_, mem_Iio.2 (by linarith [hr.2])⟩
    rw [hRt]
    exact mem_Iic.2 (by linarith [hr.2, hqt.2])
  have hW := htw.eventually_wassersteinOnePrimal_le_of_onCompacts ordConnected_Iic
    (by intro o; exact inter_subset_left)
    (by intro o r hr r' hr' hrr'; exact ⟨hr, hrr'.trans_lt hr'.2⟩) hμ
    (mem_singleton _) (mem_inter s.2 hslt)
    (by linarith : (s : ℝ) < ((s : ℝ) + qlim.time) / 2) hsb (by
      intro r hr _ _
      have hr2 : r < (qlim.time : ℝ) := hr.2
      obtain ⟨y0⟩ := (Rl.flow.kernelProbability ⟨r, hr.1⟩ qlim.time hr2.le qlim.point).nonempty
      exact ⟨y0, Rl.flow.wassersteinOnePrimal_kernel_dirac_ne_top hH ⟨r, hr.1⟩ qlim.time hr2.le
        qlim.point y0⟩)
  have hδ2 : (0 : ℝ≥0∞) < ENNReal.ofReal δ / 2 :=
    ENNReal.half_pos (ENNReal.ofReal_pos.2 hδ).ne'
  filter_upwards [hW.1, hW.2 _ hδ2] with k hk hWk
  refine ⟨hk.2.1, (xs k).time,
    Subtype.coe_le_coe.1 (show (s : ℝ) < ((xs k).time : ℝ) from hk.1.2).le,
    (xs k).point, (hxs k).1, (hxs k).2, ?_⟩
  exact (hWk hk.1 hk.2).trans_lt (ENNReal.half_lt_self (ENNReal.ofReal_pos.2 hδ).ne'
    ENNReal.ofReal_ne_top)

/-! ## (TW-b-W): glue -/

/-- **(TW-b-W) over (W-i)**, (W-ii) being proved. -/
theorem weakBckwdsDevTimewiseKernelW1_of_bridge
    (hBr : LimitRowSlabKernelBridgeStatement.{u} E) :
    WeakBckwdsDevTimewiseKernelW1Statement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone z₀ δ hδ
  have hs0 : (s : ℝ) < 0 := by linarith [hqt.2]
  filter_upwards [weakBckwdsDevTimewiseSlabKernelW1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
      ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt httend hconv s hs hslt hs132 htw hnone δ hδ]
    with k hk
  obtain ⟨hsk, σ, hsσ, x, hσ, hx, hWk⟩ := hk
  intro hPk
  have hbr := hBr Y (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k)))
    ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ σ hsσ hs0 x
  have h1 : (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).T + (σ : ℝ) =
      t (L.subsequence (ξ (κ₀ (κ k)))) := by
    rw [hσ]
    change (X (L.subsequence (ξ (κ₀ (κ k))))).time + _ = _
    ring
  rw [h1, hx] at hbr
  refine lt_of_eq_of_lt (congrArg (fun P => wassersteinOnePrimal P _) ?_) hWk
  apply Subtype.ext
  refine (congrArg (fun f => Measure.map f _)
    (limitRowTimewiseMap_eq_comp Cr (Cr.subset_ambient none hnone) z₀ hsk hs0)).trans ?_
  refine (Measure.map_map (Cr.isometry_embedding (some (κ k)) _).continuous.measurable
    (LimitRow.continuous_slabSliceRead _ _ hs0).measurable).symm.trans ?_
  exact congrArg (Measure.map _) hbr

/-- **(TW-b-W) proved.** -/
theorem weakBckwdsDevTimewiseKernelW1 : WeakBckwdsDevTimewiseKernelW1Statement.{u} E :=
  weakBckwdsDevTimewiseKernelW1_of_bridge limitRowSlabKernelBridge

/-- **(TW-b) proved**: (TW-b-P), (TW-b-M), (W-i) and (W-ii) are proved. -/
theorem weakBckwdsDevTimewiseKernelConvergence :
    WeakBckwdsDevTimewiseKernelConvergenceStatement.{u} E :=
  weakBckwdsDevTimewiseKernelConvergence_of_measurable_w1 weakBckwdsDevTimewiseRowMapMeasurable
    weakBckwdsDevTimewiseKernelW1

end RicciFlow.Bamler.Structure
