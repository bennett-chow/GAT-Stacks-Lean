/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationTimewiseConvergenceProof
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound

/-! # (TW-c): tests converge against the pole measures (job J681)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(line 7200, "the convergence … is time-wise at time `t*`"); Bamler II (arXiv 2008.09298v2)
Definition 6.1 (time-wise convergence).

(TW-c) `WeakBckwdsDevTimewisePoleConvergenceStatement` (J665) is proved here over two generic
children about a single limit row:
* (TW-c-M) `LimitRowSlabSliceMeasurableStatement`: the slab-slice reading `LimitRow.slabSliceAt`
  of the row manifold at a slab time `τ < 0` is measurable;
* (TW-c-Br) `LimitRowSlabPoleBridgeStatement`: reading the pole kernel measure
  `ν_{p, T; T + τ}` of a limit row in the slab slice at `τ < 0` (`LimitRow.slabPointAt`) gives the
  distinguished probability of the slab pair at `τ` (the conjugate bridge).

Proved glue `weakBckwdsDevTimewisePoleConvergence_of_children`: eventually `s` is an embedded
time of row `κ k` (time-wise hypothesis at `{s}`), so the row map is the correspondence
embedding after the slab point, and by (TW-c-Br) the test integral against the pole measure is
the test integral of the embedded slab probability at `s`. At the retained time `s` the primal
`W₁` distance of the embedded probabilities is at most the within-distance of the restricted
correspondence (`wassersteinOnePrimal_le_fDistanceWithin_of_retained`), which tends to zero by
the time-wise hypothesis; the easy half of Kantorovich–Rubinstein
(`abs_integral_comp_sub_le_mul_wassersteinOnePrimal`) concludes. The Kantorovich–Rubinstein step
is used inline (J672's shared (KR) was not yet committed).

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

/-! ## The slab-slice reading -/

/-- A row point read in the slab slice of the slab pair at a slab time `τ < 0`
(`LimitRow.slabPointAt`). -/
def LimitRow.slabSliceAt [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (hτ : (τ : ℝ) < 0) (w : Z.M) : Z.slabPair.flow.Slice τ :=
  (Z.slabPointAt τ hτ w).point

/-! ## The child -/

variable (E) in
/-- **Child (TW-c-M): the slab-slice reading is measurable.**

*Why true.* `slabSliceAt` is the identity of the row manifold `M`, read in the support subtype
of the slab slice at `τ` (full support at `τ < 0`), whose metric is the Riemannian distance of
`g(T + τ)` (`LimitRow.slabFlow`, `metricFlowOfRicciFlowOn`). The Riemannian distance of a smooth
metric induces the manifold topology, so the map is continuous, hence Borel measurable. Same
content as J672's (TW-b-M) for a single row. *Size:* 30–60. -/
def LimitRowSlabSliceMeasurableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times)
    (hτ : (τ : ℝ) < 0), Measurable (Z.slabSliceAt τ hτ)

variable (E) in
/-- **Child (TW-c-Br): the conjugate bridge of a limit row.** For a limit row `Z` and a slab
time `τ < 0`, the pole kernel measure `ν_{p, T; T + τ}` of the row, read in the slab slice at
`τ` (`LimitRow.slabSliceAt`), is the distinguished probability of the slab pair at `τ`.

*Why true.* The slab pair is the support pair of `slabConjugate`, the conjugate heat kernel of
`slabFlow` based at the pole `(0, p)` (`slabConjugate_probability_eq_kernel`); `slabFlow` is the
metric flow of the translated row `g(T + ·)` with kernel `K(·, T + ·; ·, T + ·)` (scale `1`), so
`slabConjugate` at `τ` is `conjugateKernelMeasure g K T p (T + τ)` on the row manifold (same
points, same Borel sets: the Riemannian distance of `g(T + τ)` induces the manifold topology).
It has full support at `τ < 0` (`LimitRow.slabConjugate_support_eq_univ_of_lt`), so the support
restriction is the pushforward under `w ↦ ⟨w, _⟩`, whose `Subtype.val` image is the original
measure (`ofConjugateHeatFlowSupport_map_probability`). *Size:* 60–120. -/
def LimitRowSlabPoleBridgeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times)
    (hτ : (τ : ℝ) < 0),
    Measure.map (Z.slabSliceAt τ hτ)
        (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + τ)) =
      (Z.slabPair.conjugate.probability τ : Measure (Z.slabPair.flow.Slice τ))

/-! ## Glue -/

/-- **(TW-c) over (TW-c-M) and (TW-c-Br).** -/
theorem weakBckwdsDevTimewisePoleConvergence_of_children
    (hM : LimitRowSlabSliceMeasurableStatement.{u} E)
    (hBr : LimitRowSlabPoleBridgeStatement.{u} E) :
    WeakBckwdsDevTimewisePoleConvergenceStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim hqt
    httend hconv s hs hslt hs132 htw hnone z₀ F hF hFb
  have hIcc : Icc (s : ℝ) s ⊆ ((none : Option ℕ).map κ).elim (Iic (0 : ℝ))
      (fun k => Icc (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ k)).shiftStart 0) := by
    intro x hx
    change x ∈ Iic (0 : ℝ)
    exact mem_Iic.2 (by linarith [hx.2, hqt.2])
  have hs0 : (s : ℝ) < 0 := by linarith [hqt.2]
  obtain ⟨C0, hC0⟩ := hFb
  let f : Cr.Space ⟨(s : ℝ), Cr.subset_ambient none hnone⟩ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨F, hF.continuous⟩ (2 * C0) fun a b => by
      change dist (F a) (F b) ≤ 2 * C0
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hC0 a, hC0 b])
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [(htw s s hIcc).2.1,
    (htw s s hIcc).2.2.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)] with k hk hWk
  have hsk : (s : ℝ) ∈ Cr.times (some (κ k)) := (hk.2 ⟨mem_singleton _, le_rfl, le_rfl⟩).1
  -- (i) the conjugate bridge
  have hbr := hBr _ (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k)))
    ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ hs0
  have hrow : ∀ w, limitRowTimewiseMap Cr (s : ℝ) (Cr.subset_ambient none hnone) z₀ (κ k) w =
      Cr.embedding (some (κ k)) ⟨(s : ℝ), hsk⟩
        ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabSliceAt
          ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ hs0 w) := by
    intro w
    unfold limitRowTimewiseMap
    rw [dite_eq_left ⟨hsk, hs0⟩]
    rfl
  have hbr' : Measure.map ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabSliceAt
      ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ hs0)
      (conjugateKernelMeasure
        (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
        (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
        (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
        ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s)) =
      ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.conjugate.probability
        ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ :
        Measure ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.flow.Slice
          ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩)) := hbr
  have hG : AEStronglyMeasurable
      (fun x : (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.flow.Slice
          ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ =>
        F (Cr.embedding (some (κ k)) ⟨(s : ℝ), hsk⟩ x))
      ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.conjugate.probability
        ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ :
        Measure ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.flow.Slice
          ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩)) :=
    (hF.continuous.measurable.comp
      (Cr.measurable_embedding (some (κ k)) ⟨(s : ℝ), hsk⟩)).aestronglyMeasurable
  rw [← hbr'] at hG
  have hint := integral_map
    (hM _ (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k)))
      ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩ hs0).aemeasurable hG
  rw [hbr'] at hint
  simp only [← hrow] at hint
  -- (ii) the retained-time `W₁` bound and (iii) Kantorovich–Rubinstein
  have ret := Correspondence.wassersteinOnePrimal_le_fDistanceWithin_of_retained
    ((Cr.reindex (Option.map κ)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc (s : ℝ) s ⊆ Iic (0 : ℝ)))
    (some k) none
    (limitRowFamily (weakBckwdsDevSlabRows hrows L hξ hD) κ₀ Rl (Option.map κ (some k))).conjugate
    (limitRowFamily (weakBckwdsDevSlabRows hrows L hξ hD) κ₀ Rl (Option.map κ none)).conjugate
    ⟨(s : ℝ), ⟨hsk, mem_Iic.2 hs0.le, le_rfl, le_rfl⟩, ⟨hnone, mem_Iic.2 hs0.le, le_rfl, le_rfl⟩⟩
    (J := {(s : ℝ)} ∩ Icc (s : ℝ) s) ⟨mem_singleton _, le_rfl, le_rfl⟩
  have key := abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    ((weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ k))).slabPair.conjugate.probability
      ⟨(s : ℝ), Cr.subset_domain (some (κ k)) hsk⟩)
    (Rl.conjugate.probability s) (Cr.measurable_embedding (some (κ k)) ⟨(s : ℝ), hsk⟩)
    (Cr.measurable_embedding none ⟨(s : ℝ), hnone⟩) f (K := 1) hF
  rw [ENNReal.coe_one, one_mul] at key
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hδ).1 (key.trans_lt (ret.trans_lt hWk))
  rw [Real.dist_eq]
  convert hlt using 3
  · exact hint.symm
  · rfl

end RicciFlow.Bamler.Structure
