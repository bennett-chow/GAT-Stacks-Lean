/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationFixedTimePassageProof
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact

/-! # (P3-a1): fixed-time weak convergence, moved to a time-wise time (job J652)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7200: "After passing to a subsequence, we may fix some time `t* ∈ [-2, -1]` … such that the
convergence (`eq_backwards_proof_F_conv`) is time-wise at time `t*`." Bamler II (arXiv
2008.09298v2, `synthflow31-arxiv-2.tex`), Lemma 6.3 `Lem_pass_to_timewise` (line 3514), proved
in Lean as `Bamler.MetricFlowPair.ConvergesWithinOnCompacts.exists_subsequence_timewise`.

**Route verdict.** The frozen (P3-a1) `WeakBckwdsDevKernelSeparationFixedTimeWeakConvergence-
Statement` asks for weak convergence at an ARBITRARY fixed time `s`. The slab limit
`IsLimitRowSlabLimit` gives convergence within `Cr` on compacts with retained set `∅`; its
exceptional sets may contain `s`, and the ambient slice `Cr.Space s` at a single time is not
constrained by it at all. Bamler II gives time-wise convergence at a fixed time only (i) at
times of CONTINUITY of the limit (Theorem 7.6 `Thm_compactness_CF_conv_fut_cont`, line 4245:
"time-wise at any time at which `𝒳^∞` is continuous" — two-sided continuity, not future
continuity, and only in the correspondence that theorem constructs), or (ii) at almost every
time after passing to a subsequence (Lemma 6.3). `IsLimitRowSlabLimit` provides future
continuity at every time but not past continuity, so route (i) needs past continuity of `Rl` at
`s` plus Theorem 7.6's uniqueness and a transfer between correspondences. The source uses
route (ii), and so does this file: the consumer (KS-L1) is EXISTENTIAL in the limit time `s`
(any `s ∈ [s∞ - 1, s∞)` works for (P2)), so its glue passes to the time-wise subsequence and
picks `s` outside the null set.

**Split.**
* (P3′) `WeakBckwdsDevKernelSeparationFixedTimePassageStatement'`: (P3) with the extra
  hypothesis that the convergence along `κ` is time-wise at `s`.
* (P3-a1′) `WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'` (OPEN): (P3-a1)
  with the same time-wise hypothesis.
* Glue (proved): `weakBckwdsDevKernelSeparationFixedTimePassage'_of_weakConvergence'`
  ((P3′) ⇐ (P3-a1′) + proved (P3-a2)) and `weakBckwdsDevKernelSeparationSlabPassage_of_children'`
  ((KS-L1) ⇐ (P1) + (P2) + (P3′), via the proved Bamler II Lemma 6.3).

No proof here uses `LemWeakBckwdsPseudoStatement`, (B3-c), (SC), (SC-a), (FX), (WC1), (WC2),
(PW-*), (K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`,
`hDevWA`, hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box. No statement uses `d_s|ℛ = d_g`.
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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The primed statements -/

variable (E) in
/-- **(P3′): `W₁` passage of row failures at a time-wise time.** (P3)
`WeakBckwdsDevKernelSeparationFixedTimePassageStatement` with one extra hypothesis: the
convergence of the slab family along `κ`, within `Cr` reindexed along `κ`, is time-wise at `s`
(retained set `{s}`; Bamler II Definition 6.1, "time-wise at time `t`", line 3503). Such `s`
are all times outside a null set after passing to a subsequence (Bamler II Lemma 6.3). -/
def WeakBckwdsDevKernelSeparationFixedTimePassageStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ B : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ (q : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M) (qlim : Rl.flow.SpaceTime) (mlim : ℝ),
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) -
      (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop (𝓝 (qlim.time : ℝ)) →
    CentredLimitPointsConverge Cr κ
      (fun k => t (L.subsequence (ξ (κ₀ (κ k)))) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      q qlim →
    Tendsto (fun k => weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) (q k)) atTop (𝓝 mlim) →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), (s : ℝ) < qlim.time → -132 ≤ (s : ℝ) →
    ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl (o.map κ))
      (Cr.reindex (Option.map κ)) {(s : ℝ)} →
    (∀ᶠ k in atTop, WeakBckwdsDevKernelSeparationFailsAt (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) B
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) (q k)) →
    ¬ WeakBckwdsDevLimitKernelSeparates Rl qlim s hs (mlim - B)

variable (E) in
/-- **Child (P3-a1′): fixed-time weak convergence at a time-wise time.** (P3-a1)
`WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement` with one extra hypothesis: the
convergence of the slab family along `κ` within `Cr.reindex (Option.map κ)` is time-wise at `s`.

*Why true.* Take `Z = Cr.Space s`, `ι` the limit embedding at `s` and `ιk` the row embeddings at
`s` (eventually `s` is a common time, by the time-wise hypothesis; junk before). (a) Bridge: the
slab flow of the row at the shifted time `s` is the row manifold with `d_{Tₖ + s}` (the slab
pair is the support pair of the pole kernel, whose support is the whole compact connected row),
its kernel from `(qₖ, tₖ - Tₖ)` is `ν_{qₖ, tₖ; Tₖ + s}` and the slab conjugate flow is
`ν_{xₖ, Tₖ}`. (b) Kernels: the window `Setting` (`weakBckwdsDevSlabRows_selbrWindowSetting`,
`Setting.subsequence` with time-wise set `{s}`) and the proved Bamler II Claim 9.23.1
`Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin` give ambient `W₁`
convergence of `ν_{qₖ; s}` to `ν_{q∞; s}` (`s < t∞`; the point convergence is
`CentredLimitPointsConverge`). (c) Pole measures: time-wise at `s` means the admissible
comparisons retain `s`, so their couplings at `s` bound the ambient `W₁` distance of the embedded
`ν_{xₖ; s}` and `ν_s` by the comparison radius, which tends to `0`. (d) The easy
Kantorovich–Rubinstein bound `abs_integral_comp_sub_le_mul_wassersteinOnePrimal` turns (b), (c)
into the integral convergence for bounded `1`-Lipschitz `F`. *Size:* 200–350; split (a) / (b)
/ (c).

*Refute note.* Flat tori of growing size with the identity correspondence: every time is
time-wise, the kernels are Gaussians converging in `W₁`. -/
def WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement' : Prop :=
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
  ∃ (Z : Type u) (_ : MetricSpace Z) (ι : Rl.flow.Slice s → Z)
    (ιk : ∀ k, (X (L.subsequence (ξ (κ₀ (κ k))))).data.M → Z),
    Isometry ι ∧
    (∀ᶠ k in atTop, ∀ a b, dist (ιk k a) (ιk k b) =
      weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
        ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) a b) ∧
    ∀ F : Z → ℝ, LipschitzWith 1 F → (∃ C, ∀ z, |F z| ≤ C) →
      Tendsto (fun k => ∫ w, F (ιk k w) ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
          (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (ι w) ∂(Rl.flow.kernel s qlim.time hs qlim.point))) ∧
      Tendsto (fun k => ∫ w, F (ιk k w) ∂(conjugateKernelMeasure
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
          (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
          (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
          ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))) atTop
        (𝓝 (∫ w, F (ι w) ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))))

/-! ## Glue -/

/-- **(P3′) over (P3-a1′)** and the proved generic McShane step (P3-a2): a limit separation with
margin `δ > 0` is approximated within `δ/4` by row tests; the row failure and `mₖ → m̄`
contradict it. -/
theorem weakBckwdsDevKernelSeparationFixedTimePassage'_of_weakConvergence'
    (h1 : WeakBckwdsDevKernelSeparationFixedTimeWeakConvergenceStatement'.{u} E) :
    WeakBckwdsDevKernelSeparationFixedTimePassageStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL B ξ hξ hD κ₀ Rl Cr hlim κ hκ q qlim mlim
    hqt httend hconv hm s hs hslt hs132 htw hfail hsep
  obtain ⟨f, hlip, hint₁, hint₂, hgap⟩ := hsep
  obtain ⟨Z, _, ι, ιk, hι, hιk, hF⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀
    Rl Cr hlim κ hκ q qlim hqt httend hconv s hs hslt hs132 htw
  set δ : ℝ := ((∫ w, f w ∂(Rl.flow.kernel s qlim.time hs qlim.point)) -
      ∫ w, f w ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))) - (mlim - B)
    with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have happ := lipschitzTestApproxOfEmbeddedConvergence (Rl.flow.Slice s) Z
    (fun k => (X (L.subsequence (ξ (κ₀ (κ k))))).data.M)
    (fun k => weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k)))))
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s)) ι ιk
    (Rl.flow.kernel s qlim.time hs qlim.point)
    (Rl.conjugate.probability s : Measure (Rl.flow.Slice s))
    (fun k => conjugateKernelMeasure
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
      (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (t (L.subsequence (ξ (κ₀ (κ k)))))
      (q k) ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))
    (fun k => conjugateKernelMeasure
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.S.base.metric
      (X (L.subsequence (ξ (κ₀ (κ k))))).kernel (X (L.subsequence (ξ (κ₀ (κ k))))).time
      (X (L.subsequence (ξ (κ₀ (κ k))))).data.basepoint
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s))
    hι hιk hF f hlip hint₁ hint₂ (δ / 4) (by positivity)
  have hmev := hm.eventually (Metric.ball_mem_nhds mlim (show 0 < δ / 4 by positivity))
  obtain ⟨k, ⟨g, hg, hgq, hgx⟩, hk, hmk⟩ := (happ.and (hfail.and hmev)).exists
  have hrow := hk g hg
  rw [Real.dist_eq, abs_lt] at hmk
  rw [abs_le] at hgq hgx
  linarith [hgq.1, hgq.2, hgx.1, hgx.2, hmk.1, hmk.2]

/-- Transport convergence on compacts along equal index maps of a reindexed family. -/
private theorem convergesWithinOnCompacts_reindex_congr' {I : Option ℕ → Set ℝ} {A L : Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A}
    (f f' : Option ℕ → Option ℕ) (hff : f = f')
    (h : ConvergesWithinOnCompacts (fun o => P (f o)) (C.reindex f) L) :
    ConvergesWithinOnCompacts (fun o => P (f' o)) (C.reindex f') L := by
  subst hff
  exact h

/-- **(KS-L1) over (P1), (P2) and (P3′).** As
`weakBckwdsDevKernelSeparationSlabPassage_of_children`, except that after the compact-product
extraction the glue passes to a subsequence along which the convergence is time-wise outside a
null set `N` (Bamler II Lemma 6.3, proved: `ConvergesWithinOnCompacts.exists_subsequence_timewise`),
and picks the limit time
`s ∈ (s∞ - 1, s∞) \ N` (the source's choice of `t*`, line 7200). -/
theorem weakBckwdsDevKernelSeparationSlabPassage_of_children'
    (hCap : WeakBckwdsDevKernelSeparationPassageCaptureStatement.{u} E)
    (hEarly : WeakBckwdsDevKernelSeparationEarlierTimeStatement.{u} E)
    (hPass : WeakBckwdsDevKernelSeparationFixedTimePassageStatement'.{u} E) :
    WeakBckwdsDevKernelSeparationSlabPassageStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy B A₀ D' ξ hξ hD κ₀ Rl Cr hlim φ hφ s₀ q
    hq
  have hmem : ∀ k, (weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (φ k)))))
      (t (L.subsequence (ξ (κ₀ (φ k))))) (q k),
      s₀ k - (X (L.subsequence (ξ (κ₀ (φ k))))).time) ∈
      Icc A₀ D' ×ˢ Icc (-131 : ℝ) (-1) := by
    intro k
    obtain ⟨⟨hs1, hs2⟩, hlo, hup, -, -⟩ := hq k
    have htk := (ht (L.subsequence (ξ (κ₀ (φ k))))).1
    exact ⟨⟨hlo, hup⟩, by constructor <;> linarith [hs1, hs2, htk]⟩
  obtain ⟨⟨mlim, sinf⟩, ⟨-, hsinf⟩, κ₁, hκ₁, hconv₁⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hm₁ : Tendsto (fun k => weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (φ (κ₁ k))))))
      (t (L.subsequence (ξ (κ₀ (φ (κ₁ k)))))) (q (κ₁ k))) atTop (𝓝 mlim) :=
    (continuous_fst.tendsto _).comp hconv₁
  have hs₁ : Tendsto (fun k => s₀ (κ₁ k) - (X (L.subsequence (ξ (κ₀ (φ (κ₁ k)))))).time)
      atTop (𝓝 sinf) :=
    (continuous_snd.tendsto _).comp hconv₁
  -- the time-wise subsequence (Bamler II Lemma 6.3)
  have hall : ConvergesWithinOnCompacts
      (limitRowFamily (weakBckwdsDevSlabRows hrows L hξ hD) κ₀ Rl) Cr ∅ := hlim.2.2.2.2.2.2.2
  obtain ⟨κt, hκt, Ex, -, -, -, hExnull, -, -, htw⟩ :=
    (hall.comp_strictMono (hφ.comp hκ₁)).exists_subsequence_timewise ordConnected_Iic
  have hpos : volume (Ioo (sinf - 1) sinf \ ⋂ m, Ex m) ≠ 0 := by
    rw [measure_sdiff_null hExnull, Real.volume_Ioo]
    simp
  obtain ⟨s', ⟨hs'lo, hs'hi⟩, hs'N⟩ := nonempty_of_measure_ne_zero hpos
  -- capture along the time-wise subsequence
  obtain ⟨κ₂, hκ₂, qlim, hqt, httend, hconv⟩ :=
    hCap n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD κ₀ Rl Cr hlim (φ ∘ κ₁ ∘ κt)
      (hφ.comp (hκ₁.comp hκt)) (fun k => q (κ₁ (κt k))) (fun k => (hq (κ₁ (κt k))).2.2.1)
  have hs₂ := hs₁.comp (hκt.comp hκ₂).tendsto_atTop
  have hsle : sinf ≤ (qlim.time : ℝ) := by
    refine le_of_tendsto_of_tendsto' hs₂ httend fun k => ?_
    have hle := (hq (κ₁ (κt (κ₂ k)))).1.2
    change s₀ (κ₁ (κt (κ₂ k))) - (X (L.subsequence (ξ (κ₀ (φ (κ₁ (κt (κ₂ k)))))))).time ≤
      t (L.subsequence (ξ (κ₀ (φ (κ₁ (κt (κ₂ k))))))) -
        (X (L.subsequence (ξ (κ₀ (φ (κ₁ (κt (κ₂ k)))))))).time
    linarith [hle]
  have hs'0 : s' ∈ Iic (0 : ℝ) := mem_Iic.2 (by linarith [hsinf.2])
  have hsmem : s' ∈ Rl.times := by
    rw [hlim.2.1]
    exact hs'0
  let s : Rl.times := ⟨s', hsmem⟩
  have hs : s ≤ qlim.time := by
    change s' ≤ (qlim.time : ℝ)
    linarith
  have hσ : Tendsto (fun k => L.subsequence (ξ (κ₀ (φ (κ₁ (κt (κ₂ k))))))) atTop atTop :=
    (L.strictMono.comp (hξ.comp (hlim.1.comp
      (hφ.comp (hκ₁.comp (hκt.comp hκ₂)))))).tendsto_atTop
  have hfail := hEarly n Y X D ε y U ψ hrows t ht Cy B A₀ D' _ hσ
    (fun k => s₀ (κ₁ (κt (κ₂ k)))) (fun k => q (κ₁ (κt (κ₂ k))))
    (fun k => hq (κ₁ (κt (κ₂ k)))) sinf s' hs₂ hs'hi (by linarith [hsinf.1])
  have htw' : ConvergesWithinOnCompacts
      (fun o => limitRowFamily (weakBckwdsDevSlabRows hrows L hξ hD) κ₀ Rl
        (o.map (φ ∘ κ₁ ∘ κt ∘ κ₂)))
      (Cr.reindex (Option.map (φ ∘ κ₁ ∘ κt ∘ κ₂))) {(s : ℝ)} := by
    have h0 := (htw s' ⟨hs'0, hs'N⟩).comp_strictMono hκ₂
    rw [empty_union] at h0
    exact convergesWithinOnCompacts_reindex_congr'
      (fun o => ((o.map κ₂).map κt).map (φ ∘ κ₁)) (Option.map (φ ∘ κ₁ ∘ κt ∘ κ₂))
      (funext fun o => by cases o <;> rfl) h0
  refine ⟨κ₁ ∘ κt ∘ κ₂, hκ₁.comp (hκt.comp hκ₂), qlim, mlim, hqt, httend, hconv,
    hm₁.comp (hκt.comp hκ₂).tendsto_atTop, s, hs, ?_, ?_⟩
  · change -132 ≤ s'
    linarith [hsinf.1]
  · exact hPass n hdim h2n Y X D ε y U ψ hrows t ht L hL B ξ hξ hD κ₀ Rl Cr hlim
      (φ ∘ κ₁ ∘ κt ∘ κ₂) (hφ.comp (hκ₁.comp (hκt.comp hκ₂)))
      (fun k => q (κ₁ (κt (κ₂ k)))) qlim mlim hqt httend hconv
      (hm₁.comp (hκt.comp hκ₂).tendsto_atTop) s hs
      (show s' < (qlim.time : ℝ) by linarith)
      (show -132 ≤ s' by linarith [hsinf.1]) htw' hfail

end RicciFlow.Bamler.Structure
