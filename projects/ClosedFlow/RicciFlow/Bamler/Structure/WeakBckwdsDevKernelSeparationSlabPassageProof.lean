/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseKernelSeparationSlabProof

/-! # (KS-L1) over capture, earlier-time and fixed-time passage children (job J621)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244–7277; Bamler II point compactness.

Target: (KS-L1) `WeakBckwdsDevKernelSeparationSlabPassageStatement`
(`WeakBckwdsDevStaticConeBaseKernelSeparationSlabProof.lean`).

**Argument.** Along the bad rows the base moments lie in `[A₀, D']` and the shifted bad times
`s₀ₖ - Tₖ` lie in `[-131, -1]`; a compact-product extraction (proved here) gives limits `m̄` and
`s∞`. The capture child (P1) then gives a further subsequence along which the `qₖ` converge
within `Cr` to `q∞` at a time `t∞ ∈ [-2, -1]`; `s∞ ≤ t∞` since `s₀ₖ ≤ tₖ`. Put `s = s∞ - 1/2`.
The earlier-time child (P2) moves each row failure from `s₀ₖ` to the fixed row time `Tₖ + s`,
eventually; the fixed-time passage child (P3) passes the row failures to the limit.

**Split.**
* (P1) `WeakBckwdsDevKernelSeparationPassageCaptureStatement`: capture of the `qₖ`.
* (P2) `WeakBckwdsDevKernelSeparationEarlierTimeStatement`: row failure at an earlier time.
* (P3) `WeakBckwdsDevKernelSeparationFixedTimePassageStatement`: `W₁` passage at a fixed time.
* Glue (proved): `weakBckwdsDevKernelSeparationSlabPassage_of_children`.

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

/-! ## Vocabulary -/

/-- **Failure of (KS) at one row, one point and one earlier time `s`**: every `1`-Lipschitz `h`
for `d_s` has `∫ h dν_{q, t; s} - ∫ h dν_{x, T; s} < ∫ d_t(q, ·) dν_{x, T; t} - B` (the last
clause of `WeakBckwdsDevKernelSeparationBadAt`, at the time `s`). -/
def WeakBckwdsDevKernelSeparationFailsAt (X : ClosedUnitRicciSource.{u} E) (t B s : ℝ)
    (q : X.data.M) : Prop :=
  ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
    (∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s)) -
        ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
          X.data.basepoint s) < weakBckwdsDevBaseMoment X t q - B

/-! ## The children -/

variable (E) in
/-- **Child (P1): capture of points of bounded base moment** (Bamler II point compactness under
`𝔽`-convergence within a correspondence). Data of (KS-L1). Row points `qₖ` at the slices `tₖ`
of the rows `X (L.subsequence (ξ (κ₀ (φ k))))` with base moment `∫ d_{tₖ}(qₖ, ·) dν_{xₖ,Tₖ; tₖ}`
at most `D'` converge within `Cr`, along a further subsequence `κ`, to a point `q∞` of the limit
at the time `t∞ = lim (tₖ - Tₖ) ∈ [-2, -1]`.

*Why true.* `Tₖ - tₖ ∈ [1, 2]`: extract a convergent subsequence of the shifted times. The
moment bound is `d_{W₁}(δ_{qₖ}, ν_{xₖ; tₖ}) ≤ D'`, so the kernels `ν_{qₖ}` are tight and, by
point compactness within `Cr` (uniform on compact time intervals, bad set `∅`, the limit future
continuous: fields of `IsLimitRowSlabLimit`), subconverge to the kernel of a point of
`𝒳_{t∞}`. This is (B3-c) `WeakBckwdsDevSlabFarPointCaptureStatement` at `s₀ := t` along
`κ₀ ∘ φ` (reindexing by `isLimitRowSlabLimit_subseq`), with the time window `[-2, -1]`.
*Size:* 150–250 (the time extraction is 20 lines; the point compactness is the input).

*Refute note.* Flat tori of growing size with the identity correspondence: `q∞` is the limit
in `ℝⁿ` of the `qₖ` (bounded by the moment bound) at time `t∞`. -/
def WeakBckwdsDevKernelSeparationPassageCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ q : ∀ k, (X (L.subsequence (ξ (κ₀ (φ k))))).data.M,
    (∀ k, weakBckwdsDevBaseMoment (X (L.subsequence (ξ (κ₀ (φ k)))))
      (t (L.subsequence (ξ (κ₀ (φ k))))) (q k) ≤ D') →
  ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ qlim : Rl.flow.SpaceTime,
    (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) ∧
    Tendsto (fun k => t (L.subsequence (ξ (κ₀ (φ (κ k))))) -
      (X (L.subsequence (ξ (κ₀ (φ (κ k)))))).time) atTop (𝓝 (qlim.time : ℝ)) ∧
    CentredLimitPointsConverge Cr (φ ∘ κ)
      (fun k => t (L.subsequence (ξ (κ₀ (φ (κ k))))) -
        (X (L.subsequence (ξ (κ₀ (φ (κ k)))))).time)
      (fun k => q (κ k)) qlim

variable (E) in
/-- **Child (P2): a row failure moves to an earlier time** (dual of `W₁` monotonicity). Rows with
the hypotheses of `Lem_weak_bckwds_pseudo`, an index sequence `σ → ∞`, bad pairs `(s₀ₖ, qₖ)` at
the rows `X (σ k)` with `s₀ₖ - Tₖ → s∞`, and a time `s ∈ [-132, s∞)`. Then eventually the
separation fails at `qₖ` at the row time `Tₖ + s`.

*Why true.* Eventually `Tₖ + s < s₀ₖ` (`s < s∞`) and `Tₖ + s ≥ Tₖ - 132 ≥ Tₖ - D_{σ k}`
(`D → ∞`, `window_tendsto`), so `Tₖ + s` lies in the regular kernel window (`kernel_start`,
`regular`). For a `1`-Lipschitz `h` for `d_{Tₖ+s}` put `u(a) = ∫ h dν_{a, s₀ₖ; Tₖ+s}`. Then
`u` is `1`-Lipschitz for `d_{s₀ₖ}` (`W₁` monotonicity of conjugate kernels under Ricci flow,
Kantorovich–Rubinstein), and the reproduction formula gives `∫ u dν_{qₖ,tₖ; s₀ₖ} =
∫ h dν_{qₖ,tₖ; Tₖ+s}` and `∫ u dν_{xₖ,Tₖ; s₀ₖ} = ∫ h dν_{xₖ,Tₖ; Tₖ+s}`. The bad inequality at
`s₀ₖ` for `u` is the failure at `Tₖ + s` for `h`. *Size:* 100–180.

*Refute note.* Static flat torus: kernels are Gaussians convolved with the heat kernel, `u` is
the heat flow of `h`, `1`-Lipschitz; the identity is the semigroup law. -/
def WeakBckwdsDevKernelSeparationEarlierTimeStatement : Prop :=
  ∀ n : ℕ, ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ Cy B A₀ D' : ℝ, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
  ∀ (s₀ : ℕ → ℝ) (q : ∀ k, (X (σ k)).data.M),
    (∀ k, WeakBckwdsDevKernelSeparationBadAt (X (σ k)) (y (σ k)) (t (σ k)) Cy B A₀ D'
      (s₀ k) (q k)) →
  ∀ sinf s : ℝ, Tendsto (fun k => s₀ k - (X (σ k)).time) atTop (𝓝 sinf) → s < sinf →
    -132 ≤ s →
  ∀ᶠ k in atTop, WeakBckwdsDevKernelSeparationFailsAt (X (σ k)) (t (σ k)) B
    ((X (σ k)).time + s) (q k)

variable (E) in
/-- **Child (P3): `W₁` passage of row failures at a fixed time.** Data of (KS-L1), a slab limit
`(κ₀, Rl, Cr)`, a subsequence `κ`, row points `qₖ` converging within `Cr` at the shifted slices
`tₖ - Tₖ → t∞ ∈ [-2, -1]` to `q∞`, base moments converging to `m̄`, and a limit time
`s ∈ [-132, t∞)`. If eventually the separation fails at `qₖ` at the row time `Tₖ + s`, then the
limit separation at `(q∞, s)` with constant `m̄ - B` fails.

*Why true.* Eventually `Tₖ + s` lies in the slab of the row (`D → ∞`). Point convergence within
`Cr` (`pointConvergesWithin_iff`, `s < t∞`) gives `W₁` convergence in `Cr.Space s` of the
embedded kernels `ν_{qₖ; s}` to `ν_{q∞; s}`, and convergence within `Cr` on compacts gives the
same for `ν_{xₖ; s}` and the distinguished `ν_s`. Given a `1`-Lipschitz `h` on `𝒳_s`,
integrable for both limit measures: extend `h ∘ φ_∞⁻¹` to `Cr.Space s` (McShane,
`LipschitzWith.extend_real`), pull back by the row embeddings and extend again to the row slice
(McShane for `d_{Tₖ+s}`); the row failure bounds the difference of integrals by `mₖ - B`, and
the `W₁` convergence (the easy direction of Kantorovich–Rubinstein) passes this to
`∫ h dν_{q∞; s} - ∫ h dν_s ≤ m̄ - B`. No `d_s|ℛ = d_g`. *Size:* 150–250.

*Refute note.* Flat tori of growing size with the identity correspondence: the kernels are
Gaussians converging in `W₁`, and the inequality passes to the limit. -/
def WeakBckwdsDevKernelSeparationFixedTimePassageStatement : Prop :=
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
    (∀ᶠ k in atTop, WeakBckwdsDevKernelSeparationFailsAt (X (L.subsequence (ξ (κ₀ (κ k)))))
      (t (L.subsequence (ξ (κ₀ (κ k))))) B
      ((X (L.subsequence (ξ (κ₀ (κ k))))).time + s) (q k)) →
    ¬ WeakBckwdsDevLimitKernelSeparates Rl qlim s hs (mlim - B)

/-! ## The glue -/

/-- **(KS-L1) over (P1), (P2) and (P3).** Extract limits `m̄` of the base moments and `s∞` of
the shifted bad times (compact product `[A₀, D'] × [-131, -1]`), capture the points by (P1)
along a further subsequence, put `s = s∞ - 1/2 ∈ [-132, t∞)`, move the failures to `Tₖ + s` by
(P2) and pass them to the limit by (P3). -/
theorem weakBckwdsDevKernelSeparationSlabPassage_of_children
    (hCap : WeakBckwdsDevKernelSeparationPassageCaptureStatement.{u} E)
    (hEarly : WeakBckwdsDevKernelSeparationEarlierTimeStatement.{u} E)
    (hPass : WeakBckwdsDevKernelSeparationFixedTimePassageStatement.{u} E) :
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
  obtain ⟨κ₂, hκ₂, qlim, hqt, httend, hconv⟩ :=
    hCap n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD κ₀ Rl Cr hlim (φ ∘ κ₁)
      (hφ.comp hκ₁) (fun k => q (κ₁ k)) (fun k => (hq (κ₁ k)).2.2.1)
  have hs₂ := hs₁.comp hκ₂.tendsto_atTop
  have hsle : sinf ≤ (qlim.time : ℝ) := by
    refine le_of_tendsto_of_tendsto' hs₂ httend fun k => ?_
    have hle := (hq (κ₁ (κ₂ k))).1.2
    change s₀ (κ₁ (κ₂ k)) - (X (L.subsequence (ξ (κ₀ (φ (κ₁ (κ₂ k))))))).time ≤
      t (L.subsequence (ξ (κ₀ (φ (κ₁ (κ₂ k)))))) -
        (X (L.subsequence (ξ (κ₀ (φ (κ₁ (κ₂ k))))))).time
    linarith [hle]
  have hsmem : sinf - 1 / 2 ∈ Rl.times := by
    rw [hlim.2.1]
    exact mem_Iic.2 (by linarith [hsinf.2])
  let s : Rl.times := ⟨sinf - 1 / 2, hsmem⟩
  have hs : s ≤ qlim.time := by
    change sinf - 1 / 2 ≤ (qlim.time : ℝ)
    linarith
  have hσ : Tendsto (fun k => L.subsequence (ξ (κ₀ (φ (κ₁ (κ₂ k)))))) atTop atTop :=
    (L.strictMono.comp (hξ.comp (hlim.1.comp (hφ.comp (hκ₁.comp hκ₂))))).tendsto_atTop
  have hfail := hEarly n Y X D ε y U ψ hrows t ht Cy B A₀ D' _ hσ
    (fun k => s₀ (κ₁ (κ₂ k))) (fun k => q (κ₁ (κ₂ k))) (fun k => hq (κ₁ (κ₂ k))) sinf
    (sinf - 1 / 2) hs₂ (by linarith) (by linarith [hsinf.1])
  refine ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, qlim, mlim, hqt, httend, hconv,
    hm₁.comp hκ₂.tendsto_atTop, s, hs, ?_, ?_⟩
  · change -132 ≤ sinf - 1 / 2
    linarith [hsinf.1]
  · exact hPass n hdim h2n Y X D ε y U ψ hrows t ht L hL B ξ hξ hD κ₀ Rl Cr hlim
      (φ ∘ κ₁ ∘ κ₂) (hφ.comp (hκ₁.comp hκ₂)) (fun k => q (κ₁ (κ₂ k))) qlim mlim hqt httend
      hconv (hm₁.comp hκ₂.tendsto_atTop) s hs
      (show sinf - 1 / 2 < (qlim.time : ℝ) by linarith)
      (show -132 ≤ sinf - 1 / 2 by linarith [hsinf.1]) hfail

end RicciFlow.Bamler.Structure
