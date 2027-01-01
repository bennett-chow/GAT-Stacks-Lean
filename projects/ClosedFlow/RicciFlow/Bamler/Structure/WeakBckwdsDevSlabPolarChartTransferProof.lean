/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitAngleFloorProof

/-! # (A-2) transfer of slab-limit polar charts to `L.Limit`: the split (job J616)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` (Thm 15.80),
lines 5742–5770, at `k = n - 2`; proof of `Lem_weak_bckwds_pseudo`, lines 7186–7199.

J600's (A-2) `WeakBckwdsDevSlabPolarChartTransferStatement` asks only for *some* flat cone polar
chart of `L.Limit` with the given period `θ`; it does not ask that `q∞` or `y∞` be preserved.
It is closed here (`weakBckwdsDevSlabPolarChartTransfer_of_embedding`) over one child:

* (T-a) `WeakBckwdsDevSlabChartLimitEmbeddingStatement`: the slice `(c.Carrier, c.metric s)` of
  a regular chart of the slab limit at `s ∈ [-131, -1]` embeds smoothly, injectively and
  isometrically into `(L.Limit, L.metric)`.
* (T-b) `isPolarChart_comp_isometry` (generic, PROVED): a flat cone polar chart composed with a
  smooth injective isometric immersion is a flat cone polar chart of the same period.
* (T-c) the glue (PROVED).

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or the `CurvBall` leaves is used; no `hessTensorAt`, no `NashRow*` input; no
slice-level chain; no time-shift invariance of the limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (T-b) generic: polar charts push forward under isometric embeddings -/

/-- **(T-b) A flat cone polar chart pushes forward under a smooth injective isometric
immersion.** If `Φ` is smooth on `{r > 0}`, `θ`-periodic in `φ`, injective on
`{r > 0, φ ∈ [0, θ)}` and pulls `gM` back to `dr² + r² dφ² + |dy|²`, and `ι : M → N` is smooth,
injective and pulls `gN` back to `gM`, then `ι ∘ Φ` has the same four properties for `gN`. -/
theorem isPolarChart_comp_isometry {m n j : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (gM : SmoothRiemannianMetric (𝓡 m) M) (gN : SmoothRiemannianMetric (𝓡 n) N)
    (Φ : ℝ × ℝ × EuclideanSpace ℝ (Fin j) → M) (ι : M → N) (θ : ℝ)
    (hΦs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 m) ∞ Φ {p | 0 < p.1})
    (hΦp : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), Φ (p.1, p.2.1 + θ, p.2.2) = Φ p)
    (hΦi : InjOn Φ {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ})
    (hΦm : ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), 0 < p.1 →
      ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin j),
        gM.inner (Φ p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 m) Φ p v)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 m) Φ p v) =
          v.1 ^ 2 + p.1 ^ 2 * v.2.1 ^ 2 + ‖v.2.2‖ ^ 2)
    (hιs : ContMDiff (𝓡 m) (𝓡 n) ∞ ι) (hιi : Function.Injective ι)
    (hιm : ∀ (x : M) (v : TangentSpace (𝓡 m) x),
      gN.inner (ι x) (mfderiv (𝓡 m) (𝓡 n) ι x v) (mfderiv (𝓡 m) (𝓡 n) ι x v) =
        gM.inner x v v) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) ∞ (ι ∘ Φ) {p | 0 < p.1} ∧
    (∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), (ι ∘ Φ) (p.1, p.2.1 + θ, p.2.2) = (ι ∘ Φ) p) ∧
    InjOn (ι ∘ Φ) {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 θ} ∧
    ∀ p : ℝ × ℝ × EuclideanSpace ℝ (Fin j), 0 < p.1 →
      ∀ v : ℝ × ℝ × EuclideanSpace ℝ (Fin j),
        gN.inner ((ι ∘ Φ) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) (ι ∘ Φ) p v)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) (ι ∘ Φ) p v) =
          v.1 ^ 2 + p.1 ^ 2 * v.2.1 ^ 2 + ‖v.2.2‖ ^ 2 := by
  have hopen : IsOpen {p : ℝ × ℝ × EuclideanSpace ℝ (Fin j) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  refine ⟨hιs.comp_contMDiffOn hΦs, fun p => by simp only [Function.comp_apply, hΦp p],
    hιi.comp_injOn hΦi, fun p hp v => ?_⟩
  have hΦd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 m) Φ p :=
    (hΦs.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓡 m) (𝓡 n) ι (Φ p) :=
    hιs.contMDiffAt.mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 n) (ι ∘ Φ) p v =
      mfderiv (𝓡 m) (𝓡 n) ι (Φ p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × EuclideanSpace ℝ (Fin j)) (𝓡 m) Φ p v) := by
    rw [mfderiv_comp p hιd hΦd]
    rfl
  rw [hc, Function.comp_apply, hιm, hΦm p hp v]

/-! ## (T-a) the slice embedding into `L.Limit` -/

variable (E) in
/-- **(T-a) Bamler III obligation: a regular slab-limit slice embeds isometrically in
`L.Limit`** (`Thm_limit_from_almost_cone`, lines 5742–5770, at `k = n - 2`;
`Lem_weak_bckwds_pseudo`, lines 7186–7199). Hypotheses of (A-2). For a regular chart `c` of the
`𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows and a chart time `s ∈ [-131, -1]`, there is a smooth
injective map `ι : c.Carrier → L.Limit` with `ι^* g∞ = g'_s`.

*Why true.* An empty chart takes the empty map. Otherwise `c.dim = n` (the engine
`LimitRowSliceEngineStatement`). Step 1 (static worldlines): the regular part of `Rl` is Ricci
flat before `0` (proved (a-1)); the `∂_t`-worldlines of `c(·, s)` survive in `ℛ` until the row
slice time `-τ∞ = -L.age` (this is the worldline-survival input hsv,
`WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`, which the proof may take as a hypothesis), so
they give an isometry of `(c.Carrier, g'_s)` onto an open set of `ℛ_{-τ∞}(Rl)` (`∂_t g = 0`).
Step 2 (capture): points of `ℛ_{-τ∞}(Rl)` are limits of slab-row points at the row slices
`t (L.subsequence (ξ (κ₀ i)))` with a curvature-radius floor and bounded potential (the engine's
`SliceConvergence`); `IsRowMaximal` captures them in a compact set of `L.Limit`, and the smooth
convergence on both sides (`metric_converges`, the engine) makes the induced map smooth and
isometric; injectivity because distinct points of `ℛ_{-τ∞}(Rl)` have row representatives at
distance bounded below. Size: 400–600; split next: (T-a1) the static worldline isometry
`ℛ_s ≅ ℛ_{-τ∞}` on `c` over hsv; (T-a2) the capture map `ℛ_{-τ∞}(Rl) → L.Limit` (Arzelà–Ascoli
on the row charts of both limits); (T-a3) injectivity.

*Refute note.* Flat tori of growing size: `Rl` static `ℝⁿ`, `L.Limit = ℝⁿ`, `ι` the identity
up to a translation. -/
def WeakBckwdsDevSlabChartLimitEmbeddingStatement : Prop :=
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
  ∀ s : ℝ, s ∈ Icc (-131 : ℝ) (-1) →
  ∀ (c : Rl.flow.RegularChart), s ∈ c.times →
    ∃ ι : c.Carrier → L.Limit, ContMDiff (𝓡 c.dim) (𝓡 n) ∞ ι ∧ Function.Injective ι ∧
      ∀ (x : c.Carrier) (v : TangentSpace (𝓡 c.dim) x),
        L.metric.inner (ι x) (mfderiv (𝓡 c.dim) (𝓡 n) ι x v) (mfderiv (𝓡 c.dim) (𝓡 n) ι x v) =
          (c.metric s).inner x v v

/-! ## (T-c) the glue -/

/-- **(A-2) over (T-a).** Compose the slab-limit polar chart `Φ` with the embedding `ι` of
(T-a); (T-b) makes `ι ∘ Φ` a polar chart of `L.Limit` with the same period. -/
theorem weakBckwdsDevSlabPolarChartTransfer_of_embedding
    (hemb : WeakBckwdsDevSlabChartLimitEmbeddingStatement.{u} E) :
    WeakBckwdsDevSlabPolarChartTransferStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim s hs c hsc θ Φ _ hΦ
  obtain ⟨ι, hιs, hιi, hιm⟩ :=
    hemb n hdim h2n Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim s hs c hsc
  obtain ⟨hΦs, hΦp, hΦi, hΦm⟩ := hΦ
  exact ⟨ι ∘ Φ, isPolarChart_comp_isometry (c.metric s) L.metric Φ ι θ hΦs hΦp hΦi hΦm hιs
    hιi hιm⟩

end RicciFlow.Bamler.Structure
