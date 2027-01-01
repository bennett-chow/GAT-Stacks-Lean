/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialSplitSmallSplit
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof
import RicciFlow.Bamler.Structure.AlmostConeSliceDefectTransfer

/-! # Child (Sp-L′) over a sequential lower semicontinuity of `qⱼ` at converging families

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827,
"locally smooth convergence `qᵢ → q∞`"); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
Theorem 9.31 (local smooth convergence on `ℛ`).

`weakBckwdsDevRowRadialLocalLower'_of_seq` proves `WeakBckwdsDevRowRadialLocalLowerStatement'`
(`WeakBckwdsDevRowRadialSplitSmallSplit.lean`) over one child,
`WeakBckwdsDevRowRadialLocalSeqStatement'`: along a family `(p m, s m)` converging within `C` to
a regular `z`, and along points `x m` at times `u m ≤ t₁ = Tⱼ + s m` with `t₁ - u m → 0` and
`d_{u m}(p m, x m) → 0`, eventually `qⱼ(u m, x m) ≥ qⱼ(t₁, p m) - η`. The child carries neither
the band nor `q₀`.

*Assembly.* If no `ρ, τ₂` work, then for `ρ = τ₂ = 1/(k + 1)` there are frequently bad
`(u, x)` with `qⱼ(u, x) < (3/4) q₀`; a diagonal subsequence `μ` gives bad `(u k, x k)` for the
family `(p (μ k), s (μ k))` (which still converges within `C` to `z`) with `t₁ - u k ≤ 2/(k + 1)`
and `d_{u k}(p (μ k), x k) < 1/(k + 1)`. The child at `η = q₀/4` and the band
`qⱼ(t₁, p (μ k)) ≥ q₀` (the row radial function is `qⱼ` at scale `1`,
`LimitRow.radial_eq_almostRadialPotential`) give `qⱼ(u k, x k) ≥ (3/4) q₀`, a contradiction.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, a radial mass statement
over all band points nor the all-band b1-i is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (Sp-L-seq′): `qⱼ` is asymptotically lower semicontinuous at families converging to a
regular point.** In the situation of b1-i′, for every regular `z` with `t(z) ∈ (-3, t₂]`, every
family `(p m, s m)` converging within `C` to `z`, all times `u m ≤ t₁ = Tⱼ + s m`
(`j = φ (κ m)`) with `t₁ - u m → 0`, all row points `x m` with `d_{g(u m)}(p m, x m) → 0` and
every `η > 0`: eventually `qⱼ(u m, x m) ≥ qⱼ(t₁, p m) - η`, for the almost radial potential
`qⱼ` of the pole at scale `1`.

*Why true (route).* Near the regular point `z` the rows converge smoothly (Bamler II
Theorem 9.31): on a compact parabolic neighbourhood `Q ⊆ ℛ*` of `z` the glued maps `ψ_m` give
uniformly equivalent metrics, a pole-kernel floor (so `fⱼ = -log K - (n/2) log(4π(Tⱼ - u))` is
uniformly `C¹`), and `yⱼ` is uniformly `C¹` by interior parabolic estimates
(`SliceConvergence.chart_spacetime_data` through the `σ`-window). The points `(p m, t₁)`
eventually lie in `ψ_m(Q)` (the varying capture `limitRowSpacetimeMapsSliceCaptureVarying`), and
so do `(x m, u m)` (`time_vector → 0` and the metric equivalence), at chart distance `→ 0`; the
uniform `C¹` bound of `qⱼ ∘ ψ_m` on `Q` gives `|qⱼ(u m, x m) - qⱼ(t₁, p m)| → 0`. The pole
entropy term of `qⱼ` does not depend on `(u, x)`.

*Refute verdict.* Survives. Static flat cone rows: `qⱼ = d(·, axis)² + o(1)` is locally
uniformly continuous in space and constant in time. A shrinking curvature bubble near `p m`
would make `z` singular. The band and `q₀` are not needed. Only the index depends on `z`. -/
def WeakBckwdsDevRowRadialLocalSeqStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∀ (v : ℕ → ℝ) (x : ∀ m, (X (L.subsequence (ξ (φ (κ m))))).data.M),
        (∀ m, v m ≤ (X (L.subsequence (ξ (φ (κ m))))).time + s m) →
        Tendsto (fun m => (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m) atTop (𝓝 0) →
        (∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
          riemannianEDistOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m))
            (p m) (x m) < ENNReal.ofReal r) →
        ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m)))))
            ((X (L.subsequence (ξ (φ (κ m))))).time + s m) (p m) - η ≤
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) (v m) (x m)

/-- **Child (Sp-L′) over the sequential lower semicontinuity (Sp-L-seq′)** (see the module
docstring). -/
theorem weakBckwdsDevRowRadialLocalLower'_of_seq
    (hseq : WeakBckwdsDevRowRadialLocalSeqStatement'.{u} E) :
    WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS q₀ G t₂ hq₀ ht₂
    z hz hzt κ s p hκ hconv hband
  by_contra hcon
  -- frequently bad points at the scales `1 / (k + 1)`
  have hfreq : ∀ k : ℕ, ∃ᶠ m in atTop,
      ∃ v ∈ Icc ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * (1 / ((k : ℝ) + 1)))
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m),
        ∃ x ∈ riemannianBallOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric v) (p m)
          (1 / ((k : ℝ) + 1)),
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) v x < 3 / 4 * q₀ := by
    intro k
    have hk : ¬ ∀ᶠ m in atTop, ¬
        ∃ v ∈ Icc ((X (L.subsequence (ξ (φ (κ m))))).time + s m - 2 * (1 / ((k : ℝ) + 1)))
          ((X (L.subsequence (ξ (φ (κ m))))).time + s m),
        ∃ x ∈ riemannianBallOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric v) (p m)
          (1 / ((k : ℝ) + 1)),
          almostRadialPotential
            (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            (X (L.subsequence (ξ (φ (κ m))))).kernel
            (X (L.subsequence (ξ (φ (κ m))))).time 1
            (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
            (y (L.subsequence (ξ (φ (κ m))))) v x < 3 / 4 * q₀ := fun hev =>
      hcon ⟨1 / ((k : ℝ) + 1), by positivity, 1 / ((k : ℝ) + 1), by positivity,
        hev.mono fun _ hm v hv x hx => not_lt.mp fun hlt => hm ⟨v, hv, x, hx, hlt⟩⟩
    exact hk
  obtain ⟨μ, hμ, hμP⟩ := Filter.extraction_forall_of_frequently hfreq
  choose v hv x hx hqx using hμP
  have hκμ : StrictMono (fun k => κ (μ k)) := hκ.comp hμ
  have hconv' : LimitRowPointsConvergeWithin C (fun k => κ (μ k)) (fun k => s (μ k))
      (fun k => p (μ k)) z :=
    LimitRowAlongPointsConverge.comp' (hconv : LimitRowAlongPointsConverge C κ s p z) hμ
  have hgap : Tendsto (fun k => (X (L.subsequence (ξ (φ (κ (μ k)))))).time + s (μ k) - v k)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
    exact squeeze_zero (fun k => by linarith [(hv k).2]) (fun k => by linarith [(hv k).1]) h2
  have hdist : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((X (L.subsequence (ξ (φ (κ (μ k)))))).data.S.base.metric (v k))
        (p (μ k)) (x k) < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    filter_upwards [eventually_ge_atTop K] with k hk
    refine lt_of_lt_of_le (hx k) (ENNReal.ofReal_le_ofReal ?_)
    have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hK.le
  have hev := hseq n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt
    (fun k => κ (μ k)) (fun k => s (μ k)) (fun k => p (μ k)) hκμ hconv' v x
    (fun k => (hv k).2) hgap hdist (q₀ / 4) (by positivity)
  have hb := hμ.tendsto_atTop.eventually hband
  obtain ⟨k, hk1, hk2⟩ := (hev.and hb).exists
  have hq : q₀ ≤ almostRadialPotential
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.S.base.metric
      (X (L.subsequence (ξ (φ (κ (μ k)))))).kernel
      (X (L.subsequence (ξ (φ (κ (μ k)))))).time 1
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.basepoint
      (y (L.subsequence (ξ (φ (κ (μ k))))))
      ((X (L.subsequence (ξ (φ (κ (μ k)))))).time + s (μ k)) (p (μ k)) := by
    have h1 := hk2.1
    rw [LimitRow.radial_eq_almostRadialPotential] at h1
    exact h1
  have hk1' : almostRadialPotential
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.S.base.metric
      (X (L.subsequence (ξ (φ (κ (μ k)))))).kernel
      (X (L.subsequence (ξ (φ (κ (μ k)))))).time 1
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.basepoint
      (y (L.subsequence (ξ (φ (κ (μ k))))))
      ((X (L.subsequence (ξ (φ (κ (μ k)))))).time + s (μ k)) (p (μ k)) - q₀ / 4 ≤
      almostRadialPotential
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.S.base.metric
      (X (L.subsequence (ξ (φ (κ (μ k)))))).kernel
      (X (L.subsequence (ξ (φ (κ (μ k)))))).time 1
      (X (L.subsequence (ξ (φ (κ (μ k)))))).data.basepoint
      (y (L.subsequence (ξ (φ (κ (μ k)))))) (v k) (x k) := hk1
  linarith [hqx k]

end RicciFlow.Bamler.Structure
