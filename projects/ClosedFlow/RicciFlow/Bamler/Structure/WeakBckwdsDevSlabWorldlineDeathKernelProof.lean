/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitWorldlineSurvivalProof

/-! # (F-1) an early death makes the kernels vanish: the split (J595)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`, case
`k = n - Δ`, lines 5826–5829 ("`lim_{t ↗ t*} f∞ = ∞` if `t* < 0`"), read through `Lem_tdrrm` (g),
lines 4752–4760, in the setting of `Lem_weak_bckwds_pseudo`, lines 7186–7199 (`Δ = 2`).

**Truth check.** The frozen `WeakBckwdsDevSlabWorldlineDeathKernelStatement` (J582) is true: in
the source's conclusion `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (line 7193) every worldline of `ℛ` is complete
on `ℝ₋`, so its hypotheses are never met. The source's own route (line 5828) uses only the
death clause of (g); the curvature-type exit of (g) (`T* = r̃²`) is excluded silently. This is
the gap recorded in `the project notes`
§1–§3: a floor holds where `q∞ > 0` (Claim `eq_tdrrm_q_bound`, line 5804, `∂_𝔱 q∞ = 0`); the case
`q∞ = 0` needs the separate argument of §3 there (a regular vertex forces `W∞ = 0`).

The frozen statement is closed (`weakBckwdsDevSlabWorldlineDeathKernel_of_children`) over:

* **(F1-R) forward reach**: `WeakBckwdsDevSlabWorldlineForwardReachStatement`, the slab twin of
  `CodimTwoWorldlineForwardReachStatementGen`: the worldline does not run into its exit time
  inside its own parabolic scale `r̃²`.
* **(F1-D) the death clause of (g) for the slab radius**: `WeakBckwdsDevSlabRadiusDeathStatement`,
  for base points `x''` with `T < 𝔱(x'') < 0`.
* **(F1-0) base points at time `0`**: `WeakBckwdsDevSlabKernelVanishLaterBaseStatement`, by the
  reproduction formula.

Glue (proved): at the point `z = x(σ)` given by (F1-R), (F1-D) gives the vanishing along the
worldline of `z`, which is that of `x`; (F1-0) adds the base points at time `0`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or `CurvBall` is used; no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`,
existing `Lem_tdrrm` (g) constant, `Thm1560SingularSliceNullStatement` (a `Δ = 4` input) or
structure theory at `Δ ≥ 3` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(F1-R) Forward reach** (Bamler III, lines 5826–5829, with `Lem_tdrrm` (g), lines
4752–4760). In the setting of `WeakBckwdsDevSlabWorldlineDeathKernelStatement`, let a regular
point `x` at a time in `[-131, -1]` survive on `[𝔱(x), T)`, `𝔱(x) < T < 0`, but not until `T`.
Then for some selected radius `r̃` of `Lem_tdrrm` (a) (`Thm1560IsSlabWindowRadius`) there are
`σ ∈ [𝔱(x), T)` and `r > 0` with `r ≤ r̃(x(σ))` and `T - σ < r²`.

*Why true.* In the source's conclusion (line 7193) no worldline of `ℛ` exits early, so the
statement is vacuous there. Directly: where `q∞(x) > 0`, the Claim `eq_tdrrm_q_bound`
(lines 5803–5836, at `Δ = 2` through Prop 16.1) and `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`
(`eq_q_infty_idenitities`, line 5753, pointwise on `ℛ`) give a floor `r̃(x(σ)) ≥ ρ > 0` along the
worldline up to `T`, so any `σ ∈ (T - ρ², T)` works. Where `q∞(x) = 0`, a regular vertex forces
a `2π` link component, hence `W∞ = 0` (`SplitConeLimitGen.linkVolume_le`, `W∞ ≤ 0`), and
Hamilton–Kleiner / Bamler HK Thm 10.2 `ε`-regularity makes the limit static flat `ℝⁿ` near `x`
(`the project notes` §3). This is a SOURCE GAP (line 5828 excludes only the death
exit). Size: > 600; split first into (R+) `q∞ > 0` and (R0) `q∞ = 0`; needs `q∞`, `y∞` on `Rl`. -/
def WeakBckwdsDevSlabWorldlineForwardReachStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      T ∉ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad ∧
        ∃ σ r : ℝ, σ ∈ Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ∧ 0 < r ∧ T - σ < r ^ 2 ∧
          ENNReal.ofReal r ≤
            Rad ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

variable (E) in
/-- **(F1-D) The death clause of `Lem_tdrrm` (g) for the slab radius** (Bamler III, lines
4752–4760, proof lines 4830–4844, Bamler II Theorem 9.24). In the setting of
`WeakBckwdsDevSlabWorldlineDeathKernelStatement`, let `r̃` be a selected radius, `z ∈ ℛ`,
`0 < r ≤ r̃(z)`, and let `z` survive on `[𝔱(z), T)` but not until `T`, `𝔱(z) < T < 0`,
`T - 𝔱(z) < r²`. Then `K(x''; z(s)) → 0` as `s ↗ T` for every `x''` with `T < 𝔱(x'') < 0`.

*Why true.* (g) at `z` gives `T* ≤ r̃²(z)` with `z` surviving on `(𝔱(z) - r̃², 𝔱(z) + T*)`, so
`𝔱(z) + T* ≤ T`; `T* < T - 𝔱(z)` would kill `z` before `T`. So `T* = T - 𝔱(z) < r̃²`, and the
kernel clause of (g) applies. It asserts no forward survival. It is, verbatim, the instance
`Z := weakBckwdsDevSlabRows h L hξ hD`, `φ := κ₀` (tolerances: the proved
`WeakBckwdsRowHyps.limitRow_tolerance_tendsto`) of the PROVED `thm1560SlabRadiusDeath`
(`Thm1560SlabRadiusDeathProof.lean`, over `lem1516g_finite`, i.e. Bamler II Theorem 9.24); it is
not cited here because of the J582 ruling on existing (g) constants. Size: 5 lines if that
theorem is ruled admissible, else ~200 (its proof, over `lem1516g_finite`). -/
def WeakBckwdsDevSlabRadiusDeathStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart),
  ∀ (κ : ℕ → ℕ) (Rad : Rl.flow.SpaceTime → ℝ≥0∞),
    Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr κ Rad →
  ∀ (z : Rl.flow.regularPart) (r T : ℝ), 0 < r → ENNReal.ofReal r ≤ Rad z.val →
    ((z : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
    T - ((z : Rl.flow.SpaceTime).time : ℝ) < r ^ 2 →
    Ico ((z : Rl.flow.SpaceTime).time : ℝ) T ⊆
      (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes z →
    T ∉ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes z →
    ∀ x'' : Rl.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
      (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {z} T
        (fun w => Rl.flow.regularPartHeatKernel x'' w)

variable (E) in
/-- **(F1-0) Base points at time `0`** (Bamler III, `Lem_tdrrm` (g), line 4758: "for any
`x'' ∈ 𝒳_{t''}` with `t'' > t' + T*`", including `t'' = 0`). In the setting of
`WeakBckwdsDevSlabWorldlineDeathKernelStatement`, if `K(x'''; x(s)) → 0` as `s ↗ T` for every
`x'''` with `T < 𝔱(x''') < 0`, then also for every `x''` with `T < 𝔱(x'')`.

*Why true.* For `𝔱(x'') < 0` it is the hypothesis. For `𝔱(x'') = 0` fix `s' ∈ (T, 0)`; the
reproduction formula of the metric flow, `ν_{x'';s} = ∫ ν_{w;s} dν_{x'';s'}(w)`, read in a regular
chart at `x(s)`, gives `K(x''; x(s)) = ∫ K(w; x(s)) dν_{x'';s'}(w)`. Each integrand tends to `0`
(the hypothesis, `w` of time `s'`), and they are dominated uniformly in `s < T` by the heat
kernel upper bound `K(w; ·) ≤ C(Y) (s' - T)^{-n/2} e^{C d(w)}` (Bamler HK Thm 7.1, Nash entropy
variation `Prop_NN_variation_bound`, passed to the limit, Bamler II) against the Gaussian
concentration of `ν_{x'';s'}`; dominated convergence along sequences `s_k ↗ T`. Uses only
`Δ`-free inputs. Size: 150–300 (reproduction formula on `ℛ` + kernel bound). -/
def WeakBckwdsDevSlabKernelVanishLaterBaseStatement : Prop :=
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
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (x : Rl.flow.regularPart) (T : ℝ), T < 0 →
    (∀ x''' : Rl.flow.SpaceTime, T < (x'''.time : ℝ) → (x'''.time : ℝ) < 0 →
      (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {x} T
        (fun w => Rl.flow.regularPartHeatKernel x''' w)) →
    ∀ x'' : Rl.flow.SpaceTime, T < (x''.time : ℝ) →
      (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {x} T
        (fun w => Rl.flow.regularPartHeatKernel x'' w)

/-! ## The glue -/

/-- **(F-1) over (F1-R), (F1-D) and (F1-0).** At the point `z = x(σ)` of (F1-R), `z` survives
on `[σ, T)` but not until `T`, with `T - σ < r² ≤ r̃(z)²`; (F1-D) at `z` makes the kernels of
base points of negative time vanish along the worldline of `z`, which is that of `x`; (F1-0)
adds the base points of time `0`. -/
theorem weakBckwdsDevSlabWorldlineDeathKernel_of_children
    (hR : WeakBckwdsDevSlabWorldlineForwardReachStatement.{u} E)
    (hDeath : WeakBckwdsDevSlabRadiusDeathStatement.{u} E)
    (h0 : WeakBckwdsDevSlabKernelVanishLaterBaseStatement.{u} E) :
    WeakBckwdsDevSlabWorldlineDeathKernelStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx T hxT
    hT0 hIco hTS
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat
  obtain ⟨κ, Rad, hRad, σ, r, hσI, hr, hTσ, hσR⟩ :=
    hR n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx T hxT hT0
      hIco hTS
  have hσS : σ ∈ 𝓢.survivalTimes x := hIco hσI
  set z := 𝓢.survivalPoint x σ
  have hzt : ((z : Rl.flow.SpaceTime).time : ℝ) = σ := by
    have hz := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at hz
  have hIcoz : Ico ((z : Rl.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
    intro s hs
    obtain ⟨w, hw⟩ := hIco ⟨by linarith [hs.1, hσI.1], hs.2⟩
    exact (survivesTo_survivalPoint_of_survivesTo hσS hw).mem_survivalTimes
  have hTSz : T ∉ 𝓢.survivalTimes z := fun hT => hTS (thm1560_survivalTimes_subset hσS hT)
  refine h0 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x T hT0 ?_
  intro x''' hx1 hx2
  have hDz := hDeath n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat
    κ Rad hRad z r T hr hσR (by rw [hzt]; exact hσI.2) hT0 (by rw [hzt]; exact hTσ) hIcoz
    hTSz x''' hx1 hx2
  intro ε' hε'
  obtain ⟨δ', hδ', hh⟩ := hDz ε' hε'
  refine ⟨δ', hδ', fun s hsT w hw v hv => ?_⟩
  rw [mem_singleton_iff] at hw
  subst hw
  exact hh s hsT z (mem_singleton z) v (survivesTo_survivalPoint_of_survivesTo hσS hv)

end RicciFlow.Bamler.Structure
