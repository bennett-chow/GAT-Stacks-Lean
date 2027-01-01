/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusNoEarlyDeathProof
import RicciFlow.Bamler.Structure.Thm1569SlabForwardChartLeavesProof

/-! # Theorem 15.69, step (nd-B) of (fw-nd): the flow line stays in the worldline ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 15.69, paragraph "Next, suppose
that `Δ ≥ 3`" (l.5722–5725); `Lem_tdrrm` (a), (g) (l.4743–4760); (15.70) (l.5585–5586).

`Thm1569NoEarlyDeathFlowLineStatement'` (nd-B, `Thm1569SlabRadiusNoEarlyDeathProof.lean`) is
proved here over ONE generic child (`thm1569NoEarlyDeathFlowLine'_of_ode`). The window
`P°(z; r/2, -r²/4, T)` is unscathed only up to `t_d = 𝔱(z) + T` (everything may die at `t_d`:
that is the case (fw-nd) refutes), so no chart reaches past `t_d` and the uniform forward
Picard–Lindelöf `chartGradientFlowUniformForward` (whose `δ < δ₀` needs the chart up to
`𝔱(z) + δ₀`) cannot reach `t_d` by itself. The route is therefore:

* PROVED here, (nB-chart) `thm1569NoEarlyDeathOpenChart'`: the flow-box chart of the proved
  `RegularChart.isChartOver_flowBox` over the slice ball `B(z, 3r/8)` with the OPEN times
  `(𝔱(z) - r²/8, 𝔱(z) + T)` (all of `B(z, r/2)` survives on them by unscathedness); its
  `g_{𝔱(z)}`-ball of radius `r/4` has compact closure.
* PROVED here, (nB-k) `thm1569NoEarlyDeathCurvature'`: `|Rm| ≤ Λ(r)` on the chart ball over
  the whole forward window `[𝔱(z), 𝔱(z) + T)`, `T ≤ r²/8`, `𝔱(z) + 2T ≤ 0` (J703's `(fc-k)` glue
  over the proved `thm1569SlabRadiusFiniteRmDeath'`, with `T` in place of `min(T₀/2, r²/8)`;
  the proved `(fc-k)` itself only reaches `𝔱(z) + T/2`).
* PROVED here, (nB-g) `thm1569NoEarlyDeathGradient'`: `|∇_{g_s} f|_{g_s} ≤ V` on the chart ball
  for `s ∈ [t, t + δ)`, uniformly in the window length `δ ≤ δ₀` (J703's `(fc-g)` proof; the
  proved `(fc-g)` needs the chart up to `t + δ₀` with `δ₀` fixed before the chart).
* OPEN child (nB-ode) `ChartGradientFlowForwardToEndStatement` (generic): a forward solution of
  `β' = -∇_{g_s} F(s, ·)` with `g_{σ}`-speed `≤ V` on `B_{g_σ}(p, ρ)` and `V T < ρ` exists on
  `(σ - ε, σ + T)` up to the OPEN end of the chart and stays in `B_{g_σ}(p, ρ)`.

The glue: the metric comparison `g_{𝔱(z)} ≤ e^{2K(s - 𝔱(z))} g_s` (proved
`ricciFlowMetricShrink` with `ricci_upper_of_curvDerivNorm_le`, `K = n² max(Λ, 0) + 1`) turns
(nB-g) into the `g_{𝔱(z)}`-speed bound `V' = e^{Kδ₀} V`; with `T₂ = min(δ₀, r/(8V'))`,
`δ₀ = min(r²/8, -b/2)`, (nB-ode) gives the chart solution, `thm1569IsFlowLine_of_chartCurve`
reads it as a flow line, and for `t ∈ [𝔱(z), t_d)` the point `γ(t) = c(β t, t)` is the
survivor at `t` of `c(β t, 𝔱(z)) ∈ B(z, r/4)` (`sliceEDist_le`, `survivesTo_chart_of_mem_times`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (nB-ode): forward gradient flow up to the open end of the chart** (generic). Let
`ρ, V, T > 0` with `V T < ρ`. If `g` is locally smooth on `[σ - ε₀, σ + T']` for every
`T' ∈ (0, T)`, `F` is jointly smooth on `(σ - ε₀, σ + T) × M`, `B_{g_σ}(p, ρ)` has compact
closure and `|∇_{g_s} F(s, ·)|_{g_σ} ≤ V` on that ball for `s ∈ [σ, σ + T)`, then a solution of
`β' = -∇_{g_s} F(s, ·)` with `β σ = p` exists on `(σ - ε, σ + T)` for some `ε > 0`, and
`β s ∈ B_{g_σ}(p, ρ)` for `s ∈ [σ, σ + T)`.

*Why true.* While the solution stays in the ball its `g_σ`-speed is `≤ V`, so
`d_{g_σ}(p, β s) ≤ V (s - σ) < V T < ρ` (first exit, as in the proved
`riemannianSpeedConfinement_of_lengthBound`). For `T' < T` the solution on `[σ, σ + T']` stays in
the compact `{d_{g_σ}(p, ·) ≤ V T'} ∩ closure B(p, ρ)`, on which the smooth field has a uniform
local existence time over `[σ, σ + T']` (`timeDepUniformLocalFlow_of_nhds`, proved), so it
continues to `σ + T'` (the forward twin of `timeDepBackwardChain`); `T' ↗ T` and uniqueness on
the Hausdorff `M` give one solution on `[σ, σ + T)`, and local existence at `σ` (`σ - ε₀ < σ`)
gives the backward `ε`. The difference from `chartGradientFlowUniform` is only that the end
`σ + T` is open (no smoothness there). Est. 150–250 lines. -/
def ChartGradientFlowForwardToEndStatement : Prop :=
  ∀ ρ V T : ℝ, 0 < ρ → 0 < V → 0 < T → V * T < ρ →
    ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
      (σ ε₀ : ℝ), 0 < ε₀ →
      (∀ T' ∈ Ioo (0 : ℝ) T, MetricFamilyLocallySmoothOn g (σ - ε₀) (σ + T')) →
      ∀ F : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
        (Ioo (σ - ε₀) (σ + T) ×ˢ univ) →
      ∀ p : M, IsCompact (closure (riemannianBallOf (g σ) p ρ)) →
      (∀ s ∈ Ico σ (σ + T), ∀ q ∈ riemannianBallOf (g σ) p ρ,
        (g σ).inner q (gradientFun (g s) (F s) q) (gradientFun (g s) (F s) q) ≤ V ^ 2) →
      ∃ ε > 0, ∃ β : ℝ → M, β σ = p ∧
        (∀ s ∈ Ioo (σ - ε) (σ + T), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g s) (F s) (β s)))) ∧
        ∀ s ∈ Ico σ (σ + T), β s ∈ riemannianBallOf (g σ) p ρ

variable (E) in
/-- **(nB-k): the curvature bound over the whole forward window** (Bamler III
`Lem_tdrrm` (a), (g), TeX l.4743–4760, Bamler II Theorem 9.24). For each `r > 0` one `Λ` such
that: for every regular `z` with `r̃(z) ≥ r`, every `T ∈ (0, r²/8]` with `𝔱(z) + 2T ≤ 0` and
`P°(z; r/2, -r²/4, T)` unscathed, and every `n`-dimensional regular chart `c` through
`z = c(p, 𝔱(z))` with `[𝔱(z), 𝔱(z) + T) ⊆ int c.times`, one has `|Rm_{g_s}|(q) ≤ Λ` for
`q ∈ B_{g_{𝔱(z)}}(p, r/4)` and `s ∈ [𝔱(z), 𝔱(z) + T)`.

*Why true.* The `(fc-k)` argument verbatim with `T` in place of `δ₁ = min(T₀/2, r²/8)`:
`Λ = (3r/4)⁻²`; Theorem 9.24 at `r' = 3r/4 < r ≤ r̃(z)` (with its death clause, as kept by
`thm1560SlabRadiusFiniteUnscathed`) gives `T* ∈ (0, r'²]` with `|Rm| ≤ r'⁻²` on
`P°(z; r', -r'², T*)`, and if `T* < r'²`, `𝔱(z) + T* < 0`, death of `z` at `𝔱(z) + T*`. If
`T* < T`, then `2T* < r²/4 < r'²` and `2T* < -𝔱(z)`, so `z` dies at `𝔱(z) + T*`,
against `z ∈ B(z, r/2)` surviving to every time of `(𝔱(z) - r²/4, 𝔱(z) + T)`. So `T* ≥ T`, and
the chart point `c(q, s)` lies in `P°(z; r', -r'², T*)` (`sliceEDist_le`,
`survivesTo_chart_of_mem_times`) as in `thm1569SlabChartCurvatureBound'_of_children`.
Proved below (`thm1569NoEarlyDeathCurvature'`). -/
def Thm1569NoEarlyDeathCurvatureStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
          ∀ r : ℝ, 0 < r → ∃ Λ : ℝ,
            ∀ z : R.flow.regularPart, ENNReal.ofReal r ≤ Rad z →
              ∀ T : ℝ, 0 < T → T ≤ r ^ 2 / 8 → ((z : R.flow.SpaceTime).time : ℝ) + 2 * T ≤ 0 →
              (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2)
                ((r / 2) ^ 2) T →
              ∀ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n →
                Ico ((z : R.flow.SpaceTime).time : ℝ) ((z : R.flow.SpaceTime).time + T) ⊆
                  interior c.times →
                (∀ h : ((z : R.flow.SpaceTime).time : ℝ) ∈ c.times,
                  c.toSpaceTime (p, ⟨(z : R.flow.SpaceTime).time, h⟩) = z) →
                ∀ s ∈ Ico ((z : R.flow.SpaceTime).time : ℝ) ((z : R.flow.SpaceTime).time + T),
                  ∀ q ∈ riemannianBallOf (c.metric (z : R.flow.SpaceTime).time) p (r / 4),
                    curvDerivNorm 0 (c.metric s) q ≤ Λ

variable (E) in
/-- **(nB-g): the forward speed bound for `∇f`, uniform in the window length** (Bamler III
(15.70), TeX l.5585–5586, and `∂_𝔱 f = |∇f|²`). For `ρ, δ₀ > 0`, a window `a ≤ 𝔱 ≤ b < 0` with
`δ₀ ≤ -b/2` and a level `F₀` there is `V > 0` such that for every regular chart `c`, `p`,
`t ∈ [a, b]` and `δ ∈ (0, δ₀]` with `[t, t + δ) ⊆ int c.times` and `f(c(p, t)) ≤ F₀`:
`|∇_{g_s} f(·, s)|²_{g_s} ≤ V²` on `B_{g_t}(p, ρ)` for `s ∈ [t, t + δ)`.

*Why true.* The `(fc-g)` argument, which never uses chart times beyond `s`: `τ|∇f|² ≤ f - W` at
negative interior chart times, `2√τ √(f - W)` is `1`-Lipschitz for `d_{g_t}`, so
`f(·, t) - W ≤ S² = (√(F₀ - W)₊ + ρ/(2√(-b)))²` on the ball; forward Grönwall at a fixed `q`
(`h' = |∇f|² ≤ h/τ_s ≤ 2h/(-b)`, `τ_s ≥ -b/2`) gives `h(s) ≤ e S²`, so
`|∇f|²_{g_s} ≤ 2e S²/(-b)`, independent of `δ`. Proved below (`thm1569NoEarlyDeathGradient'`). -/
def Thm1569NoEarlyDeathGradientStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
          (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∀ ρ δ₀ : ℝ, 0 < ρ → 0 < δ₀ → ∀ a b F₀ : ℝ, b < 0 → δ₀ ≤ -b / 2 →
            ∃ V : ℝ, 0 < V ∧
            ∀ (c : R.flow.RegularChart) (p : c.Carrier) (t δ : ℝ), a ≤ t → t ≤ b →
              0 < δ → δ ≤ δ₀ → Ico t (t + δ) ⊆ interior c.times →
              (∀ h : t ∈ c.times, thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, h⟩)) ≤ F₀) →
              ∀ s ∈ Ico t (t + δ), ∀ q ∈ riemannianBallOf (c.metric t) p ρ,
                (c.metric s).inner q
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
                  (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q) ≤
                  V ^ 2

/-! ## (nB-k) and (nB-g): proved, by the (fc-k) and (fc-g) arguments over the whole window -/

/-- **(nB-k) proved**: J703's (fc-k) glue with the window `T` in place of `min(T₀/2, r²/8)`,
over the proved (fc-k-i) `thm1569SlabRadiusFiniteRmDeath'`. If the height `T*` of Theorem 9.24 at
`3r/4` were `< T`, then `2T* < min((3r/4)², -𝔱(z))` and `z` would die at `𝔱(z) + T*`, against the
window. So `T* ≥ T` and the chart point lies in `P°(z; 3r/4, -(3r/4)², T*)`. -/
theorem thm1569NoEarlyDeathCurvature' {n Δ : ℕ} :
    Thm1569NoEarlyDeathCurvatureStatement'.{u} E n Δ := by
  intro _ _ _ _ Y Z hlim φ R C hZ _ hI hIn hcompat ψ Rad hRad r hr
  refine ⟨((3 * r / 4) ^ 2)⁻¹, fun z hzr T₀ hT₀ hT₀r hzT hU c p _ hint hp s hs q hq => ?_⟩
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr' : 0 < 3 * r / 4 := by positivity
  have h34 : (3 * r / 4) ^ 2 = 9 * r ^ 2 / 16 := by ring
  have hxt : S.time z = t := rfl
  have ht0 : S.time z < 0 := by rw [hxt]; linarith
  have hr'L : ENNReal.ofReal (3 * r / 4) < Rad z.val :=
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)).trans_le hzr
  obtain ⟨T, hT0, hRm, hdeath⟩ := thm1569SlabRadiusFiniteRmDeath' (E := E) Y Z hlim φ R C hZ hI
    hIn hcompat ψ Rad hRad z ht0 (3 * r / 4) hr' hr'L
  -- `T ≥ T₀`: otherwise `z` dies at `𝔱(z) + T`
  have hTδ : T₀ ≤ T := by
    by_contra hlt
    push Not at hlt
    have hm : T < min ((3 * r / 4) ^ 2) (-S.time z) / 2 := by
      have h1 : 2 * T < (3 * r / 4) ^ 2 := by rw [h34]; linarith
      have h2 : 2 * T < -S.time z := by rw [hxt]; linarith
      have := lt_min h1 h2
      linarith
    have hz : z ∈ S.openParabolicNbhd z (3 * r / 4) ((3 * r / 4) ^ 2) T := by
      have hp2 : 0 < (3 * r / 4) ^ 2 := pow_pos hr' 2
      refine ⟨S.mem_parabolicNbhd.2 ⟨z, S.mem_sliceBall_self hr', S.time z,
        ⟨by linarith, by linarith⟩, S.survivesTo_self z⟩, ?_⟩
      rw [mem_ofPred_eq]
      exact ⟨by linarith, by linarith⟩
    refine hdeath hm z hz ?_
    refine hU.2 z (S.mem_sliceBall_self (by positivity)) ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [sq_nonneg (r / 2)]
    · linarith
    · have h0 : ∀ u : ℝ, u ≤ 0 → u ∈ R.times := fun u h => by rw [hZ.2.1]; exact h
      exact h0 _ (by rw [hxt]; linarith)
  -- the chart, restricted to its open times, is an atlas chart of `ℛ`
  set c' := c.toRegularPartChart with hc'_def
  have hφ : c' ∈ S.atlas := ⟨c, rfl⟩
  have hopen : ∀ u ∈ Ico t (t + T₀), u ∈ c'.times := fun u hu =>
    ⟨interior_subset (hint hu),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint hu))⟩
  have htc : t ∈ c'.times := hopen t ⟨le_rfl, by linarith⟩
  have hsc : s ∈ c'.times := hopen s hs
  have hpx : c' (p, ⟨t, htc⟩) = z := Subtype.ext (hp htc.1)
  have hyt : S.time (c' (q, ⟨t, htc⟩)) = t := S.time_chart_apply _ _
  have hzt : S.time (c' (q, ⟨s, hsc⟩)) = s := S.time_chart_apply _ _
  refine hRm c' hφ (q, ⟨s, hsc⟩) ⟨?_, ?_⟩
  · rw [S.mem_parabolicNbhd]
    refine ⟨c' (q, ⟨t, htc⟩), ⟨hyt.trans hxt.symm, ?_⟩, s,
      ⟨by rw [hxt]; nlinarith [hs.1], by rw [hxt]; linarith [hs.2]⟩,
      RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ q htc hsc⟩
    calc S.sliceEDist (S.time z) z (c' (q, ⟨t, htc⟩))
        = S.sliceEDist t (c' (p, ⟨t, htc⟩)) (c' (q, ⟨t, htc⟩)) := by rw [hpx, hxt]
      _ ≤ riemannianEDistOf (c'.metric t) p q := S.sliceEDist_le hφ p q ⟨t, htc⟩ rfl
      _ < ENNReal.ofReal (r / 4) := hq
      _ ≤ ENNReal.ofReal (3 * r / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [mem_ofPred_eq, hzt, hxt]
    exact ⟨by nlinarith [hs.1], by linarith [hs.2]⟩

/-- **(nB-g) proved**: J703's (fc-g) proof, which reads the chart only on `[t, s]`, with the
window `[t, t + δ)`, `δ ≤ δ₀ ≤ -b/2`; the constant `V = 3S/√(-b) + 1` does not depend on `δ`. -/
theorem thm1569NoEarlyDeathGradient' {n Δ : ℕ} :
    Thm1569NoEarlyDeathGradientStatement'.{u} E n Δ := by
  intro _ hn hCS h3Δ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc _hKI _hI _hIn _hcompat
    ρ δ₀ hρ hδ₀ a b F₀ hb hδb
  have hT : R.times = Iic 0 := hZ.2.1
  have hb0 : 0 < -b := by linarith
  have hsb : 0 < Real.sqrt (-b) := Real.sqrt_pos.2 hb0
  have hS0 : 0 ≤ Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) := by positivity
  refine ⟨3 * (Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b))) / Real.sqrt (-b) + 1,
    by positivity, ?_⟩
  intro c p t δ _hat htb hδ hδδ₀ hwin hF s hs q hq
  set S : ℝ := Real.sqrt (max (F₀ - W) 0) + ρ / (2 * Real.sqrt (-b)) with hSdef
  have ht0 : t < 0 := by linarith
  have htI : t ∈ interior c.times := hwin ⟨le_rfl, by linarith⟩
  have hsI : s ∈ interior c.times := hwin hs
  have hsb2 : -b / 2 ≤ -s := by linarith [hs.2]
  have hs0 : s < 0 := by linarith
  -- `τ|∇f|² ≤ f - W` at every negative interior chart time
  have hGS := fun (u : ℝ) (hu : u ∈ interior c.times) (hu0 : u < 0) (y : c.Carrier) =>
    thm1569PotentialGradientSqBound' (E := E) lem222ScalarNonneg hn hCS h3Δ Y Z hlim φ R C hZ hWS
      x₀ hx₀ W hCB hsol hsc c u hu hu0 y
  have hdim : c.dim = n :=
    (lem222_regularChart_dim_and_scalar_nonneg hlim hZ c (interior_subset hsI) hs0 p).1.trans hn
  -- spatial bound at time `t`
  have hftsm := thm1569_potential_slice_contMDiff hT n x₀ c htI (by rw [hx₀]; exact ht0)
  have hL' := riemannianSqrtPotentialLipschitz c.dim c.Carrier (c.metric t) _ hftsm (-t) W
    (by linarith) (fun y => hGS t htI ht0 y) q p
  rw [RicciFlow.Analysis.Heat.SmoothKernel.riemannianEDistOf_comm_local] at hL'
  have hFp := hF (interior_subset htI)
  have hst0 : 0 < Real.sqrt (-t) := Real.sqrt_pos.2 (by linarith)
  have hlt : 2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
      2 * Real.sqrt (-t) *
        Real.sqrt (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W)
        + ρ := by
    have h1 := hL'.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hq)
    rw [← ENNReal.ofReal_add (by positivity) hρ.le] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  have hFq0 := (mul_nonneg (by linarith : (0 : ℝ) ≤ -t)
    (metric_inner_self_nonneg _ _ _)).trans (hGS t htI ht0 q)
  have hsqp : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) ≤
      Real.sqrt (max (F₀ - W) 0) :=
    Real.sqrt_le_sqrt (le_max_of_le_left (by linarith))
  have hρt : ρ / (2 * Real.sqrt (-t)) ≤ ρ / (2 * Real.sqrt (-b)) :=
    div_le_div_of_nonneg_left hρ.le (by positivity) (by gcongr)
  have hsq : Real.sqrt
      (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) ≤ S := by
    have h2 : Real.sqrt
        (thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W) <
        Real.sqrt
          (thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset htI⟩)) - W) +
          ρ / (2 * Real.sqrt (-t)) := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hFqS : thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W ≤
      S ^ 2 := by
    rw [← Real.sq_sqrt (sub_nonneg.2 (sub_nonneg.1 hFq0))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  -- forward Grönwall for `h(σ) = f(q, σ) - W` on `[t, s]`
  have hIcc : ∀ u ∈ Icc t s, u ∈ interior c.times := fun u hu =>
    hwin ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩
  have hcvu : ∀ u (hu : u ∈ c.times), c.chartValue (thm1569Potential R.flow n x₀) u =
      fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨u, hu⟩)) := fun u hu =>
    funext fun y => c.chartValue_of_mem _ hu y
  have hD : ∀ u ∈ Icc t s, HasDerivAt
      (fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q - W)
      ((c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)) u := by
    intro u hu
    rw [hcvu u (interior_subset (hIcc u hu))]
    exact (thm1569PotentialTimeDeriv n R hT x₀ hx₀ hsol c hdim u (hIcc u hu)
      (by linarith [hu.2]) q).sub_const W
  have hbound : ∀ u ∈ Icc t s,
      (c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q) ≤
      2 / (-b) * (c.chartValue (thm1569Potential R.flow n x₀) u q - W) := by
    intro u hu
    have huI := hIcc u hu
    have hu0 : u < 0 := by linarith [hu.2]
    have hub : -b / 2 ≤ -u := by linarith [hu.2]
    rw [hcvu u (interior_subset huI)]
    beta_reduce
    have hG := hGS u huI hu0 q
    have hG0 := metric_inner_self_nonneg (c.metric u) q (gradientFun (c.metric u)
      (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨u, interior_subset huI⟩))) q)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_right hub hG0]
  have hgr := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun σ => c.chartValue (thm1569Potential R.flow n x₀) σ q - W)
    (f' := fun u => (c.metric u).inner q
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q)
        (gradientFun (c.metric u) (c.chartValue (thm1569Potential R.flow n x₀) u) q))
    (δ := c.chartValue (thm1569Potential R.flow n x₀) t q - W) (K := 2 / (-b)) (ε := 0)
    (fun u hu => (hD u hu).continuousAt.continuousWithinAt) ?_ le_rfl
    (fun u hu => by rw [add_zero]; exact hbound u (Ico_subset_Icc_self hu))
    s (right_mem_Icc.2 hs.1)
  swap
  · intro u hu r hr
    simpa only [slope_def_module, smul_eq_mul] using
      (hD u (Ico_subset_Icc_self hu)).hasDerivWithinAt.liminf_right_slope_le hr
  rw [gronwallBound_ε0] at hgr
  have hexp : Real.exp (2 / (-b) * (s - t)) ≤ 3 := by
    have h1 : 2 / (-b) * (s - t) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hb0]
      linarith [hs.2]
    calc Real.exp (2 / (-b) * (s - t)) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [c.chartValue_of_mem _ (interior_subset htI)] at hgr
  have ht0' : 0 ≤ thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset htI⟩)) - W :=
    hFq0
  have hhs : c.chartValue (thm1569Potential R.flow n x₀) s q - W ≤ 3 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hexp ht0'
    linarith
  -- the gradient at time `s`
  rw [hcvu s (interior_subset hsI)] at hhs ⊢
  beta_reduce at hhs
  have hGs := hGS s hsI hs0 q
  have hG0 := metric_inner_self_nonneg (c.metric s) q (gradientFun (c.metric s)
    (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
  have hbG : -b * (c.metric s).inner q
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      (gradientFun (c.metric s)
        (fun y => thm1569Potential R.flow n x₀ (c.toSpaceTime (y, ⟨s, interior_subset hsI⟩))) q)
      ≤ 9 * S ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsb2 hG0, sq_nonneg S]
  have hSn : 0 ≤ 3 * S / Real.sqrt (-b) := by positivity
  calc _ ≤ 9 * S ^ 2 / (-b) := by
        rw [le_div_iff₀ hb0]
        linarith
    _ = (3 * S / Real.sqrt (-b)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hb0.le]
        ring
    _ ≤ (3 * S / Real.sqrt (-b) + 1) ^ 2 := by nlinarith

/-! ## (nB-chart): the flow-box chart over the open forward window (proved) -/

/-- **(nB-chart) the chart over the open window** (Bamler III `Lem_tdrrm` (a), TeX l.4743–4745).
If `P°(z; r/2, -r²/4, T)` is unscathed and `𝔱(z) + T ≤ 0`, the flow-box chart over the slice ball
`B(z, 3r/8)` with times `(𝔱(z) - r²/8, 𝔱(z) + T)` (proved `RegularChart.isChartOver_flowBox`,
fed with the closed `P(z; 3r/8, -r²/8, T/2)` for compactness and with the open window for
survival) is an `n`-dimensional regular chart `c ∋ (p, 𝔱(z))` with
`(𝔱(z) - r²/8, 𝔱(z) + T) ⊆ int c.times` and compact closure of `B_{g_{𝔱(z)}}(p, r/4)`. -/
theorem thm1569NoEarlyDeathOpenChart' {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {r T : ℝ} (hr : 0 < r) (hT0 : 0 < T) (z : R.flow.regularPart)
    (hzT : ((z : R.flow.SpaceTime).time : ℝ) + T ≤ 0)
    (hU : (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed z (r / 2) ((r / 2) ^ 2) T) :
    ∃ (c : R.flow.RegularChart) (p : c.Carrier), c.dim = n ∧
      Ioo (((z : R.flow.SpaceTime).time : ℝ) - r ^ 2 / 8)
        (((z : R.flow.SpaceTime).time : ℝ) + T) ⊆ interior c.times ∧
      (∀ h : ((z : R.flow.SpaceTime).time : ℝ) ∈ c.times,
        c.toSpaceTime (p, ⟨(z : R.flow.SpaceTime).time, h⟩) = z) ∧
      IsCompact (closure (riemannianBallOf (c.metric (z : R.flow.SpaceTime).time) p (r / 4))) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hRt : R.times = Iic 0 := hZ.2.1
  have hsq : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
  set σ : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with hσ
  have hU' : (R.flow.regularPartSpacetime hI hIn hcompat).IsUnscathed z (3 * r / 8)
      (r ^ 2 / 8) (T / 2) :=
    hU.isUnscathed (by linarith) (by rw [hsq]; linarith) (by linarith)
  set J : Set ℝ := Ioo (σ - r ^ 2 / 8) (σ + T) ∩ R.times with hJ
  have hJo : ∀ s ∈ J, J ∈ 𝓝[R.times] s := fun s hs =>
    mem_nhdsWithin.2 ⟨_, isOpen_Ioo, hs.1, subset_rfl⟩
  have hσJ : σ ∈ J := ⟨⟨by linarith, by linarith⟩, (z : R.flow.SpaceTime).time.2⟩
  have hsurv : ∀ y ∈ (R.flow.regularPartSpacetime hI hIn hcompat).sliceBall z (3 * r / 8),
      J ⊆ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes y := fun y hy s hs =>
    hU.2 y ((R.flow.regularPartSpacetime hI hIn hcompat).sliceBall_mono z (by linarith) hy)
      ⟨⟨show σ - (r / 2) ^ 2 < s by rw [hsq]; linarith [hs.1.1], hs.1.2⟩, hs.2⟩
  obtain ⟨m, x₀, hx₀⟩ := SliceManifold.exists_val_eq z
  obtain ⟨c, y, hc, hcJ⟩ : ∃ (c : R.flow.RegularChart) (y : c.Carrier),
      c.IsChartOver hI hIn hcompat y z (3 * r / 8) (r ^ 2 / 8) (T / 2) ∧ c.times = J :=
    ⟨_, _, RegularChart.isChartOver_flowBox hI hIn hcompat z
      (by positivity : (0 : ℝ) < 3 * r / 8) hU' (ordConnected_Ioo.inter hI) inter_subset_right
      hJo hσJ (hJo σ hσJ) (fun s hs => ⟨⟨hs.1.1, by linarith [hs.1.2]⟩, hs.2⟩) hsurv hx₀, rfl⟩
  refine ⟨c, y, ?_, ?_, fun _ => hc.apply_eq, hc.isCompact_closure _ (by linarith)⟩
  · rw [← hn]
    refine thm1569_regularChart_dim_eq hlim hZ hWS c (y, ⟨_, hc.time_mem⟩) ?_ ?_
    · rw [hc.apply_eq]; exact z.2
    · rw [hc.apply_eq]; linarith
  · refine interior_maximal (fun u hu => ?_) isOpen_Ioo
    rw [hcJ]
    refine ⟨hu, ?_⟩
    rw [hRt]
    exact mem_Iic.2 (by linarith [hu.2])

/-! ## Glue -/

/-- **(nd-B) over (nB-ode), (nB-k) and (nB-g)**, with (nB-chart) proved above. `δ₀ =
min(r²/8, -b/2)`, `K = n² max(Λ, 0) + 1`, `V' = e^{Kδ₀} V`, `T₂ = min(δ₀, r/(8V'))`. -/
theorem thm1569NoEarlyDeathFlowLine'_of_children {n Δ : ℕ}
    (hode : ChartGradientFlowForwardToEndStatement.{u})
    (hk : Thm1569NoEarlyDeathCurvatureStatement'.{u} E n Δ)
    (hg : Thm1569NoEarlyDeathGradientStatement'.{u} E n Δ) :
    Thm1569NoEarlyDeathFlowLineStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hKI hI hIn hcompat ψ Rad hRad
    r hr a b F₀ hb
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨Λ, hΛ⟩ := hk hn hCS h3 Y Z hlim φ R C hZ hWS hI hIn hcompat ψ Rad hRad r hr
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set δ₀ : ℝ := min (r ^ 2 / 8) (-b / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by positivity) (by linarith)
  have hδ₀r : δ₀ ≤ r ^ 2 / 8 := min_le_left _ _
  have hδ₀b : δ₀ ≤ -b / 2 := min_le_right _ _
  obtain ⟨V, hV, hG⟩ := hg hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hKI hI hIn
    hcompat (r / 4) δ₀ (by positivity) hδ₀0 a b F₀ hb hδ₀b
  set K : ℝ := (n : ℝ) ^ 2 * max Λ 0 + 1 with hK_def
  have hΛ0 : 0 ≤ max Λ 0 := le_max_right _ _
  have hK0 : 0 < K := by positivity
  set V' : ℝ := Real.exp (K * δ₀) * V with hV'_def
  have hV'0 : 0 < V' := by positivity
  refine ⟨min δ₀ (r / (8 * V')), lt_min hδ₀0 (by positivity),
    fun z hza hzb hzr hzf T hT0 hT₂ hU => ?_⟩
  have hTδ : T < δ₀ := lt_of_lt_of_le hT₂ (min_le_left _ _)
  have hTV : T < r / (8 * V') := lt_of_lt_of_le hT₂ (min_le_right _ _)
  set σ : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with hσ
  have hσT : σ + T < 0 := by linarith
  obtain ⟨c, p, hdim, hint, hp, hcpt⟩ :=
    thm1569NoEarlyDeathOpenChart' hn hlim hZ hWS hI hIn hcompat hr hT0 z hσT.le hU
  have hint0 : interior c.times ⊆ Iio 0 := by
    have h := interior_mono (c.times_subset.trans hT.le)
    rwa [interior_Iic] at h
  have hIco : Ico σ (σ + T) ⊆ interior c.times := fun u hu =>
    hint ⟨by linarith [hu.1], hu.2⟩
  -- the `g_σ`-speed bound
  have hspeed : ∀ s ∈ Ico σ (σ + T), ∀ q ∈ riemannianBallOf (c.metric σ) p (r / 4),
      (c.metric σ).inner q
        (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q)
        (gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q) ≤
        V' ^ 2 := by
    intro s hs q hq
    have hcurv := hΛ z hzr T hT0 (by linarith) (by linarith) hU c p hdim hIco hp
    have hgrad := hG c p σ T hza hzb hT0 hTδ.le hIco (fun h => by rw [hp h]; exact hzf) s hs q hq
    have hst : Icc σ s ⊆ c.times := fun u hu =>
      interior_subset (hIco ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩)
    have hd : (c.dim : ℝ) = n := by exact_mod_cast hdim
    set w := gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) q
    have hshr := ricciFlowMetricShrink c.dim c.metric c.times c.isRicciFlowOn σ s hs.1 hst K q
      (fun u hu v => by
        have h1 := ricci_upper_of_curvDerivNorm_le (c.metric u) q
          ((hcurv u ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩ q hq).trans (le_max_left Λ 0)) v
        rw [hd] at h1
        have hg0 : 0 ≤ (c.metric u).inner q v v := by
          rcases eq_or_ne v 0 with h0 | h0
          · rw [h0]; simp
          · exact ((c.metric u).pos q v h0).le
        have hle : (n : ℝ) ^ 2 * max Λ 0 ≤ K := by rw [hK_def]; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hle hg0)) w
    have hnn : 0 ≤ (c.metric s).inner q w w := by
      rcases eq_or_ne w 0 with h0 | h0
      · rw [h0]; simp
      · exact ((c.metric s).pos q w h0).le
    have hexp : Real.exp (2 * K * (s - σ)) ≤ Real.exp (K * δ₀) ^ 2 := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h' : s - σ ≤ δ₀ := by linarith [hs.2]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h' hK0.le]
    calc (c.metric σ).inner q w w ≤ Real.exp (2 * K * (s - σ)) * (c.metric s).inner q w w :=
          hshr
      _ ≤ Real.exp (K * δ₀) ^ 2 * V ^ 2 := by gcongr
      _ = V' ^ 2 := by rw [hV'_def]; ring
  -- smoothness of the metric and the potential up to the open end
  set ε₀ : ℝ := r ^ 2 / 16 with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hO : Ioo (σ - ε₀) (σ + T) ⊆ interior c.times :=
    (Ioo_subset_Ioo_left (by linarith)).trans hint
  have hsm : ∀ T' ∈ Ioo (0 : ℝ) T, MetricFamilyLocallySmoothOn c.metric (σ - ε₀) (σ + T') :=
    fun T' hT' => c.isRicciFlowOn.locallySmooth _
      (interior_subset (hint ⟨by linarith, by linarith [hT'.1, hT'.2]⟩)) _
      (interior_subset (hint ⟨by linarith [hT'.1], by linarith [hT'.2]⟩)) (by linarith [hT'.1])
  have hk' : ∀ s ∈ interior c.times, s ∈ c.kernelTimes x₀.time := fun s hs =>
    thm1569_mem_kernelTimes hT x₀ c hs (by rw [hx₀]; exact hint0 hs)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun w : ℝ × c.Carrier => c.chartValue (thm1569Potential R.flow n x₀) w.1 w.2)
      (Ioo (σ - ε₀) (σ + T) ×ˢ univ) := by
    refine contMDiffOn_of_locally_contMDiffOn fun w hw => ?_
    obtain ⟨T', hT'1, hT'2⟩ := exists_between hw.1.2
    have ha : σ - ε₀ ∈ interior c.times := hint ⟨by linarith, by linarith⟩
    have hb' : T' ∈ interior c.times := hint ⟨by linarith [hw.1.1], hT'2⟩
    refine ⟨Iio T' ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hT'1, mem_univ _⟩, ?_⟩
    refine (thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hk' _ ha) (hk' _ hb')
      (by linarith [hw.1.1]) fun s hs => thm1569_mem_openTimes
        (hint ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mono ?_
    rintro ⟨s, q⟩ ⟨⟨hs1, -⟩, hs2, -⟩
    exact ⟨⟨hs1.1, hs2⟩, mem_univ _⟩
  -- the chart solution
  have hVT : V' * T < r / 4 := by
    have h1 : V' * T < V' * (r / (8 * V')) := mul_lt_mul_of_pos_left hTV hV'0
    have h2 : V' * (r / (8 * V')) = r / 8 := by field_simp
    linarith
  obtain ⟨ε, hε, β, hβ0, hβ, hβB⟩ := hode (r / 4) V' T (by positivity) hV'0 hT0 hVT c.dim
    c.Carrier c.metric σ ε₀ hε₀0 hsm (c.chartValue (thm1569Potential R.flow n x₀)) hF p hcpt
    hspeed
  have hε'0 : 0 < min ε ε₀ := lt_min hε hε₀0
  have hKO : Ioo (σ - min ε ε₀) (σ + T) ⊆ interior c.times :=
    (Ioo_subset_Ioo_left (by linarith [min_le_right ε ε₀])).trans hO
  have hKs : Ioo (σ - min ε ε₀) (σ + T) ⊆ Iio 0 := hKO.trans hint0
  obtain ⟨γ, hγ, hfl⟩ := thm1569IsFlowLine_of_chartCurve hT hcompat n hx₀ c isOpen_Ioo hKO hKs
    (β := β) (fun s hs => hβ s (Ioo_subset_Ioo_left (by linarith [min_le_left ε ε₀]) hs))
    (z : R.flow.SpaceTime)
  have hσc : σ ∈ interior c.times := hint ⟨by linarith, by linarith⟩
  refine ⟨min ε ε₀, hε'0, γ, ?_, hfl, fun t ht => ?_⟩
  · rw [hγ σ (interior_subset hσc), hβ0]
    exact hp _
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set c' := c.toRegularPartChart with hc'_def
  have hφ : c' ∈ S.atlas := ⟨c, rfl⟩
  have htc : t ∈ c'.times := thm1569_mem_openTimes (hIco ht)
  have hσc' : σ ∈ c'.times := thm1569_mem_openTimes hσc
  have hpx : c' (p, ⟨σ, hσc'⟩) = z := Subtype.ext (hp hσc'.1)
  have hxt : S.time z = σ := rfl
  refine ⟨c' (β t, ⟨σ, hσc'⟩), ⟨(S.time_chart_apply _ _).trans hxt.symm, ?_⟩,
    c' (β t, ⟨t, htc⟩), RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ (β t) hσc' htc, ?_⟩
  · calc S.sliceEDist (S.time z) z (c' (β t, ⟨σ, hσc'⟩))
        = S.sliceEDist σ (c' (p, ⟨σ, hσc'⟩)) (c' (β t, ⟨σ, hσc'⟩)) := by rw [hpx, hxt]
      _ ≤ riemannianEDistOf (c'.metric σ) p (β t) := S.sliceEDist_le hφ p (β t) ⟨σ, hσc'⟩ rfl
      _ < ENNReal.ofReal (r / 4) := hβB t ht
  · rw [hγ t htc.1]
    rfl

/-- **(nd-B) over (nB-ode) alone**: (nB-k) and (nB-g) are proved above. -/
theorem thm1569NoEarlyDeathFlowLine'_of_ode {n Δ : ℕ}
    (hode : ChartGradientFlowForwardToEndStatement.{u}) :
    Thm1569NoEarlyDeathFlowLineStatement'.{u} E n Δ :=
  thm1569NoEarlyDeathFlowLine'_of_children hode thm1569NoEarlyDeathCurvature'
    thm1569NoEarlyDeathGradient'

/-- **(fw-nd) over (nd-A), (nB-ode) and (nd-C).** -/
theorem thm1569SlabRadiusNoEarlyDeath'_of_ode {n Δ : ℕ}
    (hA : Thm1569NoEarlyDeathDecayStatement.{u} E)
    (hode : ChartGradientFlowForwardToEndStatement.{u})
    (hC : Thm1569NoEarlyDeathKernelStatement'.{u} E n Δ) :
    Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ :=
  thm1569SlabRadiusNoEarlyDeath'_of_children hA (thm1569NoEarlyDeathFlowLine'_of_ode hode) hC

end RicciFlow.Bamler.Structure
