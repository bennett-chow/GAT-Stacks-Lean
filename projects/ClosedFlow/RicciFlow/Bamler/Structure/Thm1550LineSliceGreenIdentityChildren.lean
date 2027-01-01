/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenBoundChildren
import RicciFlow.Bamler.Structure.Thm1550LineSliceContinuityProof

/-! # Theorem 15.50 (v): generic children of the slice Green identity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. `Thm1550LineSliceGreenIdentityStatement` (`Thm1550LineSliceGreenBoundChildren.lean`)
is proved in `Thm1550LineSliceGreenIdentityProof.lean` over the three generic statements of this
file, which concern one time slice `ℛ_s` of the regular part of a metric flow with compatible
regular charts:

* `Thm1550SliceGreenZeroStatement`: Green's identity on `ℛ_s` against `dν_{x;s} = K dg_s`,
  `∫ ⟨∇Φ, ∇Y⟩ / K dν = ∫_{ℛ_s} ⟨∇Φ, ∇Y⟩ dg_s = -∫ Φ ΔY dg_s = 0` for `Φ` smooth, compactly
  supported in `ℛ_s` and `0` where `K < ε`, and `Y` smooth with `∇²Y = 0`.
* `Thm1550SlicePairingContinuousStatement`: the chart-read pairing `thm1550LinePairing` of two
  chart-smooth functions is continuous on `ℛ_s` (chart independence).
* `Thm1550CutWeightChartSmoothStatement`: a smooth function on the regular part (in the sense of
  `IsSmoothWithGradientTimeBounds`) is smooth on every chart slice.

The file also proves the chart-local helpers used by the closer: the profile `H(k) = h(k) k` is
`C^∞` on `ℝ` (`thm1550_contDiff_lineSliceProfile_mul`), the heat kernel is smooth on chart slices
(`thm1550_contMDiff_kernel_slice`), and the pointwise algebra of the identity
(`thm1550_lineSliceGreen_pointwise`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The generic children -/

/-- **Child (G): Green's identity on a regular time slice.** Let `F` be a metric flow over a
left-open interval with compatible regular charts, `x ∈ 𝒳`, `s < 𝔱(x)` with `a < s < 0`, and
`Φ, Y : 𝒳 → ℝ` smooth on every chart slice at time `s`, with `∇²Y = 0` there. If `Φ` vanishes on
the slice off a compact `Kset ⊆ ℛ` and wherever `K(x; ·) < ε` (`ε > 0`), then
`y ↦ ⟨∇Φ, ∇Y⟩(s, y) / K(x; (s, y))` is `ν_{x;s}`-integrable with integral `0`.

*Why true.* `dν_{x;s} = K dg_s` on chart slices
(`comap_kernel_eq_withDensity_regularPartHeatKernel`), and the integrand vanishes off `ℛ_s`
(pairing junk `0`) and where `K < ε` (`∇Φ = 0` on that open set), so the
integral is `∫_{ℛ_s} ⟨∇Φ, ∇Y⟩ dg_s`; the pairing is chart independent (transitions are slice
isometries) and bounded on `Kset`, `K ≥ ε` on `supp ∇Φ`, so the integrand is bounded and
measurable. A partition of unity `ρ_i` on `Kset` subordinate to finitely many chart slices splits
`Φ = Σ ρ_i Φ`, and on each chart manifold the global identity
`∫ ⟨∇(ρ_i Φ), ∇Y⟩ dg = -∫ ρ_i Φ ΔY dg = 0` holds (`ΔY = tr ∇²Y = 0`, compact support).

*Refute check.* Flat `ℝ`, `K` Gaussian, `Y = y`: `∫ Φ' dy = 0` for compactly supported `Φ`. -/
def Thm1550SliceGreenZeroStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (a : ℝ) (x : F.SpaceTime) (s : I) (hsx : (s : ℝ) ≤ x.time), (s : ℝ) < x.time →
      a < s → (s : ℝ) < 0 →
    ∀ (Φ Y : F.SpaceTime → ℝ) (Kset : Set F.SpaceTime) (ε : ℝ), IsCompact Kset →
      Kset ⊆ F.regularPart → 0 < ε →
      (∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∉ Kset → Φ ⟨s, y⟩ = 0) →
      (∀ y : F.Slice s, F.regularPartHeatKernel x ⟨s, y⟩ < ε → Φ ⟨s, y⟩ = 0) →
      (∀ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes),
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        ∀ p, hessTensorAt (c.metric s) (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩))) p = 0) →
      Integrable (fun y => thm1550LinePairing F a Φ Y s ⟨s, y⟩ /
          F.regularPartHeatKernel x ⟨s, y⟩) (F.kernel s x.time hsx x.point) ∧
        ∫ y, thm1550LinePairing F a Φ Y s ⟨s, y⟩ / F.regularPartHeatKernel x ⟨s, y⟩
          ∂(F.kernel s x.time hsx x.point) = 0

/-- **Child (P): the chart-read pairing is continuous on a regular time slice.** For `Φ, Y`
smooth on every chart slice at time `s` (`a < s < 0`), `z ↦ ⟨∇Φ, ∇Y⟩(z)` (`thm1550LinePairing`)
is continuous on `{z ∈ ℛ : 𝔱(z) = s}` in the natural topology.

*Why true.* Each chart slice `c(M', s)` is open in `{z ∈ ℛ : 𝔱(z) = s}` (`c` is an open embedding
of `M' × I'`), and on it the pairing equals `⟨∇(Φ ∘ c_s), ∇(Y ∘ c_s)⟩_{g'_s} ∘ c_s⁻¹`: the chosen
chart and `c` differ by a slice isometry (compatibility), under which gradient pairings are
invariant. The chart expression is continuous and `c_s⁻¹` is continuous on the image.

*Refute check.* Off `ℛ` the pairing is junk `0`, but those points are excluded from the set. -/
def Thm1550SlicePairingContinuousStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (a : ℝ) (s : I), a < s → (s : ℝ) < 0 → ∀ Φ Y : F.SpaceTime → ℝ,
      (∀ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes),
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Φ (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => Y (c.toSpaceTime (q, ⟨s, hc.1⟩)))) →
      ContinuousOn (fun z => thm1550LinePairing F a Φ Y s z)
        {z | z ∈ F.regularPart ∧ (z.time : ℝ) = s}

/-- **Child (S): smooth functions on the regular part are smooth on chart slices.** If
`f : ℛ → ℝ` is smooth in the sense of `IsSmoothWithGradientTimeBounds` for the regular part as a
Ricci flow spacetime, then for every regular chart `c` and `s ∈ openTimes c`, the slice reading
`q ↦ f(c(q, s))` (through `elc1550CutWeight`) is `C^∞` on `M'`.

*Why true.* `c` restricted to `openTimes` is a chart of the atlas (`toRegularPartChart`); the
smoothness clause gives near `(q, s)` a `C^∞` function `w` on `M' × ℝ` agreeing with `f ∘ c`, so
`q' ↦ w(q', s)` is smooth at `q` and agrees with the slice reading near `q`. -/
def Thm1550CutWeightChartSmoothStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (f : F.regularPart → ℝ) (Cx Ct : ℝ),
    IsSmoothWithGradientTimeBounds (F.regularPartSpacetime hI hIn hcompat) f Cx Ct →
    ∀ (c : F.RegularChart) (s : ℝ) (hc : s ∈ c.openTimes),
      ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => elc1550CutWeight F f (c.toSpaceTime (q, ⟨s, hc.1⟩)))

/-! ## Chart-local helpers (proved) -/

/-- The level cutoff vanishes at and below `δ`. -/
theorem thm1550_levelCut_eq_zero {δ a : ℝ} (hδ : 0 < δ) (ha : a ≤ δ) : elc1550LevelCut δ a = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- The profile vanishes where `(4πσ)^{n/2} k ≤ δ`. -/
theorem thm1550_lineSliceProfile_eq_zero {n : ℕ} {δ σ k : ℝ} (hδ : 0 < δ)
    (hk : (4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k ≤ δ) : thm1550LineSliceProfile n δ σ k = 0 := by
  rw [thm1550LineSliceProfile, thm1550_levelCut_eq_zero hδ hk, mul_zero]

/-- **`H(k) = h(k) k` is `C^∞` on `ℝ`** (`H = 0` on `(-∞, δ / c')`, `c' = (4πσ)^{n/2}`). -/
theorem thm1550_contDiff_lineSliceProfile_mul {n : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    ContDiff ℝ ∞ fun k => thm1550LineSliceProfile n δ σ k * k := by
  set c' : ℝ := (4 * Real.pi * σ) ^ ((n : ℝ) / 2) with hc'def
  have hc' : 0 < c' := Real.rpow_pos_of_pos (by positivity) _
  have hψ : ContDiff ℝ ∞ fun k : ℝ => elc1550LevelCut δ (c' * k) := by
    unfold elc1550LevelCut
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const δ)
  refine contDiff_iff_contDiffAt.2 fun k => ?_
  rcases lt_or_ge 0 k with hk | hk
  · unfold thm1550LineSliceProfile
    exact (((Real.contDiffAt_log.2 hk.ne').neg.sub contDiffAt_const).mul hψ.contDiffAt).mul
      contDiffAt_id
  · have hev : (fun k => thm1550LineSliceProfile n δ σ k * k) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : ℝ => c' * x)
        continuous_const).mem_nhds (show c' * k < δ by nlinarith)] with x hx
      rw [thm1550_lineSliceProfile_eq_zero hδ (le_of_lt hx), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **The heat kernel is smooth on chart slices**: for `s ∈ openTimes c` with `s < 𝔱(x)`,
`q ↦ K(x; c(q, s))` is `C^∞` on `M'` (from the joint smoothness,
`contMDiffOn_regularPartHeatKernel`). -/
theorem thm1550_contMDiff_kernel_slice {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (c : F.RegularChart) (x : F.SpaceTime) {s : ℝ}
    (hc : s ∈ c.openTimes) (hsx : s < x.time) :
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => F.regularPartHeatKernel x (c.toSpaceTime (q, ⟨s, hc.1⟩))) := by
  intro q
  have hO := isOpen_openTimes_inter_Iio hI hIl c x.time x.time.2
  have hAt := (contMDiffOn_regularPartHeatKernel hI hIl c x).contMDiffAt
    ((hO.prod isOpen_univ).mem_nhds (show (s, q) ∈ _ from ⟨⟨hc, hsx⟩, trivial⟩))
  have hcomp := hAt.comp q (contMDiffAt_const.prodMk contMDiffAt_id)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun q' => ?_)
  change _ = c.chartValue (F.regularPartHeatKernel x) s q'
  rw [c.chartValue_of_mem _ hc.1]

/-- **The pointwise algebra of the Green identity** in one chart, at one point `p`: with
`H(k) = h(k) k`, `k = K ∘ c_s`, `e = η ∘ c_s`, `∂_s K = -⟨∇k, ∇Y⟩`:
`H'(k)/k · ∂_s K · e = h(k) ⟨∇e, ∇Y⟩ - ⟨∇(e H(k)), ∇Y⟩ / k`. -/
theorem thm1550_lineSliceGreen_pointwise {n : ℕ} {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) M) (e k Y : M → ℝ) (p : M)
    (he : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) e p) (hk : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) k p) :
    deriv (fun x => thm1550LineSliceProfile n δ σ x * x) (k p) / k p *
        -(g.inner p (gradientFun g k p) (gradientFun g Y p)) * e p =
      thm1550LineSliceProfile n δ σ (k p) * g.inner p (gradientFun g e p) (gradientFun g Y p) -
        g.inner p (gradientFun g (fun q => e q * (thm1550LineSliceProfile n δ σ (k q) * k q)) p)
          (gradientFun g Y p) / k p := by
  set H : ℝ → ℝ := fun x => thm1550LineSliceProfile n δ σ x * x with hHdef
  have hH : ContDiff ℝ ∞ H := thm1550_contDiff_lineSliceProfile_mul hδ hσ
  have hHd : DifferentiableAt ℝ H (k p) := hH.contDiffAt.differentiableAt (by simp)
  have hHk : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (fun q => H (k q)) p :=
    hHd.comp_mdifferentiableAt hk
  have hgrad : gradientFun g (fun q => e q * H (k q)) p =
      e p • (deriv H (k p) • gradientFun g k p) + H (k p) • gradientFun g e p := by
    rw [gradientFun_mul g he hHk, gradientFun_comp g hHd hk]
  change _ = _ - g.inner p (gradientFun g (fun q => e q * H (k q)) p) (gradientFun g Y p) / k p
  rw [hgrad]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rcases eq_or_ne (k p) 0 with h0 | h0
  · have hp0 : thm1550LineSliceProfile n δ σ (k p) = 0 :=
      thm1550_lineSliceProfile_eq_zero hδ (by rw [h0, mul_zero]; exact hδ.le)
    rw [hp0, h0]
    simp
  · have hHk' : H (k p) = thm1550LineSliceProfile n δ σ (k p) * k p := rfl
    rw [hHk']
    field_simp
    ring

end RicciFlow.Bamler.Structure
