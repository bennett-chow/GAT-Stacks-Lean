/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofE

/-! # Theorem 15.50 (v): three children of the slice-slope derivative bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. `Thm1550LineTruncSlopeDerivStatement` (`Thm1550LineChildrenProofE.lean`) is proved
in `Thm1550LineTruncSlopeDerivProof.lean` over the three children frozen here. Write
`u = t - σ`, `x_s = (t, γ s)`, `K_s = K(x_s; ·)`, `m = (4πσ)^{n/2} K_s` and
`G(m) = -log m · ψ_δ(m)`, so that `elc1550TruncSlice (η_r) δ x_s σ = ∫_{ℛ_u} G(m) η_r dν_{x_s;u}`
(the constant `(n/2) log(4πσ)` is `log (4πσ)^{n/2}`).

* `Thm1550LineSliceKernelWindowStatement` (step (1), support): one `x₀`, `A`, `Tm` and `Kmax`
  for the whole line and all lags `σ ∈ [τ/2, τ]`: `K_s ≤ Kmax` and `{m > δ} ⊆ P*(x₀; A, -Tm)`.
* `Thm1550LineSliceDerivBoundStatement` (step (2), Green's identity):
  `S_r` is continuous on `[α, β]` and `|S_r'(s)| ≤ (|C₀|/r) ∫ |log m| ψ_δ(m) 1_{0<η_r<1} dν`.
* `Thm1550LineSliceMassVolumeStatement` (step (3), `dν = K dg`):
  `ν_{x_s;u}{0 < η_r < 1, m > δ} ≤ Kmax |{0 < η_r < 1, m > δ}_u|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The slope density** `|log m| ψ_δ(m) 1_{0 < w < 1}` at `y ∈ ℛ_s`, with
`m = (4πσ)^{n/2} K(z; y)` (junk `0` off `ℛ`). -/
def thm1550LineSlopeDensity {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (w : F.regularPart → ℝ) (δ σ : ℝ) (z : F.SpaceTime) (s : I) (y : F.Slice s) : ℝ :=
  open scoped Classical in
  if hy : (⟨s, y⟩ : F.SpaceTime) ∈ F.regularPart then
    if 0 < w ⟨_, hy⟩ ∧ w ⟨_, hy⟩ < 1 then
      |Real.log ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨s, y⟩)| *
        elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * F.regularPartHeatKernel z ⟨s, y⟩)
    else 0
  else 0

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (1): one kernel window for the whole line.** With the hypotheses of
`Thm1550LineTruncSlopeDerivStatement`: there are `x₀` at time `0`, `A, Tm` and `Kmax` such that
for all `s ∈ [α, β]` and `x ∈ ℛ` with `t - τ ≤ 𝔱(x) ≤ t - τ/2`: `K(x_s; x) ≤ Kmax`, and
`δ < (4π(t - 𝔱(x)))^{n/2} K(x_s; x)` forces `x ∈ P*(x₀; A, -Tm)`.

*Why true.* Take `x₀` at time `0` and `Tm = τ - t` (base time `t - τ`). The points `x_s` lie in
one `P*(x₀; A₀, -Tm)`: `W₁(ν_{x_s; t-τ}, ν_{x_α; t-τ}) ≤ d_t(γ s, γ α) ≤ β - α` (monotonicity of
`W₁` under the kernels, `γ` `1`-Lipschitz) and `W₁(ν_{x₀}, ν_{x_α})` is finite
(`H_n`-concentration). The uniform Gaussian bound on `P*` (`Thm1560LimitGaussianUpperPStar…`,
closed) gives `K(x_s; x) ≤ C₁ (τ/2)^{-n/2} =: Kmax` for gaps in `[τ/2, τ]`, and on
`{(4πσ)^{n/2} K > δ}` it bounds `W₁(ν_{x_s;𝔱x}, δ_x) ≤ D(δ, τ, C₁)`; monotonicity moves this to
the base time, so `A = A₀ + D + 1` works (as in `thm1560KernelSuperlevelPStarMoving`).

*Refute check.* Every quantity is uniform over the compact parameter set `[α, β] × [τ/2, τ]`;
`t - τ > a` and `t < 0` put the window inside `(a, 0)` and below `0` (`Tplus = 0`). Not vacuous:
on rows `ℝ^k × N` the kernel is Gaussian. -/
def Thm1550LineSliceKernelWindowStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∃ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 ∧ ∃ (A Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) (Kmax : ℝ),
          ∀ s ∈ Icc α β, ∀ x : R.flow.regularPart,
            (t : ℝ) - τ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
            ((x : R.flow.SpaceTime).time : ℝ) ≤ (t : ℝ) - τ / 2 →
            R.flow.regularPartHeatKernel ⟨t, γ s⟩ x ≤ Kmax ∧
            (δ < (4 * Real.pi * ((t : ℝ) - ((x : R.flow.SpaceTime).time : ℝ))) ^
                ((Module.finrank ℝ E : ℝ) / 2) * R.flow.regularPartHeatKernel ⟨t, γ s⟩ x →
              (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase)

variable (E) in
/-- **Child (2): the derivative of the slice integral, bounded by Green's identity.** With the
hypotheses of `Thm1550LineTruncSlopeDerivStatement`, for `r > 0` and `σ ∈ [τ/2, τ]`:
`S_r(s) = elc1550TruncSlice (η_r) δ x_s σ` is continuous on `[α, β]`, and at each `s ∈ (α, β)`
it has a derivative `d` with `|d| ≤ (|C₀|/r) ∫ |log m| ψ_δ(m) 1_{0<η_r<1} dν_{x_s; t-σ}`.

*Why true.* With `H(k) = G(c' k) k`, `c' = (4πσ)^{n/2}`, `S_r(s) = ∫_{ℛ_u} H(K_s) η_r dg_u`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`). The integrands for `s ∈ [α, β]` are
supported in one compact subset of `ℛ_u` (child (1) and (b5) of `Thm1560IsLimitCutoff`), and
`K` is jointly continuous, so `S_r` is continuous on `[α, β]`; with the joint smoothness of `K`
on `ℛ × ℛ` the `s`-derivative passes under the integral (`Elc1550KernelLineDeriv`):
`S_r'(s) = -∫ η_r ∇H(K_s)·∇y∞_l dg_u = ∫ H(K_s) ∇η_r·∇y∞_l dg_u` (Green's first identity in
charts with a partition of unity; `Δy∞_l = 0` by `Thm1550Hessian`). Since `|∇y∞_l| = 1`
(`Thm1550Gram`), `|∇η_r| ≤ C₀/r` ((b3)), `∇η_r ≠ 0` only where `0 < η_r < 1` (`η_r ∈ [0, 1]`
smooth, so its extrema are critical), and `|H(K)| = |G(c'K)| K`, `dν = K dg`:
`|S_r'(s)| ≤ (|C₀|/r) ∫_{0<η_r<1} |G(c'K_s)| dν`.

*Refute check.* The lower Lebesgue integral of a nonnegative function bounds nothing from above
only if the function is non-measurable; here the density is measurable (continuous in charts on
the open set `ℛ_u`), and bounded (child (1)). Interior `s` only. `u = t - σ ∈ [t - τ, t - τ/2]
⊆ (a, 0)`. If `η_r` has no transition region on `ℛ_u` the bound says `S_r' = 0`, which is right:
then `∇η_r = 0` on the support. -/
def Thm1550LineSliceDerivBoundStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ,
          ContinuousOn (fun s => elc1550TruncSlice R.flow (Module.finrank ℝ E)
            (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s⟩ σ) (Icc α β) ∧
          ∀ s ∈ Ioo α β, ∃ d : ℝ,
            HasDerivAt (fun s' => elc1550TruncSlice R.flow (Module.finrank ℝ E)
              (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s'⟩ σ) d s ∧
            ∀ (hu : (t : ℝ) - σ ∈ R.times) (hut : (t : ℝ) - σ ≤ t),
              ENNReal.ofReal |d| ≤ ENNReal.ofReal (|C₀| / r) *
                lintegral (R.flow.kernel ⟨_, hu⟩ t hut (γ s)) (fun y =>
                  ENNReal.ofReal (thm1550LineSlopeDensity R.flow (Module.finrank ℝ E)
                    (η (r : ℝ)) δ σ ⟨t, γ s⟩ ⟨_, hu⟩ y))

variable (E) in
/-- **Child (3): kernel mass against slice volume on the open transition region.** With the
hypotheses of `Thm1550LineTruncSlopeDerivStatement`, for `r > 0`, `σ ∈ [τ/2, τ]`, `s ∈ [α, β]`
and `Kmax` bounding `K(x_s; ·)` on `ℛ_{t-σ}`: the `ν_{x_s; t-σ}`-mass of
`{y ∈ ℛ_{t-σ} : 0 < η_r(y) < 1, δ < (4πσ)^{n/2} K(x_s; y)}` is at most `Kmax` times the slice
volume of the same set.

*Why true.* The set `O` is open in `ℛ_{t-σ}` (`η_r` is smooth by (b3), `K(x_s; ·)` continuous on
`ℛ_{t-σ}`, `t - σ < t`). On `ℛ_{t-σ}`, `ν = K dg` chartwise
(`comap_kernel_eq_withDensity_regularPartHeatKernel`, `t - σ < 0` is an open chart time), so
`ν(O) ≤ Kmax |O|_g`, and for open `O` the Riemannian volume `|O|_g` is the packing supremum
`sliceVolume`: cover a compact `K ⊆ O` by finitely many coordinate balls with null boundaries and
disjointify by removing closures.

*Refute check.* `sliceVolume` is an inner volume and undercounts non-open sets; `O` is open, so
the comparison holds. `Kmax < 0` forces `ℛ_{t-σ} ∩ O = ∅` (`K > 0` there, but `K ≤ Kmax < 0`),
so both sides are `0`. -/
def Thm1550LineSliceMassVolumeStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ, ∀ (hu : (t : ℝ) - σ ∈ R.times)
          (hut : (t : ℝ) - σ ≤ t), ∀ s ∈ Icc α β, ∀ Kmax : ℝ,
          (∀ y : R.flow.Slice ⟨_, hu⟩, (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
            R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ ≤ Kmax) →
          R.flow.kernel ⟨_, hu⟩ t hut (γ s)
              {y | ∃ hy : (⟨⟨_, hu⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
                0 < η (r : ℝ) ⟨_, hy⟩ ∧ η (r : ℝ) ⟨_, hy⟩ < 1 ∧
                δ < (4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
                  R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩} ≤
            ENNReal.ofReal Kmax *
              (thm1560Spacetime R.flow hI' hIn' hcompat').sliceVolume ((t : ℝ) - σ)
                {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) = (t : ℝ) - σ ∧
                  0 < η (r : ℝ) x ∧ η (r : ℝ) x < 1 ∧
                  δ < (4 * Real.pi * σ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
                    R.flow.regularPartHeatKernel ⟨t, γ s⟩ x}

end RicciFlow.Bamler.Structure
