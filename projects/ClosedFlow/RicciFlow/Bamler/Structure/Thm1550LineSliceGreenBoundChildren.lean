/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceDerivBoundChildren
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportChildren

/-! # Theorem 15.50 (v): two children of the slice Green bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. `Thm1550LineSliceGreenBoundStatement` (`Thm1550LineSliceDerivBoundChildren.lean`) is
proved here (`thm1550LineSliceGreenBound_of_children`) over two children. With `u = t - σ`,
`x_s = (t, γ s)`, `K_s = K(x_s; ·)`, `c' = (4πσ)^{n/2}`, the profile
`h(k) = (-log k - (n/2) log(4πσ)) ψ_δ(c' k)` (`thm1550LineSliceProfile`) and `H(k) = h(k) k`,
`S_r(s) = ∫ h(K_s) η_r dν_s = ∫_{ℛ_u} H(K_s) η_r dg_u`:

* `Thm1550LineSliceDiffUnderStatement` (differentiation under the integral):
  `S_r'(s) = ∫ (H'(K_s)/K_s) ∂_s K_s η_r dν_s`.
* `Thm1550LineSliceGreenIdentityStatement` (Green's identity on `ℛ_u`, `Δy∞_l = 0`):
  `∫ (H'(K_s)/K_s) ∂_s K_s η_r dν_s = ∫ h(K_s) ⟨∇η_r, ∇y∞_l⟩ dν_s`.

The pairing `⟨∇η_r, ∇y∞_l⟩` at `x ∈ ℛ_u` is read in a chosen regular chart through `x` at the
open chart time `u` whose slice lies in `ℛ_{(a,0)}` (`thm1550LinePairing`, junk `0` if none).
The closer bounds `|h(k)| = |log(c' k)| ψ_δ(c' k)` for `k ≥ 0` and the pairing by `P`.

No Green or divergence identity on the regular part exists in the library yet. The dependency
has the global identity on a smooth Riemannian manifold with compact support (namespace
`DifferentialGeometry.Integral.DivergenceTheorem`:
`green_first_integral_inner_grad_eq_neg_integral_smul_laplacian`,
`green_second_identity_of_hasCompactSupport`), which applies chartwise after a partition of
unity on the compact support.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The slice profile** `h(k) = (-log k - (n/2) log(4πσ)) ψ_δ((4πσ)^{n/2} k)`: the integrand
of `elc1550TruncSlice` against `dν`, before the weight. -/
def thm1550LineSliceProfile (n : ℕ) (δ σ k : ℝ) : ℝ :=
  (-Real.log k - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) *
    elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k)

/-- **The gradient pairing** `⟨∇f, ∇g⟩_{g_u}` at `x`, read in a chosen regular chart through `x`
at the open chart time `u` whose slice lies in `ℛ_{(a,0)}` (junk `0` if there is none). -/
def thm1550LinePairing {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) (f g : F.SpaceTime → ℝ)
    (s : ℝ) (x : F.SpaceTime) : ℝ :=
  open scoped Classical in
  if h : ∃ (c : F.RegularChart) (hc : s ∈ c.openTimes) (_p : c.Carrier),
      (∀ q, c.toSpaceTime (q, ⟨s, hc.1⟩) ∈ thm1550Reg F a) ∧
        c.toSpaceTime (_p, ⟨s, hc.1⟩) = x then
    (h.choose.metric s).inner h.choose_spec.choose_spec.choose
      (gradientFun (h.choose.metric s) (fun q =>
        f (h.choose.toSpaceTime (q, ⟨s, h.choose_spec.choose.1⟩)))
        h.choose_spec.choose_spec.choose)
      (gradientFun (h.choose.metric s) (fun q =>
        g (h.choose.toSpaceTime (q, ⟨s, h.choose_spec.choose.1⟩)))
        h.choose_spec.choose_spec.choose)
  else 0

/-- `|h(k)| = |log(c' k)| ψ_δ(c' k)` for `k ≥ 0`. -/
theorem thm1550_abs_lineSliceProfile {n : ℕ} {δ σ k : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hk : 0 ≤ k) :
    |thm1550LineSliceProfile n δ σ k| =
      |Real.log ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k)| *
        elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k) := by
  have hψ0 : 0 ≤ elc1550LevelCut δ ((4 * Real.pi * σ) ^ ((n : ℝ) / 2) * k) :=
    Real.smoothTransition.nonneg _
  rcases hk.eq_or_lt with rfl | hk
  · have h0 : elc1550LevelCut δ 0 = 0 := by
      unfold elc1550LevelCut
      exact Real.smoothTransition.zero_of_nonpos (by
        rw [zero_sub, neg_div, div_self hδ.ne']
        norm_num)
    simp [thm1550LineSliceProfile, h0]
  · have hc : 0 < (4 * Real.pi * σ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [thm1550LineSliceProfile, abs_mul, abs_of_nonneg hψ0, Real.log_mul hc.ne' hk.ne',
      Real.log_rpow (by positivity)]
    congr 1
    rw [← abs_neg]
    congr 1
    ring

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (b-i): differentiation under the integral.** With the hypotheses of
`Thm1550LineSliceGreenBoundStatement`, at `s ∈ (α, β)`:
`S_r'(s) = ∫ (H'(K_s)/K_s) ∂_s K_s η_r dν_s`, `H(k) = h(k) k`.

*Why true.* `S_r(s') = ∫_{ℛ_u} H(K_{s'}) η_r dg_u` (`dν = K dg` on `ℛ_u`,
`comap_kernel_eq_withDensity_regularPartHeatKernel`; `η_r = 0` off `ℛ`). For `s'` near `s` the
integrands are supported in one compact `Kset ⊆ ℛ_u` (kernel window and (b5), as in
`thm1550LineSliceContinuity`), covered by finitely many chart pieces. `H` is smooth (`H = 0` on
`(-∞, δ/c')`), `s' ↦ K_{s'}(y)` is differentiable (`Elc1550KernelLineDeriv`) with derivative
`-⟨∇K_{s'}, ∇y∞_l⟩` jointly continuous on `[s - ε, s + ε] × Kset` (`K` is `C^∞_loc` in its first
argument), so the difference quotients are dominated and the derivative passes under the integral.
Back against `dν = K dg`: `H'(K) ∂_s K η_r dg = (H'(K)/K) ∂_s K η_r dν` where `K > 0`, and
`H'(K) = 0` where `c' K ≤ δ`.

*Refute check.* Toy: flat `ℝ`, `y∞ = x`, `K_s(y) = G(y - s)`: `S' = ∫ H'(K) ∂_s K η dy` holds.
Junk: `/K` at `K = 0` gives `0`, matching `H'(0) = 0`; `deriv` junk off `ℛ` is killed by
`η_r = 0`; the integrand is bounded and compactly supported, hence integrable. -/
def Thm1550LineSliceDiffUnderStatement (k : ℕ) : Prop :=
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
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ, ∀ s ∈ Ioo α β,
        ∀ (hu : (t : ℝ) - σ ∈ R.times) (hut : (t : ℝ) - σ ≤ t),
          HasDerivAt (fun s' => elc1550TruncSlice R.flow (Module.finrank ℝ E)
              (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s'⟩ σ)
            (∫ y, deriv (fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x)
                (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) /
                R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ *
              deriv (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩ ⟨⟨_, hu⟩, y⟩) s *
              elc1550CutWeight R.flow (η (r : ℝ)) ⟨⟨_, hu⟩, y⟩
              ∂(R.flow.kernel ⟨_, hu⟩ t hut (γ s))) s

variable (E) in
/-- **Child (b-ii): Green's identity on `ℛ_u`.** With the hypotheses of
`Thm1550LineSliceGreenBoundStatement`, at `s ∈ (α, β)`:
`∫ (H'(K_s)/K_s) ∂_s K_s η_r dν_s = ∫ h(K_s) ⟨∇η_r, ∇y∞_l⟩ dν_s`.

*Why true.* At `y ∈ ℛ_u` read in a regular chart at time `u` (slice in `ℛ_{(a,0)}`),
`∂_s K_s = -⟨∇K_s, ∇y∞_l⟩` (`Elc1550KernelLineDeriv`), so the left side is
`-∫_{ℛ_u} η_r ⟨∇H(K_s), ∇y∞_l⟩ dg_u`. `η_r H(K_s)` is smooth with compact support in `ℛ_u`
(kernel window and (b5)), and `Δ y∞_l = tr Hess y∞_l = 0` (`Thm1550Hessian`), so by Green's
identity with a partition of unity in regular charts,
`-∫ η_r ⟨∇H(K), ∇y∞_l⟩ = ∫ H(K) ⟨∇η_r, ∇y∞_l⟩ + ∫ η_r H(K) Δ y∞_l = ∫ h(K) ⟨∇η_r, ∇y∞_l⟩ dν`.
The pairing is chart independent (chart transitions are slice isometries), and every point of
`ℛ_u` has such a chart (`u ∈ (a, 0)`), so `thm1550LinePairing` is the intrinsic pairing on `ℛ_u`.

*Refute check.* Toy: flat `ℝ`, `y∞ = x`, `K_s(y) = G(y - s)`:
`-∫ H'(K) ∂_y K η dy = ∫ H(K) η' dy = ∫ h(K) η' K dy`, the sign and weight of the right side.
Off `ℛ_u` both integrands vanish (`η_r = 0`, pairing junk `0`). -/
def Thm1550LineSliceGreenIdentityStatement (k : ℕ) : Prop :=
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
        ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ, ∀ s ∈ Ioo α β,
        ∀ (hu : (t : ℝ) - σ ∈ R.times) (hut : (t : ℝ) - σ ≤ t),
          (∫ y, deriv (fun x => thm1550LineSliceProfile (Module.finrank ℝ E) δ σ x * x)
                (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) /
                R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩ *
              deriv (fun s' => R.flow.regularPartHeatKernel ⟨t, γ s'⟩ ⟨⟨_, hu⟩, y⟩) s *
              elc1550CutWeight R.flow (η (r : ℝ)) ⟨⟨_, hu⟩, y⟩
              ∂(R.flow.kernel ⟨_, hu⟩ t hut (γ s))) =
            ∫ y, thm1550LineSliceProfile (Module.finrank ℝ E) δ σ
                (R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, y⟩) *
              thm1550LinePairing R.flow a (elc1550CutWeight R.flow (η (r : ℝ))) (yinf l)
                ((t : ℝ) - σ) ⟨⟨_, hu⟩, y⟩
              ∂(R.flow.kernel ⟨_, hu⟩ t hut (γ s))

/-- **The slice Green bound over children (b-i) and (b-ii)**
(`Thm1550LineSliceGreenBoundStatement`). -/
theorem thm1550LineSliceGreenBound_of_children (k : ℕ)
    (hD : Thm1550LineSliceDiffUnderStatement.{u} E k)
    (hG : Thm1550LineSliceGreenIdentityStatement.{u} E k) :
    Thm1550LineSliceGreenBoundStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ r hr σ hσ s hs
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hσ0 : 0 < σ := lt_of_lt_of_le (half_pos hτ) hσ.1
  have hIic : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => by
    rw [hI0]
    exact hx
  have hu : (t : ℝ) - σ ∈ R.times := hIic _ (by linarith)
  have hut : (t : ℝ) - σ ≤ t := by linarith
  have hd := hD Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ
    hτ hτa δ hδ r hr σ hσ s hs hu hut
  rw [hG Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess
    htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ
    hτ hτa δ hδ r hr σ hσ s hs hu hut] at hd
  refine ⟨_, hd, fun hu' hut' P hP => ?_⟩
  refine (ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).symm.le.trans
    (norm_integral_le_lintegral_norm _))).trans (ENNReal.ofReal_toReal_le.trans ?_)
  refine lintegral_mono fun z => ?_
  rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  unfold thm1550LinePairing
  split_ifs with hx
  · have hsl := hx.choose_spec.choose_spec.choose_spec.1
    have heq := hx.choose_spec.choose_spec.choose_spec.2
    have hP' := hP hx.choose hx.choose_spec.choose hsl hx.choose_spec.choose_spec.choose
    have hzR : (⟨⟨_, hu⟩, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart :=
      heq ▸ (hsl hx.choose_spec.choose_spec.choose).1
    have hK0 : 0 ≤ R.flow.regularPartHeatKernel ⟨t, γ s⟩ ⟨⟨_, hu⟩, z⟩ :=
      regularPartHeatKernel_nonneg hI' hIl hzR (by change (t : ℝ) - σ < t; linarith)
    rw [thm1550_abs_lineSliceProfile hδ hσ0 hK0]
    exact mul_le_mul' le_rfl (hP'.trans (le_of_eq (congrArg P heq)))
  · simp

end RicciFlow.Bamler.Structure
