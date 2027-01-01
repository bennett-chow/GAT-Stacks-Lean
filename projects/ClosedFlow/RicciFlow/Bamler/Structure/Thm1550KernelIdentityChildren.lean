/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingTime

/-! # Theorem 15.50 (iv), `eq_K_infty_spatial_symm`, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, paragraphs 2–3 (TeX lines
5352–5389). The frozen child `Thm1550KernelIdentityStatement` (`Thm1550Full.lean`, line 326) is
proved here over three children, on the model of the static analogue
`thm1560KernelTimeDeriv_of_weak` (`Thm1560KernelTimeDerivProof.lean`).

* `Thm1550KernelWeakTranslationStatement E k` (analytic heart; the rows, the strong splitting
  maps and the kernel tie enter only here): the paper's display before the integration by parts,
  `∇y∞_l(x₁) · ∫ v ∇_{x₁}K(x₁; ·) dg_{s₀} = ∫ (∇y∞_l · ∇v) K(x₁; ·) dg_{s₀}` (TeX lines
  5380–5383).
* `RegularPartKernelLeftGradientRegularityStatement` (generic metric flows, Bamler II,
  Theorem 9.12(f)): `p ↦ ⟨∇_{x₁}K(x₁; c₀(p, s₀)), w⟩` is continuous.
* `ParallelFieldIntegrationByPartsStatement` (generic Riemannian geometry): for `Δy = 0`,
  `∫ ⟨∇y, ∇v⟩ K = -∫ v ⟨∇K, ∇y⟩` and `⟨∇K, ∇y⟩` is continuous (TeX lines 5384–5387).

The glue `thm1550KernelIdentity_of_children` adds the integration by parts to the weak identity
and applies the fundamental lemma (`eq_zero_of_forall_integral_mul_eq_zero`), using
`∇²y∞ = 0 ⇒ Δy∞ = 0` (`laplacian_eq_zero_of_hessTensorAt_eq_zero`), `ℛ ⊆ ℛ*`
(`limitRowRegularStar`, for the chart dimension) and that a chart time at a regular point of the
window is an interior chart time (`RegularChart.mem_openTimes_of_isRegularPoint`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The generic children -/

/-- **Child (generic Riemannian geometry): integration by parts against a harmonic function.**
On a Hausdorff σ-compact Riemannian manifold, let `y`, `K` be smooth with `Δy = 0`. Then
`p ↦ ⟨∇K, ∇y⟩(p)` is continuous, and for every compactly supported smooth `v`,
`∫ ⟨∇y, ∇v⟩ K = -∫ v ⟨∇K, ∇y⟩`.

*Route.* `⟨∇y, ∇(vK)⟩ = K ⟨∇y, ∇v⟩ + v ⟨∇y, ∇K⟩` (product rule for `gradientFun`), and
`∫ ⟨∇y, ∇(vK)⟩ = -∫ vK Δy = 0` by the divergence theorem for the field `∇y` against the
compactly supported `vK` (`integral_tangentSectionAction_eq_neg_integral_smul_divergence`, or
`green_first_integral_inner_grad_eq_neg_integral_smul_laplacian` localised by a cutoff equal to
`1` on `tsupport v`). Continuity: gradients of smooth functions are smooth sections. Size:
100–200 lines.

*Truth check.* Standard (Green's first identity with one compactly supported factor). The
sign: `∫ ⟨∇y,∇v⟩ K = -∫ v ⟨∇y,∇K⟩ - ∫ vK Δy`. Not vacuous: `ℝⁿ`, `y = x₁`, `K` a Gaussian. -/
def ParallelFieldIntegrationByPartsStatement : Prop :=
  ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (y K : N → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ y → ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ K →
    (∀ p, laplacian (LeviCivita g) g y p = 0) →
    Continuous (fun p => g.inner p (gradientFun g K p) (gradientFun g y p)) ∧
    ∀ v : N → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
      ∫ p, g.inner p (gradientFun g y p) (gradientFun g v p) * K p
          ∂riemannianVolumeMeasure (𝓡 d) N g =
        -∫ p, v p * g.inner p (gradientFun g K p) (gradientFun g y p)
          ∂riemannianVolumeMeasure (𝓡 d) N g

/-- **Child (generic metric flows): the first-variable gradient of the heat kernel is continuous
in the second variable.** For a metric flow over a left-open interval, regular charts `c₁`,
`c₀`, interior chart times `s₀ < s₁ < T ∈ I`, a point `p₁` and a tangent vector `w` at `p₁`,
the map `p ↦ ⟨∇_q K(c₁(q, s₁); c₀(p, s₀))|_{q = p₁}, w⟩_{g_{s₁}}` is continuous.

*Route.* As `continuous_deriv_chartValue_kernel_left` (`Thm1560KernelTimeDerivProof.lean`), with
the spatial instead of the time derivative: `K` is jointly smooth on chart products
(`contMDiffOn_regularPartHeatKernel_chartProd`, Bamler II, Theorem 9.12(f)); in the extended
chart of `c₁` at `p₁` the pairing is the first-variable derivative of a jointly `C^∞` function,
applied to the fixed vector `g_{s₁}(p₁)^♯ w`, which is continuous in the parameter. Size:
100–200 lines.

*Truth check.* A first partial derivative of a jointly `C¹` function is continuous; the window
`s₀ < s₁ < T` keeps the pair in the domain of joint smoothness. Not vacuous (any smooth
compact flow, `K` the classical kernel). -/
def RegularPartKernelLeftGradientRegularityStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I), I.OrdConnected → (∀ t ∈ I, ∃ s ∈ I, s < t) →
    ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ T : ℝ) (h₁ : s₁ ∈ interior c₁.times)
      (h₀ : s₀ ∈ interior c₀.times), T ∈ I → s₁ < T → s₀ < s₁ →
    ∀ (p₁ : c₁.Carrier) (w : TangentSpace (𝓡 c₁.dim) p₁),
      Continuous fun p : c₀.Carrier => (c₁.metric s₁).inner p₁
        (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
          (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
          (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) p₁) w

/-! ## The analytic child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the weak translation identity, TeX lines 5352–5383).** With all hypotheses of
`Thm1550KernelIdentityStatement`: for charts `c₁`, `c₀` whose slices at `s₁ > s₀` lie in
`ℛ_{(a,0)}`, a point `p₁`, an index `l` and every compactly supported smooth `v` on the slice
`c₀(·, s₀)`,
`∫ v(p) ⟨∇_{x₁} K(x₁; c₀(p, s₀)), ∇y∞_l(x₁)⟩ dg_{s₀}(p) = ∫ ⟨∇y∞_l, ∇v⟩ K(x₁; c₀(·, s₀)) dg_{s₀}`,
`x₁ = c₁(p₁, s₁)`.

*Why true (the source's proof).* Transplant `v` to the rows by the glued maps `D` (`uⁱ → v`),
flow it along `∇yⁱ_l` (`∂_h u'ⁱ = ∇yⁱ_l · ∇u'ⁱ`, `eq_upi_identities`) and solve the heat
equation from `t₀ = s₀` (`u''ⁱ`). Since `□ ∂_h u''ⁱ = 0` and
`□ (∇yⁱ_l · ∇u''ⁱ) = -2 ∇²yⁱ_l · ∇²u''ⁱ`,
`∫ |∂_h u''ⁱ - ∇yⁱ_l · ∇u''ⁱ| dνⁱ_{t₁} ≤ (2∫∫ |∇²yⁱ_l|² dνⁱ)^{1/2} (∫ |∇u''ⁱ|² dνⁱ_{t₀})^{1/2} → 0`
(Prop 12.21, strong splitting with `εᵢ → 0`). The kernel tie gives
`u''ⁱ → u''^∞ = ∫ u'^∞ K(·; x) dg_{t₀}(x)` (`eq_uppinfity_int_HK`), so
`∂_h u''^∞ = ∇y∞_l · ∇u''^∞`; at `h = 0` this is the identity (differentiation under the
integral in `x₁`). Size: large (the source's two paragraphs; estimate 1500–3000 lines). Planned
split, as for Theorem 15.60 (`Thm1560KernelIdentityLocalCharts`,
`Thm1560KernelWeakLeftChartProof`, `Thm1560KernelTranslationChartProof`): localisation to one
pair of charts of the glue, the chart translation identity
`d/dh|₀ ∫ v_h K(x₁; ·) = ∫ (∇y∞ · ∇v) K(x₁; ·)` with `v_h` the transport of `v` along `∇y∞_l`,
and the row asymptotic `∫ |∂_h u''ⁱ - ∇yⁱ_l · ∇u''ⁱ| dνⁱ → 0`.

*Truth check.* Not vacuous: rows `ℝ^k × N` (constant), `yⁱ` the `ℝ^k` coordinates; there `K`
is translation invariant in `ℝ^k` and both sides equal `-∫ v ∇_{x₀}K · e_l`. The identity uses
only the slice of `x₀` and the single point `x₁`, both in `ℛ_{(a,0)}`; no `Δ` enters. -/
def Thm1550KernelWeakTranslationStatement (k : ℕ) : Prop :=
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
      D.Thm1550KernelTie →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times),
        s₀ < s₁ → (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a) →
        (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (p₁ : c₁.Carrier) (v : c₀.Carrier → ℝ),
          ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∫ p, v p * (c₁.metric s₁).inner p₁
              (gradientFun (c₁.metric s₁) (fun q => R.flow.regularPartHeatKernel
                (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))) p₁)
              (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) p₁)
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
          ∫ p, (c₀.metric s₀).inner p
              (gradientFun (c₀.metric s₀) (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p)
              (gradientFun (c₀.metric s₀) v p) *
              R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩))
                (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

/-! ## The glue -/

/-- A chart time at a point of `ℛ_{(a,0)}` is an interior chart time. -/
theorem thm1550Reg_mem_interior_times {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hRt : R.times = Iic 0) {a : ℝ} (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    (p : c.Carrier) (hp : c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) :
    s ∈ interior c.times := by
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have ho := c.mem_openTimes_of_isRegularPoint (p, ⟨s, hs⟩) hp.1
  have hs0 : s < 0 := hp.2.2
  refine c.mem_interior_times_of_mem_openTimes hRo (a := s - 1) (b := 0) ?_ ?_ (by linarith)
    hs0 ho
  · rw [hRt]; exact mem_Iic.2 (by linarith)
  · rw [hRt]; exact mem_Iic.2 le_rfl

/-- **Theorem 15.50 (iv) over its three children.** The weak identity
(`Thm1550KernelWeakTranslationStatement`) and the integration by parts against the harmonic
`y∞_l` (`ParallelFieldIntegrationByPartsStatement`) give
`∫ v (⟨∇_{x₁}K, ∇y∞_l(x₁)⟩ + ⟨∇_{x₀}K, ∇y∞_l(x₀)⟩) dg_{s₀} = 0` for every test `v`; both terms
are continuous in `x₀` (`RegularPartKernelLeftGradientRegularityStatement` and the generic
child), so the fundamental lemma gives the pointwise identity. -/
theorem thm1550KernelIdentity_of_children {k : ℕ}
    (hW : Thm1550KernelWeakTranslationStatement.{u} E k)
    (hReg : RegularPartKernelLeftGradientRegularityStatement.{u})
    (hIBP : ParallelFieldIntegrationByPartsStatement.{u}) :
    Thm1550KernelIdentityStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ l p₁ p₀
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hi₁ := thm1550Reg_mem_interior_times hRt c₁ h₁ p₁ (hpts₁ p₁)
  have hi₀ := thm1550Reg_mem_interior_times hRt c₀ h₀ p₀ (hpts₀ p₀)
  have hs₁0 : s₁ < 0 := (hpts₁ p₁).2.2
  obtain ⟨hk, -⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl
    (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩)) c₀ hi₀ h01
  have hkv : c₀.chartValue (R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩))) s₀ =
      fun q => R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩))
        (c₀.toSpaceTime (q, ⟨s₀, h₀⟩)) :=
    funext fun q => c₀.chartValue_of_mem _ h₀ q
  rw [hkv] at hk
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hd : c₀.dim = Module.finrank ℝ E := D.dim_eq c₀ (p₀, ⟨s₀, h₀⟩) (hstar (hpts₀ p₀))
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c₀.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
  obtain ⟨hsm, -⟩ := hconv.2 c₀ s₀ h₀ hpts₀
  have hlap : ∀ p, laplacian (LeviCivita (c₀.metric s₀)) (c₀.metric s₀)
      (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p = 0 := fun p =>
    laplacian_eq_zero_of_hessTensorAt_eq_zero _ (hsm l) p (hhess c₀ s₀ h₀ hpts₀ l p)
  obtain ⟨hD0, hibp⟩ := hIBP c₀.dim c₀.Carrier (c₀.metric s₀) _ _ (hsm l) hk hlap
  have hD1 := hReg R.flow hRo hRl c₁ c₀ s₁ s₀ 0 hi₁ hi₀ h0 hs₁0 h01 p₁
    (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) p₁)
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hint : ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ univ →
      ∫ p, v p * ((c₁.metric s₁).inner p₁
          (gradientFun (c₁.metric s₁) (fun q => R.flow.regularPartHeatKernel
            (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))) p₁)
          (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) p₁) +
        (c₀.metric s₀).inner p
          (gradientFun (c₀.metric s₀) (fun q => R.flow.regularPartHeatKernel
            (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p)
          (gradientFun (c₀.metric s₀) (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p))
        ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) = 0 := by
    intro v hv hvc _
    have hi1 : Integrable (fun p => v p * (c₁.metric s₁).inner p₁
        (gradientFun (c₁.metric s₁) (fun q => R.flow.regularPartHeatKernel
          (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))) p₁)
        (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) p₁))
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (hv.continuous.mul hD1).integrable_of_hasCompactSupport hvc.mul_right
    have hi0 : Integrable (fun p => v p * (c₀.metric s₀).inner p
        (gradientFun (c₀.metric s₀) (fun q => R.flow.regularPartHeatKernel
          (c₁.toSpaceTime (p₁, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p)
        (gradientFun (c₀.metric s₀) (fun q => yinf l (c₀.toSpaceTime (q, ⟨s₀, h₀⟩))) p))
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (hv.continuous.mul hD0).integrable_of_hasCompactSupport hvc.mul_right
    simp only [mul_add]
    rw [integral_add hi1 hi0]
    rw [hW Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
      hhess htime htie c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ l p₁ v hv hvc, hibp v hv hvc,
      neg_add_cancel]
  exact eq_zero_of_forall_integral_mul_eq_zero (c₀.metric s₀) isOpen_univ
    (hD1.add hD0).continuousOn hint (mem_univ p₀)

end RicciFlow.Bamler.Structure
