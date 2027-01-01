/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowTransplantConvergenceProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceMetricPinchProof
import RicciFlow.Bamler.Structure.Thm1550SliceChangeOfVariablesProof

/-! # Theorem 15.50 (iv): the transfer of slice integrals through the slice maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.
`thm1550RowSliceTransfer_of_children` proves `Thm1550RowSliceTransferStatement E k`
(`Thm1550RowTransplantConvergenceProof.lean`) over two row children on the coefficients:

* `Thm1550RowSliceGradientConvergenceStatement E k`: uniformly on `supp w`,
  `⟨∇e, ∇y⟩_{g_j}(ψ_j q) → ⟨∇y∞, ∇w⟩_{g∞}(q)` (`e = w ∘ ψ_j⁻¹`);
* `Thm1550RowSliceLaplacianConvergenceStatement E k`: uniformly on a compact `K` of the slice,
  `Δ_{g_j} y_j(ψ_j q) → 0` (`= Δ y∞ = tr ∇²y∞`).

The change of variables is proved (`thm1550SCV_changeOfVariables`) and the slice maps are
eventually `Q`-pinched on `supp w` (`thm1550RowSlice_eventually_pinch`), so the Jacobian
`J_j` is within `√(Q^n) - 1` of `1`. With `a = ⟨∇y∞, ∇w⟩`, `|a| ≤ A`, `|w| ≤ W` on `S = supp w`
and the coefficients `η`-close, each of the three row integrals is
`∫_S F(ψ q) J(q) dg∞` and differs from its chart counterpart by
`≤ (b (1 + η) + C η) |S| ≤ (2 + A + 3W) η |S| B` (`thm1550RST_transfer`, `thm1550RST_step`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf borelSpace_borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (rows): the gradient pairing converges on `supp w`.** In the setting of
`Thm1550RowSliceTransferStatement`, with `ψ = ψ_{ξ j} c(·, s)`, `e = w ∘ ψ⁻¹`
(`thm1550Transplant`), `g = g_{φ ξ j}(T + s)`, `y = y^{φ ξ j}_l(T + s)`: for every `ε > 0`,
eventually, `|⟨∇e, ∇y⟩_g(ψ q) - ⟨∇y∞, ∇w⟩_{g∞_s}(q)| ≤ ε` for all `q ∈ supp w`.

*Route.* Eventually `ψ` is an injective local diffeomorphism near `supp w`
(`thm1550RTR_eventually_embedding`) and `e ∘ ψ = w` there, so through `ψ` the pairing is
`⟨∇w, ∇(y ∘ ψ)⟩_{ψ^* g}(q) = (ψ^* g)^{ij} ∂_i w ∂_j (y ∘ ψ)` in a chart `c'`. The coordinate
metrics converge in `C⁰` (`slice_metric`, `p = 0`) to a coercive limit, and `y ∘ ψ ∘ c'⁻¹ →
y∞ ∘ c'⁻¹` in `C¹` on compacta of `c'.target` (`Thm1550Converges`, second clause); cover the
compact `supp w` by finitely many chart balls.

*Truth check.* Both sides vanish when `supp w = ∅`. The identity maps of a static row make the
error `0`. Verdict: true. -/
def Thm1550RowSliceGradientConvergenceStatement (k : ℕ) : Prop :=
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
      Thm1550Converges D y ξ yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (w : c.Carrier → ℝ), ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ w →
          HasCompactSupport w → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ q ∈ tsupport w,
          |((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)).inner
                (thm1550SliceMap D (ξ j) c hs q)
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w)
                  (thm1550SliceMap D (ξ j) c hs q))
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs q)) -
            (c.metric s).inner q
              (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) q)
              (gradientFun (c.metric s) w q)| ≤ ε

variable (E) in
/-- **Child (rows): the Laplacians of the splitting maps tend to `0` on chart slices.** In the
setting of `Thm1550RowSliceTransferStatement`, for a compact `K` of a chart slice in
`ℛ_{(a,0)}`: for every `ε > 0`, eventually, `|Δ_{g_{φ ξ j}(T + s)} y^{φ ξ j}_l(T + s)| ≤ ε` at
`ψ_{ξ j} c(q, s)` for all `q ∈ K`.

*Route.* Eventually `ψ` is a local diffeomorphism near `K`, and `Δ_g y ∘ ψ = Δ_{ψ^* g}(y ∘ ψ)`
(`laplacian_comp_of_local_isometry_on`); in a chart (`laplacian_eq_chartVossWeyl_of_contMDiffOn`)
this is `|ψ^* g|^{-1/2} ∂_i(|ψ^* g|^{1/2} (ψ^* g)^{ij} ∂_j (y ∘ ψ))`, which converges uniformly on
compacta of the chart to `Δ_{g∞} y∞ = tr ∇² y∞ = 0` (`Thm1550Hessian`) by the `C¹` convergence
of the coordinate metrics (`slice_metric`, `p = 1`) and the `C²` convergence of `y ∘ ψ`
(`Thm1550Converges`, second clause). Cover `K` by finitely many chart balls.

*Truth check.* Empty `K`: vacuous. A static row `ℝ^k × N` with `y` the coordinates and the
identity maps has `Δ y = 0`. Verdict: true. -/
def Thm1550RowSliceLaplacianConvergenceStatement (k : ℕ) : Prop :=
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
      Thm1550Converges D y ξ yinf → Thm1550Hessian R.flow a yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (K : Set c.Carrier), IsCompact K → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ j in atTop, ∀ q ∈ K,
          |sliceLaplacian (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
              (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) (thm1550SliceMap D (ξ j) c hs q)| ≤ ε

/-! ## Generic estimates -/

/-- **One transferred integral.** If `∫ G dμ_P = ∫ G ∘ ψ · J dμ_N` for `G` vanishing off
`ψ(S)`, `|J - 1| ≤ η` on `S`, and `|F_r ∘ ψ - F_c| ≤ b`, `|F_c| ≤ C` on `S`, then
`|∫ F_r dμ_P - ∫ F_c dμ_N| ≤ (b (1 + η) + C η) μ_N(S)`. -/
theorem thm1550RST_transfer {N P : Type*} [TopologicalSpace N] [MeasurableSpace N]
    [OpensMeasurableSpace N] [SecondCountableTopology N] [MeasurableSpace P]
    [TopologicalSpace P] {μN : Measure N} {μP : Measure P} {S : Set N} (hS : IsClosed S)
    (hμS : μN S < ⊤) {ψ : N → P} (hψ : ContinuousOn ψ S) {Jac : N → ℝ} (hJm : Measurable Jac)
    (hJ0 : ∀ q ∉ S, Jac q = 0) {η : ℝ} (hJ : ∀ q ∈ S, 0 ≤ Jac q ∧ |Jac q - 1| ≤ η)
    (hcov : ∀ G : P → ℝ, (∀ x ∉ ψ '' S, G x = 0) →
      ∫ x, G x ∂μP = ∫ q, G (ψ q) * Jac q ∂μN)
    {Fr : P → ℝ} (hFr : Continuous Fr) (hFr0 : ∀ x ∉ ψ '' S, Fr x = 0) {Fc : N → ℝ}
    (hFc : ContinuousOn Fc S) (hFc0 : ∀ q ∉ S, Fc q = 0) {b Cg : ℝ}
    (hCg : ∀ q ∈ S, |Fc q| ≤ Cg) (hb : ∀ q ∈ S, |Fr (ψ q) - Fc q| ≤ b) :
    |∫ x, Fr x ∂μP - ∫ q, Fc q ∂μN| ≤ (b * (1 + η) + Cg * η) * μN.real S := by
  rw [hcov Fr hFr0]
  set f : N → ℝ := fun q => Fr (ψ q) * Jac q with hf
  have hf0 : ∀ q ∉ S, f q = 0 := fun q hq => by simp only [hf, hJ0 q hq, mul_zero]
  have hpt : ∀ q ∈ S, |f q - Fc q| ≤ b * (1 + η) + Cg * η := by
    intro q hq
    obtain ⟨hJp, hJ1⟩ := hJ q hq
    have e1 : f q - Fc q = (Fr (ψ q) - Fc q) * Jac q + Fc q * (Jac q - 1) := by
      simp only [hf]; ring
    have hJle : Jac q ≤ 1 + η := by linarith [(abs_le.1 hJ1).2]
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb q hq)
    rw [e1]
    calc _ ≤ |(Fr (ψ q) - Fc q) * Jac q| + |Fc q * (Jac q - 1)| := abs_add_le _ _
      _ = |Fr (ψ q) - Fc q| * Jac q + |Fc q| * |Jac q - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hJp]
      _ ≤ b * (1 + η) + Cg * η :=
          add_le_add (mul_le_mul (hb q hq) hJle hJp hb0)
            (mul_le_mul (hCg q hq) hJ1 (abs_nonneg _) ((abs_nonneg _).trans (hCg q hq)))
  have hSm := hS.measurableSet
  have hfm : AEStronglyMeasurable f (μN.restrict S) :=
    ((hFr.comp_continuousOn hψ).aestronglyMeasurable hSm).mul hJm.aestronglyMeasurable
  have hFcm : AEStronglyMeasurable Fc (μN.restrict S) := hFc.aestronglyMeasurable hSm
  have hFci : IntegrableOn Fc S μN :=
    ⟨hFcm, .restrict_of_bounded (C := Cg) hμS (ae_restrict_of_forall_mem hSm fun q hq => by
      rw [Real.norm_eq_abs]; exact hCg q hq)⟩
  have hfi : IntegrableOn f S μN :=
    ⟨hfm, .restrict_of_bounded (C := Cg + (b * (1 + η) + Cg * η)) hμS
      (ae_restrict_of_forall_mem hSm fun q hq => by
        rw [Real.norm_eq_abs]
        have h1 := hpt q hq
        have h2 := hCg q hq
        have h3 : |f q| ≤ |f q - Fc q| + |Fc q| := by
          have := abs_add_le (f q - Fc q) (Fc q)
          rwa [sub_add_cancel] at this
        linarith)⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hFc0, ← integral_sub hfi hFci]
  have h := norm_setIntegral_le_of_norm_le_const (μ := μN) (f := fun q => f q - Fc q) hμS
    fun q hq => by rw [Real.norm_eq_abs]; exact hpt q hq
  rwa [Real.norm_eq_abs] at h

/-- The arithmetic of the final bound. -/
theorem thm1550RST_arith {b Cg η B v K₀ ε K₁ K₂ : ℝ} (hB : 0 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hv : 0 ≤ v) (hηK : η * K₀ * v ≤ ε) (hb0 : 0 ≤ b) (hb : b ≤ η * B * K₁) (hC0 : 0 ≤ Cg)
    (hC : Cg ≤ B * K₂) (hK : 2 * K₁ + K₂ ≤ K₀) :
    (b * (1 + η) + Cg * η) * v ≤ ε * B := by
  have h1 : b * (1 + η) ≤ 2 * (η * B * K₁) := by nlinarith
  have h2 : Cg * η ≤ η * B * K₂ := by nlinarith
  have h4 : η * B * (2 * K₁ + K₂) ≤ η * B * K₀ := mul_le_mul_of_nonneg_left hK (mul_nonneg hη0 hB)
  have h3 : b * (1 + η) + Cg * η ≤ B * (η * K₀) := by linarith
  have h4 : 0 ≤ b * (1 + η) + Cg * η := by positivity
  calc (b * (1 + η) + Cg * η) * v ≤ B * (η * K₀) * v := by gcongr
    _ = B * (η * K₀ * v) := by ring
    _ ≤ B * ε := by gcongr
    _ = ε * B := by ring

/-- Off the closed image `m(supp w)` the gradient of the transplant vanishes. -/
theorem thm1550RST_gradient_transplant_eq_zero {N P : Type*} [TopologicalSpace P]
    [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P] (g : SmoothRiemannianMetric 𝓘(ℝ, E) P)
    {m : N → P} {S : Set N} {w : N → ℝ} (hcl : IsClosed (m '' S)) {x : P} (hx : x ∉ m '' S) :
    gradientFun g (thm1550Transplant m S w) x = 0 := by
  have hz : thm1550Transplant m S w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
    exact thm1550Transplant_eq_zero_of_notMem hz
  exact gradientFun_eq_zero_of_mfderiv_eq_zero g _
    (by rw [hz.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero])


/-- `|((G + w Δ) Φ + w Ψ) - (a Φ + w Ψ)| ≤ η B (1 + W)`. -/
theorem thm1550RST_abs_one {G a w Δ Φ Ψ η B W : ℝ} (hG : |G - a| ≤ η) (hΔ : |Δ| ≤ η)
    (hw : |w| ≤ W) (hΦ : |Φ| ≤ B) (hη0 : 0 ≤ η) (hW0 : 0 ≤ W) :
    |((G + w * Δ) * Φ + w * Ψ) - (a * Φ + w * Ψ)| ≤ η * B * (1 + W) := by
  have e : ((G + w * Δ) * Φ + w * Ψ) - (a * Φ + w * Ψ) = (G - a) * Φ + w * Δ * Φ := by ring
  have h1 : |G - a| * |Φ| ≤ η * B := mul_le_mul hG hΦ (abs_nonneg _) hη0
  have h2 : |w| * |Δ| ≤ W * η := mul_le_mul hw hΔ (abs_nonneg _) hW0
  have h3 : |w| * |Δ| * |Φ| ≤ W * η * B := mul_le_mul h2 hΦ (abs_nonneg _) (mul_nonneg hW0 hη0)
  rw [e]
  calc _ ≤ |(G - a) * Φ| + |w * Δ * Φ| := abs_add_le _ _
    _ = |G - a| * |Φ| + |w| * |Δ| * |Φ| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ η * B + W * η * B := add_le_add h1 h3
    _ = η * B * (1 + W) := by ring

/-- `|a Φ + w Ψ| ≤ (A + W) B`. -/
theorem thm1550RST_abs_two {a w Φ Ψ A W B : ℝ} (ha : |a| ≤ A) (hw : |w| ≤ W) (hΦ : |Φ| ≤ B)
    (hΨ : |Ψ| ≤ B) (hA0 : 0 ≤ A) (hW0 : 0 ≤ W) : |a * Φ + w * Ψ| ≤ (A + W) * B := by
  have h1 : |a| * |Φ| ≤ A * B := mul_le_mul ha hΦ (abs_nonneg _) hA0
  have h2 : |w| * |Ψ| ≤ W * B := mul_le_mul hw hΨ (abs_nonneg _) hW0
  calc _ ≤ |a * Φ| + |w * Ψ| := abs_add_le _ _
    _ = |a| * |Φ| + |w| * |Ψ| := by rw [abs_mul, abs_mul]
    _ ≤ A * B + W * B := add_le_add h1 h2
    _ = (A + W) * B := by ring

section Step

variable {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]
  [T2Space P] [CompactSpace P]
  {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N] [SecondCountableTopology N]

/-- **The three transferred integrals at one row** (see the module docstring): with
`K₀ = 2 + A + 3 W` and `v = |supp w|`, each error is `≤ η K₀ v B`. -/
theorem thm1550RST_step (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) P) (t : ℝ)
    (h : SmoothRiemannianMetric (𝓡 d) N) (ψ : N → P) {V : Set N} {w : N → ℝ} {yP : P → ℝ}
    {yN : N → ℝ} (hVo : IsOpen V) (hSV : tsupport w ⊆ V)
    (hm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ V) (hinj : InjOn ψ V)
    (hloc : ∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ ψ q)
    (hw : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w)
    (hyP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ yP) (hyN : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ yN)
    (hμS : riemannianVolumeMeasure (𝓡 d) N h (tsupport w) < ⊤)
    {Q η A W : ℝ} (hQ : 1 ≤ Q) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hQη : Real.sqrt (Q ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) - 1 ≤ η)
    (hpinch : ∀ q ∈ tsupport w, ∀ v : TangentSpace (𝓡 d) q,
      h.inner q v v ≤ Q * (g t).inner (ψ q) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ q v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ q v) ∧
      (g t).inner (ψ q) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ q v) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ q v) ≤
        Q * h.inner q v v)
    (hgrad : ∀ q ∈ tsupport w,
      |(g t).inner (ψ q) (gradientFun (g t) (thm1550Transplant ψ (tsupport w) w) (ψ q))
          (gradientFun (g t) yP (ψ q)) -
        h.inner q (gradientFun h yN q) (gradientFun h w q)| ≤ η)
    (hlap : ∀ q ∈ tsupport w, |sliceLaplacian g t yP (ψ q)| ≤ η)
    (hA0 : 0 ≤ A) (hA : ∀ q ∈ tsupport w, |h.inner q (gradientFun h yN q) (gradientFun h w q)| ≤ A)
    (hW0 : 0 ≤ W) (hW : ∀ q ∈ tsupport w, |w q| ≤ W)
    (Φ Ψ : P → ℝ) (B : ℝ) (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (hB : 0 ≤ B)
    (hΦB : ∀ q ∈ tsupport w, |Φ (ψ q)| ≤ B ∧ |Ψ (ψ q)| ≤ B) :
    |(∫ x, (((g t).inner x (gradientFun (g t) (thm1550Transplant ψ (tsupport w) w) x)
            (gradientFun (g t) yP x) +
          thm1550Transplant ψ (tsupport w) w x * sliceLaplacian g t yP x) * Φ x +
          thm1550Transplant ψ (tsupport w) w x * Ψ x) ∂sliceVolume g t) -
        ∫ q, (h.inner q (gradientFun h yN q) (gradientFun h w q) * Φ (ψ q) + w q * Ψ (ψ q))
          ∂riemannianVolumeMeasure (𝓡 d) N h| ≤
      η * (2 + A + 3 * W) * (riemannianVolumeMeasure (𝓡 d) N h).real (tsupport w) * B ∧
    |(∫ x, Φ x * thm1550Transplant ψ (tsupport w) w x ∂sliceVolume g t) -
        ∫ q, w q * Φ (ψ q) ∂riemannianVolumeMeasure (𝓡 d) N h| ≤
      η * (2 + A + 3 * W) * (riemannianVolumeMeasure (𝓡 d) N h).real (tsupport w) * B ∧
    |(∫ x, Φ x * (g t).inner x (gradientFun (g t) yP x)
          (gradientFun (g t) (thm1550Transplant ψ (tsupport w) w) x) ∂sliceVolume g t) -
        ∫ q, h.inner q (gradientFun h yN q) (gradientFun h w q) * Φ (ψ q)
          ∂riemannianVolumeMeasure (𝓡 d) N h| ≤
      η * (2 + A + 3 * W) * (riemannianVolumeMeasure (𝓡 d) N h).real (tsupport w) * B := by
  set S := tsupport w with hSdef
  set e := thm1550Transplant ψ S w with hedef
  obtain ⟨Jac, hJm, hJ0, hJ, hcov⟩ := thm1550SCV_changeOfVariables h (g t) ψ hwc hVo hSV hloc
    hinj hQ (fun q hq v => (hpinch q hq v).2) (fun q hq v => (hpinch q hq v).1)
  have hJ' : ∀ q ∈ S, 0 ≤ Jac q ∧ |Jac q - 1| ≤ η := fun q hq =>
    ⟨(hJ q hq).1, (hJ q hq).2.trans hQη⟩
  have hψS : ContinuousOn ψ S := hm.continuousOn.mono hSV
  have hcl : IsClosed (ψ '' S) := (hwc.image_of_continuousOn hψS).isClosed
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e :=
    thm1550Transplant_contMDiff hVo hm hinj (fun q hq => hloc q (hSV hq)) hw hwc hSV
  have he0 : ∀ x ∉ ψ '' S, e x = 0 := fun x hx => thm1550Transplant_eq_zero_of_notMem hx
  have hge0 : ∀ x ∉ ψ '' S, gradientFun (g t) e x = 0 := fun x hx =>
    thm1550RST_gradient_transplant_eq_zero (g t) hcl hx
  have hw0 : ∀ q ∉ S, w q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport hq
  have heψ : ∀ q ∈ S, e (ψ q) = w q := fun q hq =>
    thm1550Transplant_apply_of_injOn hinj hSV hw0 (hSV hq)
  have hc1 := thm1550RTC_continuous_inner_gradient (g t) hes hyP
  have hc3 := thm1550RTC_continuous_inner_gradient (g t) hyP hes
  have hca := thm1550RTC_continuous_inner_gradient h hyN hw
  have hLc : Continuous (sliceLaplacian g t yP) := by
    unfold sliceLaplacian
    exact (contMDiff_laplacian_leviCivita (g t) hyP).continuous
  have ha0 : ∀ q ∉ S, h.inner q (gradientFun h yN q) (gradientFun h w q) = 0 := fun q hq => by
    rw [thm1550RTC_gradientFun_eq_zero h hq, map_zero]
  have hcov' : ∀ G : P → ℝ, (∀ x ∉ ψ '' S, G x = 0) →
      ∫ x, G x ∂sliceVolume g t = ∫ q, G (ψ q) * Jac q ∂riemannianVolumeMeasure (𝓡 d) N h :=
    fun G hG => hcov G hG
  have hv0 : 0 ≤ (riemannianVolumeMeasure (𝓡 d) N h).real S := measureReal_nonneg
  have hK₀ : 0 ≤ 2 + A + 3 * W := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (thm1550RST_transfer hwc.isClosed hμS hψS hJm hJ0 hJ' hcov'
      (Fr := fun x => ((g t).inner x (gradientFun (g t) e x) (gradientFun (g t) yP x) +
        e x * sliceLaplacian g t yP x) * Φ x + e x * Ψ x)
      (Fc := fun q => h.inner q (gradientFun h yN q) (gradientFun h w q) * Φ (ψ q) +
        w q * Ψ (ψ q))
      (((hc1.add (hes.continuous.mul hLc)).mul hΦ).add (hes.continuous.mul hΨ))
      (fun x hx => by simp only [he0 x hx, hge0 x hx, map_zero, zero_apply, zero_mul, add_zero])
      ((hca.continuousOn.mul (hΦ.comp_continuousOn hψS)).add
        (hw.continuous.continuousOn.mul (hΨ.comp_continuousOn hψS)))
      (fun q hq => by simp only [ha0 q hq, hw0 q hq, zero_mul, add_zero])
      (b := η * B * (1 + W)) (Cg := (A + W) * B)
      (fun q hq => thm1550RST_abs_two (hA q hq) (hW q hq) (hΦB q hq).1 (hΦB q hq).2 hA0 hW0)
      (fun q hq => ?_)).trans ?_
    · beta_reduce
      rw [heψ q hq]
      exact thm1550RST_abs_one (hgrad q hq) (hlap q hq) (hW q hq) (hΦB q hq).1 hη0 hW0
    · exact thm1550RST_arith hB hη0 hη1 hv0 le_rfl (mul_nonneg (mul_nonneg hη0 hB) (by linarith))
        le_rfl (mul_nonneg (by linarith) hB) (le_of_eq (mul_comm _ _)) (by linarith)
  · refine (thm1550RST_transfer hwc.isClosed hμS hψS hJm hJ0 hJ' hcov'
      (Fr := fun x => Φ x * e x) (Fc := fun q => w q * Φ (ψ q))
      (hΦ.mul hes.continuous) (fun x hx => by simp only [he0 x hx, mul_zero])
      (hw.continuous.continuousOn.mul (hΦ.comp_continuousOn hψS))
      (fun q hq => by simp only [hw0 q hq, zero_mul])
      (b := 0) (Cg := W * B)
      (fun q hq => by
        rw [abs_mul]; exact mul_le_mul (hW q hq) (hΦB q hq).1 (abs_nonneg _) hW0)
      (fun q hq => by
        have e2 : Φ (ψ q) * w q - w q * Φ (ψ q) = 0 := by ring
        simp only [heψ q hq, e2, abs_zero, le_refl])).trans ?_
    exact thm1550RST_arith (K₁ := 0) hB hη0 hη1 hv0 le_rfl le_rfl (by simp) (mul_nonneg hW0 hB)
      (le_of_eq (mul_comm _ _)) (by linarith)
  · refine (thm1550RST_transfer hwc.isClosed hμS hψS hJm hJ0 hJ' hcov'
      (Fr := fun x => Φ x * (g t).inner x (gradientFun (g t) yP x) (gradientFun (g t) e x))
      (Fc := fun q => h.inner q (gradientFun h yN q) (gradientFun h w q) * Φ (ψ q))
      (hΦ.mul hc3) (fun x hx => by simp only [hge0 x hx, map_zero, mul_zero])
      (hca.continuousOn.mul (hΦ.comp_continuousOn hψS))
      (fun q hq => by simp only [ha0 q hq, zero_mul])
      (b := η * B * 1) (Cg := A * B)
      (fun q hq => by
        beta_reduce
        rw [abs_mul]; exact mul_le_mul (hA q hq) (hΦB q hq).1 (abs_nonneg _) hA0)
      (fun q hq => ?_)).trans ?_
    · beta_reduce
      have e1 : Φ (ψ q) * (g t).inner (ψ q) (gradientFun (g t) yP (ψ q))
            (gradientFun (g t) e (ψ q)) -
          h.inner q (gradientFun h yN q) (gradientFun h w q) * Φ (ψ q) =
          Φ (ψ q) * ((g t).inner (ψ q) (gradientFun (g t) e (ψ q))
            (gradientFun (g t) yP (ψ q)) - h.inner q (gradientFun h yN q) (gradientFun h w q)) := by
        rw [(g t).symm (ψ q) (gradientFun (g t) yP (ψ q))]
        ring
      rw [e1, abs_mul, mul_one, mul_comm η]
      exact mul_le_mul (hΦB q hq).1 (hgrad q hq) (abs_nonneg _) hB
    · exact thm1550RST_arith hB hη0 hη1 hv0 le_rfl (mul_nonneg (mul_nonneg hη0 hB) zero_le_one)
        le_rfl (mul_nonneg hA0 hB) (le_of_eq (mul_comm _ _)) (by linarith)

end Step


/-! ## The parent -/

/-- A pinching constant: for `η > 0` there is `Q > 1` with `√(Q^n) - 1 ≤ η`. -/
theorem thm1550RST_exists_pinch (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ, 1 < Q ∧ Real.sqrt (Q ^ n) - 1 ≤ η := by
  have hc : ContinuousAt (fun Q : ℝ => Real.sqrt (Q ^ n)) 1 :=
    (Real.continuous_sqrt.comp (continuous_pow n)).continuousAt
  have h1 : (fun Q : ℝ => Real.sqrt (Q ^ n)) 1 = 1 := by simp
  have hlt : (fun Q : ℝ => Real.sqrt (Q ^ n)) 1 < 1 + η := by rw [h1]; linarith
  have hev := hc.eventually (gt_mem_nhds hlt)
  obtain ⟨Q, hQ, hQ1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)) (a := 1))).exists
  exact ⟨Q, hQ1, by linarith⟩

/-- **`Thm1550RowSliceTransferStatement` over the gradient and Laplacian children** (see the
module docstring). -/
theorem thm1550RowSliceTransfer_of_children {k : ℕ}
    (hG : Thm1550RowSliceGradientConvergenceStatement.{u} E k)
    (hL : Thm1550RowSliceLaplacianConvergenceStatement.{u} E k) :
    Thm1550RowSliceTransferStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c s hs hpts
    l w hw hwc ε hε
  -- an empty chart: everything vanishes
  rcases isEmpty_or_nonempty c.Carrier with hE | ⟨⟨q₀⟩⟩
  · refine Eventually.of_forall fun j Φ Ψ B _ _ hB _ => ?_
    have h0 : riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) = 0 :=
      Measure.eq_zero_of_isEmpty _
    have he : thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w = fun _ => 0 :=
      funext fun x => thm1550Transplant_eq_zero_of_notMem fun h => hE.false h.choose
    have hg0 : ∀ x, gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
        (fun _ : (Z (φ (ξ j))).M => (0 : ℝ)) x = 0 := fun x =>
      gradientFun_eq_zero_of_mfderiv_eq_zero _ _ mfderiv_const
    have hεB : 0 ≤ ε * B := mul_nonneg hε.le hB
    simp only [he, hg0, h0, integral_zero_measure, map_zero, zero_apply, zero_mul, mul_zero,
      add_zero, integral_zero, sub_zero, abs_zero]
    exact ⟨hεB, hεB, hεB⟩
  have hs0 : s < 0 := (hpts q₀).2.2
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hξt := hξ.tendsto_atTop
  have : BorelSpace c.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c.dim))
    c.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hμS : riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) (tsupport w) < ⊤ :=
    hwc.measure_lt_top
  obtain ⟨V, hVo, hSV, hev⟩ :=
    thm1550RTR_eventually_embedding D c hs (fun q => hstar (hpts q)) hwc
  obtain ⟨hsmN, -⟩ := hconv.2 c s hs hpts
  -- the constants
  have hca := thm1550RTC_continuous_inner_gradient (c.metric s) (hsmN l) hw
  obtain ⟨A₀, hA₀⟩ := hwc.exists_bound_of_continuousOn hca.continuousOn
  obtain ⟨W₀, hW₀⟩ := hwc.exists_bound_of_continuousOn hw.continuous.continuousOn
  set A := max A₀ 0 with hAdef
  set W := max W₀ 0 with hWdef
  have hA0 : 0 ≤ A := le_max_right _ _
  have hW0 : 0 ≤ W := le_max_right _ _
  have hA : ∀ q ∈ tsupport w, |(c.metric s).inner q
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) q)
      (gradientFun (c.metric s) w q)| ≤ A := fun q hq =>
    ((Real.norm_eq_abs _).symm.le.trans (hA₀ q hq)).trans (le_max_left _ _)
  have hW : ∀ q ∈ tsupport w, |w q| ≤ W := fun q hq =>
    ((Real.norm_eq_abs _).symm.le.trans (hW₀ q hq)).trans (le_max_left _ _)
  set v := (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).real (tsupport w) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  set K₀ := 2 + A + 3 * W with hK₀
  have hK₀p : 0 < K₀ := by positivity
  set η := min 1 (ε / (K₀ * (v + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K₀ * v ≤ ε := by
    have h1 : η ≤ ε / (K₀ * (v + 1)) := min_le_right _ _
    have h2 : η * (K₀ * (v + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  obtain ⟨Q, hQ1, hQη⟩ :=
    thm1550RST_exists_pinch (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) hη0
  -- the band
  obtain ⟨e₀, he₀, hes, he₁, -⟩ := thm1550KWT_exists_band (show s - 1 < s by linarith) hs0
    one_pos
  have hlimX : Tendsto (fun j => (Z (φ (ξ j))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hZ.1.comp hξ).tendsto_atTop
  filter_upwards [hξt.eventually hev,
    hξt.eventually (thm1550RowSlice_eventually_pinch D c hs (fun q => hstar (hpts q)) hwc hQ1),
    hG Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv c s hs hpts l w hw hwc
      η hη0,
    hL Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess c s hs hpts l
      (tsupport w) hwc η hη0,
    hlimX.eventually (ge_mem_nhds he₀.1)] with j ⟨hsm, hinj, hloc, _⟩ hpin hgj hlj htol
  intro Φ Ψ B hΦ hΨ hB hΦB
  have hpos := (Z (φ (ξ j))).tolerance_mem.1
  have hinv : e₀⁻¹ ≤ (Z (φ (ξ j))).tolerance⁻¹ := inv_anti₀ hpos htol
  have hb0 : splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 ≤
      (Z (φ (ξ j))).T + s := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hbe : (Z (φ (ξ j))).T + s ≤
      splittingEnd (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hyP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) :=
    splitting_component_contMDiff ((hy (φ (ξ j))).smooth l) ⟨hb0, hbe⟩
  obtain ⟨h1, h2, h3⟩ := thm1550RST_step (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
    (c.metric s) (thm1550SliceMap D (ξ j) c hs) hVo hSV hsm hinj hloc hw hwc hyP (hsmN l) hμS
    hQ1.le hη0.le hη1 hQη (fun q hq v => hpin q hq v) hgj hlj hA0 hA hW0 hW Φ Ψ B hΦ hΨ hB hΦB
  have hfin : η * K₀ * v * B ≤ ε * B := mul_le_mul_of_nonneg_right hηK hB
  exact ⟨h1.trans hfin, h2.trans hfin, h3.trans hfin⟩

end RicciFlow.Bamler.Structure
