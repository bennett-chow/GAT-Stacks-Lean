/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarMomentUpperProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseMomentLowerPrimeProof

/-! # One off-axis pole-drift Prop for (PD) and (PD-b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244 (`ν_{x'ᵢ} → μ`), 7258 (`eq_bounds_limit_mu`),
7270–7277.

Two hDevWA leaves ask for the same fact, that a conjugate heat kernel based at a row point
`(q, t)` far from the cone axis stays near its pole:
(PD) `WeakBckwdsDevStaticConeFarPoleDriftStatement` (J549) and
(PD-b) `WeakBckwdsDevStaticConeBasePoleDriftStatement` (J559).

* **Shared Prop** `WeakBckwdsDevOffAxisPoleDriftStatement`: for row points `q` that are
  off-axis in the sense `WeakBckwdsDevOffAxisAt` (`A₀ ≤ ∫ d_t(q, ·) dν_{x; t} ≤ D'`, and `q` is
  `W₁`-close at time `t` to the kernel of a pole `(p, T')`, `t ≤ T' ≤ T`, with `|y(T', p)| ≤ C_y`),
  `∫ d_{s₀}(q, ·) dν_{q, t; s₀} ≤ B` for `s₀ ∈ [T - 131, t]`.
* **Glue (proved).** (PD-b) takes the pole `(q, t)` itself (`ν_{q, t; t} = δ_q`); (PD) takes
  `(x', T)`, gets `A₀ ≤ ∫ d_t(q, ·) dν_{x; t}` from the far condition by Kantorovich–Rubinstein,
  and `∫ d_t(q, ·) dν_{x; t} ≤ C₀ + R` from `W₁` monotonicity of `(δ_{x'}, δ_x)` from `T` to `t`.
* **Row-level split (proved glue).** The shared Prop follows from
  (OA-G) `WeakBckwdsDevOffAxisAlmostFlatStatement`: off-axis row points have an almost flat,
  almost Euclidean backward neighbourhood (the only limit-structure input), and
  (OA-H) `WeakBckwdsDevAlmostFlatPoleDriftStatement`: one closed Ricci flow, no limits; on such
  a neighbourhood the kernel stays within `B₀(n)` of its pole.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (FX), (WC1), (WC2), (PW-*), (K′),
(D), (D-K), (K1)/(K1-a), `hstar`, `hessTensorAt`, `Box216BridgeTransport` or any spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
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

/-- **Off-axis row point** at slice `t`: `A₀ ≤ ∫ d_t(q, ·) dν_{x, T; t} ≤ D'` and some pole
`(p, T')`, `t ≤ T' ≤ T`, has `|yⱼ(T', p)| ≤ C_y` and `∫ d_t(q, ·) dν_{p, T'; t} ≤ C_y`. -/
def WeakBckwdsDevOffAxisAt (X : ClosedUnitRicciSource.{u} E) {m : ℕ}
    (y : Fin m → ℝ → X.data.M → ℝ) (t A₀ D' Cy : ℝ) (q : X.data.M) : Prop :=
  A₀ ≤ (∫ w, weakBckwdsDevDist X t q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)) ∧
  (∫ w, weakBckwdsDevDist X t q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)) ≤ D' ∧
  ∃ (p : X.data.M) (T' : ℝ), t ≤ T' ∧ T' ≤ X.time ∧ (∀ j, |y j T' p| ≤ Cy) ∧
    (∫ w, weakBckwdsDevDist X t q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel T' p t)) ≤ Cy

/-- **Almost flat backward neighbourhood** of `(q, t)`: for `s ∈ [T - 131, t]`, `|Rm|_{g_s} ≤ η`
on `B_{g_s}(q, ρ)` and `vol_{g_s} B_{g_s}(q, ρ) ≥ (1 - η) ωₙ ρⁿ`. -/
def WeakBckwdsDevAlmostFlatAt (X : ClosedUnitRicciSource.{u} E) (t : ℝ) (q : X.data.M)
    (η ρ : ℝ) : Prop :=
  ∀ s ∈ Icc (X.time - 131) t,
    (∀ w, weakBckwdsDevDist X s q w < ρ →
      Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η) ∧
    (1 - η) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ)).toReal
      ≤ (sliceVolume X.data.S.base.metric s
          (riemannianBallOf (X.data.S.base.metric s) q ρ)).toReal

/-! ## The shared Prop and its children -/

variable (E) in
/-- **Shared (OA-PD): kernels based at off-axis row points stay near their poles** (Bamler III,
lines 7186–7199, 7244, 7258, 7270–7277). For a row-maximal cone limit `L` and every `C_y`
there are `B, A₀` such that for every `D'`, eventually along `L`, every slice
`s₀ ∈ [T - 131, t]` and every row point `q` off-axis in the sense `WeakBckwdsDevOffAxisAt`
(with `A₀, D', C_y`) satisfy `∫ d_{s₀}(q, ·) dν_{q, t; s₀} ≤ B`.

*Why true.* (OA-G) and (OA-H) below (`weakBckwdsDevOffAxisPoleDrift_of_children`). On the
limit: `qₖ → q∞` (`D'`), the pole kernels `ν_{pₖ, T'ₖ} → μ` with `∫ y∞ dμ_{t∞}` bounded by `C_y`
(L²-Poincaré, line 7258) and `∫ d(q∞, ·) dμ_{t∞} ≤ C_y`, so `|y∞(q∞)| ≤ 2 C_y + C` and
`q∞` has cone radius `≥ √((A₀ - C)² - (2 C_y + C)²)`. *Refute note:* static flat `ℝⁿ`:
`∫ |q - ·| dN(q, 2(t - s₀)) ≤ √(262 n)`. -/
def WeakBckwdsDevOffAxisPoleDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      WeakBckwdsDevOffAxisAt (X (L.subsequence k)) (y (L.subsequence k))
        (t (L.subsequence k)) A₀ D' Cy q →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

variable (E) in
/-- **Child (OA-G): off-axis row points have almost flat backward neighbourhoods** (Bamler III,
lines 7186–7199, Claim `Cl_x_pp_no_expansion` l.7240–7277). For a row-maximal cone limit `L`,
every `C_y`, `η > 0` and `ρ` there is `A₀` such that for every `D'`, eventually along `L`, every
row point `q` off-axis (with `A₀, D', C_y`) has `WeakBckwdsDevAlmostFlatAt … q η ρ`.

*Why true.* By contradiction and a sub-subsequence: the rows `𝔽`-converge to the static split
cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ∈ [2π e^{-Y}, 2π]`, smoothly on its regular part; `qₖ → q∞`
(`D'`), `ν_{pₖ, T'ₖ} → μ` with `∫ y∞ dμ_{t∞} ∈ [-C_y, C_y]` (heat equation for `y`,
L²-Poincaré and inherited gradient bounds, line 7258) and `∫ d(q∞, ·) dμ_{t∞} ≤ C_y`, so
`|y∞(q∞)| ≤ 2 C_y + C` (`y∞` is a splitting coordinate). Hence `q∞` has cone radius
`≥ √((A₀ - C)² - (2 C_y + C)²) ≥ 10 (ρ + 1) / sin(min (θ/2) (π/2))` for `A₀ ≥ A₀(C_y, ρ, Y)`, so
`B(q∞, 4ρ) × [-133, -1]` is flat, static, regular and isometric to a Euclidean ball;
smooth convergence makes `|Rm| ≤ η` and the volume ratio `≥ 1 - η` on the row balls, and
row balls `B_s(qₖ, ρ)` lie in the image of `B(q∞, 2ρ)` (a path leaving it has length `> ρ`).
*Size:* 300–450 lines over the slab-limit structure; same input as J562's (S-a2)
`WeakBckwdsDevSlabLimitSliceConeProductStatement` / (S-a3) `SliceConeAxisSingularStatement`
(regular part = flat cone product) plus point/kernel compactness. -/
def WeakBckwdsDevOffAxisAlmostFlatStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy η ρ : ℝ, 0 < η → ∃ A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ q : (X (L.subsequence k)).data.M,
      WeakBckwdsDevOffAxisAt (X (L.subsequence k)) (y (L.subsequence k))
        (t (L.subsequence k)) A₀ D' Cy q →
      WeakBckwdsDevAlmostFlatAt (X (L.subsequence k)) (t (L.subsequence k)) q η ρ

variable (E) in
/-- **Child (OA-H): pole drift on an almost flat neighbourhood** (one closed Ricci flow, no
limits; Bamler III l.7270–7277 in row form). In dimension `n` there are `η > 0`, `ρ`, `B₀` such
that for every row `X`, `kernelStart ≤ s₀ ≤ t ≤ T`, `T - 131 ≤ s₀`, and `q` with
`WeakBckwdsDevAlmostFlatAt X t q η ρ`: `∫ d_{s₀}(q, ·) dν_{q, t; s₀} ≤ B₀`.

*Why true.* `τ = t - s₀ ≤ 131`; `τ = 0` is `δ_q`. Perelman's Harnack
`K(q, t; ·, s₀) ≥ (4πτ)^{-n/2} e^{-ℓ}` with `ℓ(w, τ) ≤ (1 + δ) d²_{s₀}(q, w)/(4τ) + δ` along
`g_{s₀}`-segments (they stay where `|Rm| ≤ η`; distance distortion `e^{C η 131}`), and the
volume ratio `≥ 1 - η` with Bishop–Gromov, give `ν_{q, t; s₀}(B_{s₀}(q, r(n)√τ)) ≥ 3/4`; an
`H_n`-centre `z` has `ν(B(z, 2√(H_n τ))) ≥ 3/4`, so `d_{s₀}(q, z) ≤ (r + 2√H_n)√τ` and
`∫ d_{s₀}(q, ·) dν ≤ (r + 3√H_n)√131 =: B₀`. *Split:* (OA-H1) Harnack mass lower bound
(needs Perelman's reduced-distance Harnack, not in Lean; 600+), (OA-H2) mass `≥ 3/4` on
`B(q, r)` + `H_n`-centre ⇒ first moment (`IsHnCenter.one_sub_variance_div_le_ball_mass`,
60–100). *Refute note:* flat `ℝⁿ`: `∫ |q - ·| dN(q, 2τ) ≤ √(2nτ)`; flat tori are covered by
the volume clause. -/
def WeakBckwdsDevAlmostFlatPoleDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → ∃ η ρ B₀ : ℝ, 0 < η ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), Icc X.kernelStart X.time ⊆ X.domain.regular →
  ∀ (t s₀ : ℝ) (q : X.data.M), X.kernelStart ≤ s₀ → s₀ ≤ t → t ≤ X.time →
    X.time - 131 ≤ s₀ → WeakBckwdsDevAlmostFlatAt X t q η ρ →
    (∫ w, weakBckwdsDevDist X s₀ q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) ≤ B₀

/-! ## Row-level steps -/

/-- **Kantorovich–Rubinstein through a pivot.** For `1`-Lipschitz `h` (for `d_s`) and
probability measures `μ, ν`: `∫ h dμ - ∫ h dν ≤ ∫ d_s(q, ·) dμ + ∫ d_s(q, ·) dν`. -/
theorem integral_sub_le_pivot_add_of_lipschitz (X : ClosedUnitRicciSource.{u} E) (s : ℝ)
    (μ ν : ProbabilityMeasure X.data.M) (q : X.data.M) (h : X.data.M → ℝ)
    (hlip : ∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) :
    (∫ w, h w ∂(μ : Measure X.data.M)) - ∫ w, h w ∂(ν : Measure X.data.M) ≤
      (∫ w, weakBckwdsDevDist X s q w ∂(μ : Measure X.data.M)) +
        ∫ w, weakBckwdsDevDist X s q w ∂(ν : Measure X.data.M) := by
  have hf : ∀ a b, edist (h a) (h b) ≤ riemannianEDistOf (X.data.S.base.metric s) a b := by
    intro a b
    rw [edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (X.data.S.base.metric s) a b)]
    exact ENNReal.ofReal_le_ofReal (hlip a b)
  have hW := (riemannianWassersteinOne_le_iff_lipschitz (X.data.S.base.metric s) μ ν
    (riemannianWassersteinOne (X.data.S.base.metric s) μ ν)).mp le_rfl h hf
  have hW' := (ENNReal.ofReal_le_iff_le_toReal (riemannianWassersteinOne_ne_top _ _ _)).mp hW
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s) μ
    (Measure.dirac q).toProbabilityMeasure ν
  rw [riemannianWassersteinOne_comm (X.data.S.base.metric s) μ
    (Measure.dirac q).toProbabilityMeasure,
    riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  exact hW'.trans htri

/-- **Base moment through a far pole.** For `kernelStart ≤ t ≤ T`:
`∫ d_t(q, ·) dν_{x, T; t} ≤ ∫ d_t(q, ·) dν_{x', T; t} + d_T(x, x')` (`W₁` triangle and `W₁`
monotonicity of `(δ_x, δ_{x'})` from `T` to `t`). -/
theorem integral_weakBckwdsDevDist_base_le_pole_add (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {t : ℝ}
    (hat : X.kernelStart ≤ t) (htT : t ≤ X.time) (x' q : X.data.M) :
    ∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t) ≤
      (∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' t)) +
      weakBckwdsDevDist X X.time X.data.basepoint x' := by
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ v ∈ Ioo t X.time, ∀ (p : X.data.M) (w : TangentSpace 𝓘(ℝ, E) p),
      -2 * ricciTensor (X.data.S.base.metric v) p w w ≤
        deriv (fun u => (X.data.S.base.metric u).inner p w w) v := by
    intro v hv p w
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨hat.trans_lt hv.1, hv.2⟩⟩ p w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hm := X.isKernel.wassersteinOne_mixture_le hg hat htT le_rfl hSR
    (Measure.dirac X.data.basepoint).toProbabilityMeasure (Measure.dirac x').toProbabilityMeasure
  rw [conjugateKernelMixture_dirac, conjugateKernelMixture_dirac,
    riemannianWassersteinOne_dirac_dirac] at hm
  have hm' := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) hm
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric t)
    (Measure.dirac q).toProbabilityMeasure
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hat htT le_rfl x')
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hat htT le_rfl
      X.data.basepoint)
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_comm (X.data.S.base.metric t)] at htri
  exact htri.trans (add_le_add le_rfl hm')

/-! ## Glue -/

/-- **(PD-b) over the shared Prop.** The pole is `(q, t)` itself: `ν_{q, t; t} = δ_q`. -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_offAxis
    (hOA : WeakBckwdsDevOffAxisPoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B, A₀, hOA'⟩ := hOA n hdim h2n Y X D ε y U ψ hrows t ht L hL (max Cy 0)
  refine ⟨B, A₀, fun D' => ?_⟩
  filter_upwards [hOA' D'] with k hk s₀ hs₀ q hA hD hy
  refine hk s₀ hs₀ q ⟨hA, hD, q, t (L.subsequence k), le_rfl, ?_, fun j => ?_, ?_⟩
  · linarith [(ht (L.subsequence k)).1]
  · exact (hy j).trans (le_max_left _ _)
  · simp only [conjugateKernelMeasure_self, integral_dirac, weakBckwdsDevDist,
      riemannianEDistOf_self, ENNReal.toReal_zero]
    exact le_max_right _ _

/-- **(PD) over the shared Prop.** Given `C₀`, use `C_y = max C₀ 0`, `A₁ = A₀ + C₀`,
`D' = C₀ + R` and the pole `(x', T)`. -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_offAxis
    (hOA : WeakBckwdsDevOffAxisPoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  obtain ⟨B, A₀, hOA'⟩ := hOA n hdim h2n Y X D ε y U ψ hrows t ht L hL (max C₀ 0)
  refine ⟨B, A₀ + C₀, fun A hA R x' hx' => ?_⟩
  filter_upwards [hOA' (C₀ + R), L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.eventually_slice ht)]
    with k hk hfar hsl s₀ hs₀ q hq
  obtain ⟨hR, ⟨h, hlip, hsep⟩, hy⟩ := hfar
  have hKR := integral_sub_le_pivot_add_of_lipschitz (X (L.subsequence k)) (t (L.subsequence k))
    (conjugateKernelProbability (X (L.subsequence k)).data.S.base.metric
      (X (L.subsequence k)).kernel (X (L.subsequence k)).isKernel hsl.1 hsl.2 le_rfl
      (x' (L.subsequence k)))
    (conjugateKernelProbability (X (L.subsequence k)).data.S.base.metric
      (X (L.subsequence k)).kernel (X (L.subsequence k)).isKernel hsl.1 hsl.2 le_rfl
      (X (L.subsequence k)).data.basepoint) q h hlip
  simp only [coe_conjugateKernelProbability] at hKR
  have hbase := integral_weakBckwdsDevDist_base_le_pole_add (X (L.subsequence k))
    (hrows.regular _) hsl.1 hsl.2 (x' (L.subsequence k)) q
  refine hk s₀ hs₀ q ⟨by linarith, by linarith, x' (L.subsequence k),
    (X (L.subsequence k)).time, hsl.2, le_rfl, fun j => ?_, hq.trans (le_max_left _ _)⟩
  rw [hy j, abs_zero]
  exact le_max_right _ _

/-- **Shared Prop over (OA-G) and (OA-H).** Take `η, ρ, B₀` from (OA-H) and `A₀` from (OA-G)
at `(C_y, η, ρ)`; eventually `Dᵢ ≥ 131`, so `kernelStart ≤ T - 131 ≤ s₀`. -/
theorem weakBckwdsDevOffAxisPoleDrift_of_children
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E)
    (hH : WeakBckwdsDevAlmostFlatPoleDriftStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleDriftStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨η, ρ, B₀, hη, hH'⟩ := hH n hdim
  obtain ⟨A₀, hG'⟩ := hG n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  refine ⟨B₀, A₀, fun D' => ?_⟩
  filter_upwards [hG' D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin s₀ hs₀ q hq
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  exact hH' (X (L.subsequence k)) (hrows.regular _) (t (L.subsequence k)) s₀ q has hs₀.2
    (by linarith [(ht (L.subsequence k)).1]) hs₀.1 (hk q hq)

/-- **(PD) over (OA-G) and (OA-H).** -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_children
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E)
    (hH : WeakBckwdsDevAlmostFlatPoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleDrift_of_offAxis (weakBckwdsDevOffAxisPoleDrift_of_children hG hH)

/-- **(PD-b) over (OA-G) and (OA-H).** -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_children
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E)
    (hH : WeakBckwdsDevAlmostFlatPoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeBasePoleDrift_of_offAxis (weakBckwdsDevOffAxisPoleDrift_of_children hG hH)

end RicciFlow.Bamler.Structure
