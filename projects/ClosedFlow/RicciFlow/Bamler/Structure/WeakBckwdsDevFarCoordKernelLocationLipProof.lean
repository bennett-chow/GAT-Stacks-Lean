/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarCoordBoundProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof
import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
import RicciFlow.Bamler.Transport.IntervalKernelLocation
import RicciFlow.MeasureTheory.WassersteinOne.Compact
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds

/-! # (KL) and (lip) of hFarCoord (job J570)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7288; Bamler I, arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`.

**(KL) is false as stated.** `WeakBckwdsDevRowWorldlineKernelLocationStatement`
(`WeakBckwdsDevNoExpansionFarCoordBoundProof.lean:118`) quantifies over every
`ClosedUnitRicciSource`, and such a source does not require the kernel slab
`[kernelStart, time]` to lie in its time domain: off the domain the metric family is
unconstrained, and the kernel contract only asks for the heat kernel of that family.
Counterexample: the flat torus `T = ℝⁿ/10ℤⁿ`, domain `[10, 11]` (static, a Ricci flow),
`g(t) = c(t) g₀` with `c` smooth, `c = 1` on `[-1/2, ∞)`, `c(-1) = N²`, `kernelStart = s = -1`,
`time = 0`, the kernel of `∂ₜ = c(t)⁻¹ Δ₀`. Then `|Rm| = 0` (`K = 0` works), `T - s = 1`, and for
`h = d_s(p, ·) = N d₀(p, ·)`, `∫ h dν_{p,0; -1} = N ∫ d₀(p, ·) dγ_τ ≥ N m₀` with
`τ = ∫ c⁻¹ ∈ [1/2, 1]` and `m₀ > 0`, while `h(p) + C₁ = C₁` is fixed: false for large `N`.

**Repair (proved here).** With the slab regular, `Icc kernelStart time ⊆ domain.regular`
(field `regular` of `WeakBckwdsRowHyps`, so every consumer has it),
`weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab` proves the (KL) conclusion. Then
`weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'` and
`weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv'` close the concentration and
hFarCoord over (WC-x′) and (lip) alone ((Q-E) is the proved `weakBckwdsDevFarPoleGradEnergyAge`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (KL) on a regular kernel slab -/

/-- **(KL) on a regular kernel slab** (Bamler I `Prop_Var_location_Ric_bound`). For every `K`
there is `C₁` such that on every row whose kernel slab is regular, at every slice `s` of the
slab with `T - s ∈ [1, 2]` and every `p` with `|Rm| ≤ K` on `B_T(p, 1) × [s, T]`,
`∫ h dν_{p,T; s} ≤ h(p) + C₁` for every `1`-Lipschitz `h` of `d_s`.

`kernel_worldline_wasserstein_le_on` with `r = √(T - s) ∈ [1, √2]`, `α = 1/2` and the Ricci cap
`|Ric| ≤ n² max K 0 ≤ K'/r²`, `K' = 2 n² max K 0`, then Kantorovich–Rubinstein. -/
theorem weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab
    [NeZero (Module.finrank ℝ E)] (K : ℝ) : ∃ C₁ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (p : X.data.M),
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    X.kernelStart ≤ s → X.time - s ∈ Icc (1 : ℝ) 2 →
    (∀ σ ∈ Icc s X.time, ∀ z : X.data.M, weakBckwdsDevDist X X.time p z < 1 →
      Real.sqrt (normSq0S (X.data.S.base.metric σ) z 4 (X.data.S.base.rm04 σ z)) ≤ K) →
    ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s) ≤
        h p + C₁ := by
  set nR : ℝ := (Module.finrank ℝ E : ℝ) with hnR
  set K' : ℝ := 2 * (Real.sqrt (nR ^ 4) * max K 0) with hK'
  set α : ℝ := 1 / 2 with hα
  set C₀ : ℝ := max (RicciFlow.Bamler.Transport.localKernelLocationConstant
    (Module.finrank ℝ E) α K') 0 with hC₀
  refine ⟨2 * C₀, ?_⟩
  intro X s p hreg hks hTs hcurv h hh
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hslab : X.HasRegularKernelSlab := ⟨by linarith [hTs.1], hreg⟩
  have hflow := X.isRicciFlowOn_kernelSlab hslab
  have hkernel := X.isEvolvingHeatKernelOn_kernelSlab hslab
  have ha0 : 0 < X.time - s := by linarith [hTs.1]
  set r : ℝ := Real.sqrt (X.time - s) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ha0
  have hr2 : r ^ 2 = X.time - s := Real.sq_sqrt ha0.le
  have hr2le : r ^ 2 ≤ 2 := by rw [hr2]; exact hTs.2
  have hrle : r ≤ 2 := by nlinarith
  have hTr : X.time - r ^ 2 = s := by rw [hr2]; ring
  have hs' : X.time - r ^ 2 ∈ Icc X.kernelStart X.time := by
    rw [hTr]; exact ⟨hks, by linarith⟩
  have hT : X.time ∈ Icc X.kernelStart X.time := ⟨by linarith [hTs.1], le_rfl⟩
  have hα0 : (0 : ℝ) < α := by norm_num
  have hαr : α * r ≤ 1 := by rw [hα]; linarith
  have hRic : ∀ σ ∈ Icc (X.time - r ^ 2) X.time, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric X.time) p y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (X.data.S.base.metric σ) y 2
          (metricRicciAt (X.data.S.base.metric σ) y)) ≤ K' / r ^ 2 := by
    intro σ hσ y hy
    rw [hTr] at hσ
    have hy1 : weakBckwdsDevDist X X.time p y < 1 := by
      have h1 := hy.trans_le (ENNReal.ofReal_le_ofReal hαr)
      have h2 := (ENNReal.toReal_lt_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)
        ENNReal.ofReal_ne_top).2 h1
      rwa [ENNReal.toReal_ofReal zero_le_one] at h2
    have hb := hcurv σ hσ y hy1
    have h1 := CheegerGromovCompactness.sqrt_normSq0S_ricCovTower_le_curvDerivNorm
      (X.data.S.base.metric σ) 0 y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at h1
    have h2 : Real.sqrt (normSq0S (X.data.S.base.metric σ) y 2
        (metricRicciAt (X.data.S.base.metric σ) y)) ≤ Real.sqrt (nR ^ 4) * max K 0 := by
      refine le_trans h1 ?_
      exact mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    refine h2.trans ?_
    rw [le_div_iff₀ (by positivity), hK']
    have hp : 0 ≤ Real.sqrt (nR ^ 4) * max K 0 :=
      mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
    nlinarith
  have hloc := RicciFlow.Bamler.Transport.kernel_worldline_wasserstein_le_on hn hflow
    ordConnected_Icc X.kernel hkernel hr0 hα0 hs' hT p hRic
  obtain ⟨νP, hνP, hW⟩ : ∃ νP : ProbabilityMeasure X.data.M,
      (νP : Measure X.data.M) =
        conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p (X.time - r ^ 2) ∧
      riemannianWassersteinOne (X.data.S.base.metric (X.time - r ^ 2)) νP
          (Measure.dirac p).toProbabilityMeasure ≤
        ENNReal.ofReal (RicciFlow.Bamler.Transport.localKernelLocationConstant
          (Module.finrank ℝ E) α K' * r) := ⟨_, rfl, hloc⟩
  rw [hTr] at hνP hW
  rw [← hνP]
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have hlip : LipschitzWith 1 h := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  have hKR := (ProbabilityMeasure.wassersteinOne_le_iff_lipschitz νP
    (Measure.dirac p).toProbabilityMeasure _).1 hW h hlip
  have hpos := (mul_pos (RicciFlow.Bamler.Transport.localKernelLocationConstant_pos
    (Module.finrank ℝ E) (K := K') hα0) hr0).le
  rw [ENNReal.ofReal_le_ofReal_iff hpos] at hKR
  have hd : ∫ x, h x ∂((Measure.dirac p).toProbabilityMeasure : Measure X.data.M) = h p := by
    simp
  rw [hd] at hKR
  have hCle : RicciFlow.Bamler.Transport.localKernelLocationConstant (Module.finrank ℝ E) α K'
      ≤ C₀ := le_max_left _ _
  have hC0 : 0 ≤ C₀ := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hCle hr0.le, mul_le_mul_of_nonneg_left hrle hC0]

/-! ## The concentration and hFarCoord over (WC-x′) -/

/-- **The concentration child from (WC-x′)** and the proved slab (KL). -/
theorem weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, K, hK⟩ := hcurv n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, hC₁⟩ := weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab (E := E) K
  refine ⟨A₀, C₁, fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  filter_upwards [hK A hA R x' hx',
    hσ.eventually (hrows.window_tendsto.eventually_ge_atTop 2)] with i hi hDi
  have h1 := (ht (L.subsequence i)).1
  have h2 := (ht (L.subsequence i)).2
  have h3 := hrows.kernel_start (L.subsequence i)
  exact hC₁ (X (L.subsequence i)) (t (L.subsequence i)) (x' (L.subsequence i))
    (hrows.regular (L.subsequence i)) (by linarith) (ht (L.subsequence i)) hi

/-- **hFarCoord over (WC-x′) and (lip).** (KL) is replaced by the proved slab version and
(Q-E) by the proved `weakBckwdsDevFarPoleGradEnergyAge`. -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv'
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E)
    (hlip : WeakBckwdsDevNoExpansionFarCoordLocalLipStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_children
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv' hcurv)
    (weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children weakBckwdsDevFarCoordPolePoincare
      (weakBckwdsDevFarCoordPoleGradEnergy_of_age weakBckwdsDevFarPoleGradEnergyAge))
    hlip

/-! ## (lip): truth and guard check, and the split

**Truth.** (lip) is true (paper check of its docstring route): for `A ≥ A₀(conc)` the kernel
`ν' = ν_{x'ᵢ,Tᵢ; tᵢ}` is concentrated, `∫ d_{tᵢ}(x'ᵢ, ·) dν' ≤ C₁`, so every `w` with
`d_{tᵢ}(x'ᵢ, w) < ρ + 1` has `d_{W₁}^{g_s}(ν_{xᵢ,Tᵢ; s}, ν_{w,tᵢ; s}) ≤ R + C₁ + ρ + 1`
for `s ≤ tᵢ`;
the inherited splitting bound and `□|∇yₐ|² ≤ 0` give `|∇yₐ|²(w, tᵢ) ≤ 1 + o(1) ≤ 4`; integrating
along almost minimizing curves, which stay in `B(x'ᵢ, tᵢ, ρ + 1)`, gives the constant `2`.
Static flat rows: `yₐ` affine with `|∇yₐ| = 1`.

**Guard.** No closer of (lip) existed. The split below uses the concentration child only through
`weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'` ((WC-x′) + the proved slab
(KL)), never K1/K1-a/SC/FX/PW-*/WC1/WC2/D/D-K/K′, `LemWeakBckwdsPseudo`, hstar or
`hessTensorAt`. The two children mention none of them. -/

variable (E) in
/-- **(lip-G) The splitting coordinates have `|∇yₐ|² ≤ 4` near a concentrated pole at the
slice** (Bamler III, lines 7262–7276, step (iii); `Prop_inheriting_bounds` l.2586,
`Prop_properties_splitting_map` l.3824). For rows with (i)–(v), slices of age
`Tᵢ - tᵢ ∈ [1, 2]`, `R`, `C₁` and points `x'ᵢ` with, eventually, `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and
`∫ h dν_{x'ᵢ,Tᵢ; tᵢ} ≤ h(x'ᵢ) + C₁` for every `1`-Lipschitz `h` of `d_{tᵢ}`: for every `ρ`,
eventually `|∇yᵢₐ|²(w, tᵢ) ≤ 4` for every `a` and every `w` with `d_{tᵢ}(x'ᵢ, w) < ρ`.

*Why true.* `W₁` monotonicity (Ricci flow) and the triangle inequality give
`d_{W₁}^{g_s}(ν_{xᵢ,Tᵢ; s}, ν_{w,tᵢ; s}) ≤ d_{W₁}^{g_{tᵢ}}(ν_{xᵢ,Tᵢ; tᵢ}, δ_w) ≤ R + C₁ + ρ` for
`s ≤ tᵢ`. With the entropy bound `-Y`, the inheritance of the `εᵢ`-strong splitting at
`(xᵢ, Tᵢ)` gives `∫ |∇yᵢₐ|²(·, s) dν_{w,tᵢ; s} ≤ 1 + Ψ(εᵢ | Y, R + C₁ + ρ)` on a band of
`s ∈ [tᵢ - 4, tᵢ - 3]` (as in J558's (Q-E), with the pole at `(w, tᵢ)` instead of `(x'ᵢ, Tᵢ)`),
and `□|∇yₐ|² = -2|∇²yₐ|² ≤ 0` with the kernel's reproduction gives
`|∇yₐ|²(w, tᵢ) ≤ ∫ |∇yₐ|²(·, s) dν_{w,tᵢ; s}`. Eventually `Ψ ≤ 3`, uniformly in `w`.

*Refute note.* Static flat `ℝⁿ`, `yₐ = xₐ`: `|∇yₐ|² = 1`. No `A`, no `L`, no far hypothesis.
*Size.* 200–300 lines (the (Q-E) pole transfer at a time-shifted pole, and the subsolution
bound); split the subsolution bound (generic, one row) first. -/
def WeakBckwdsDevFarSliceGradBoundStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (R C₁ : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      ∀ h : (X i).data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist (X i) (t i) a b) →
        ∫ z, h z ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (x' i) (t i)) ≤ h (x' i) + C₁) →
    ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ (a : Fin (n - 2)) (w : (X i).data.M),
      weakBckwdsDevDist (X i) (t i) (x' i) w < ρ →
        ((X i).data.S.base.metric (t i)).inner w
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) w)
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) w) ≤ 4

variable (E) in
/-- **(lip-I) Local Lipschitz bound from a gradient bound on a ball** (generic Riemannian
geometry). On a closed connected manifold with a smooth metric `g`, a smooth `f` with
`|∇f|² ≤ L²` on the open ball `B(x, ρ)` satisfies `|f(w) - f(x)| ≤ L d(x, w)` for every
`w ∈ B(x, ρ)`.

*Why true.* For `δ > 0` with `d(x, w) + δ < ρ`, an admissible curve from `x` to `w` of length
`< d(x, w) + δ` stays in `B(x, ρ)` (each point is within its partial length of `x`), so
`|f(w) - f(x)| ≤ ∫ |df(γ')| ≤ L · length`; let `δ → 0`. The global version is
`Riemannian.lip_of_grad_norm_le` (used by `lipschitz_sqrt_of_gradient_norm_le`); localize its
curve argument.
*Refute note.* `w = x`: `0 ≤ 0`. Only points of the ball are claimed (outside it the gradient is
unconstrained). *Size.* 80–150 lines. -/
def RiemannianLocalLipOfGradBoundStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ (x : M) (ρ L : ℝ), 0 ≤ L →
    (∀ w, (riemannianEDistOf g x w).toReal < ρ →
      g.inner w (gradientFun g f w) (gradientFun g f w) ≤ L ^ 2) →
    ∀ w, (riemannianEDistOf g x w).toReal < ρ →
      |f w - f x| ≤ L * (riemannianEDistOf g x w).toReal

/-- **(lip) over the concentration child, (lip-G) and (lip-I).** Along `L`'s indices,
(lip-G) at radius `ρ + 1` bounds `|∇yₐ|² ≤ 4` on `B(x'ᵢ, tᵢ, ρ + 1)`; the slice `yₐ(·, tᵢ)` is
smooth (`tᵢ ∈ [Tᵢ - Dᵢ, Tᵢ]` once `Dᵢ ≥ 2`), and (lip-I) with `L = 2` gives the bound. -/
theorem weakBckwdsDevNoExpansionFarCoordLocalLip_of_children
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E)
    (hgrad : WeakBckwdsDevFarSliceGradBoundStatement.{u} E)
    (hlipI : RiemannianLocalLipOfGradBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordLocalLipStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' ρ => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hG := hgrad n hdim h2n Y (fun i => X (L.subsequence i)) (fun i => D (L.subsequence i))
    (fun i => ε (L.subsequence i)) (fun i => y (L.subsequence i))
    (fun i => U (L.subsequence i)) (fun i => ψ (L.subsequence i)) (hrows.comp hσ)
    (fun i => t (L.subsequence i)) (fun i => ht (L.subsequence i)) R C₁
    (fun i => x' (L.subsequence i))
    (((hσ.eventually hx').and (hC A hA R x' hx')).mono fun i hi => ⟨hi.1.1, hi.2⟩) (ρ + 1)
  filter_upwards [hG, hσ.eventually (hrows.window_tendsto.eventually_ge_atTop 2)] with i hi hDi
  intro a w hw
  have hmem : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - D (L.subsequence i)) (X (L.subsequence i)).time :=
    ⟨by linarith [(ht (L.subsequence i)).2], by linarith [(ht (L.subsequence i)).1]⟩
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (L.subsequence i) a (t (L.subsequence i))) :=
    (hrows.smooth (L.subsequence i) a).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) fun x => ⟨hmem, mem_univ x⟩
  exact hlipI (X (L.subsequence i)).data.M
    ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i)))
    (y (L.subsequence i) a (t (L.subsequence i))) hsm (x' (L.subsequence i)) (ρ + 1) 2
    (by norm_num) (fun w' hw' => (hi a w' hw').trans (by norm_num)) w
    (lt_of_le_of_lt hw (lt_add_one ρ))

/-- **hFarCoord over (WC-x′), (lip-G) and (lip-I).** -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_sliceGrad
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E)
    (hgrad : WeakBckwdsDevFarSliceGradBoundStatement.{u} E)
    (hlipI : RiemannianLocalLipOfGradBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv' hcurv
    (weakBckwdsDevNoExpansionFarCoordLocalLip_of_children
      (weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv' hcurv) hgrad hlipI)

end RicciFlow.Bamler.Structure
