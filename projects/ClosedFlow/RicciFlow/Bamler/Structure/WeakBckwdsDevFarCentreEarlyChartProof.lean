/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarChartSplit

/-! # (E12): early charts at the kernel centres of the far points, over (CB) and (FP)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7244–7283 (line 7272: the coordinate bound); Bamler II (arXiv:2102.07055) Thm 9.31.

Target: `WeakBckwdsDevFarCentreEarlyChartStatement` (E12,
`WeakBckwdsDevNoExpansionFarEarlyChartProof.lean`). Closed here
(`weakBckwdsDevFarCentreEarlyChart_of_children`) over

* **(CB-lo)** `WeakBckwdsDevCentreKernelDistLowerStatement` (one row): at an `Hₙ`-centre `z`
  of a far point `x'`, `A - √(Hₙ (T - s)) ≤ ∫ d_s(z, ·) dν_{x, T; s}`;
* **(CB-up)** `WeakBckwdsDevCentreKernelDistUpperStatement` (one row, regular slab):
  `∫ d_s(z, ·) dν_{x, T; s} ≤ √(Hₙ (T - s)) + d_T(x, x')` (`W₁`-monotonicity);
* **(CB-y)** `WeakBckwdsDevFarCentreCoordBoundStatement` (row family): `|yⱼ(tᵢ, z)| ≤ C`
  eventually at every `Hₙ`-centre `z` of `(x'ᵢ, Tᵢ)`, with `C` independent of `R`;
* **(FP)** the existing `WeakBckwdsDevStaticConeFarPointLimitStatement`.

The glue is the sub-subsequence argument (bad centres along a subsequence of `L` contradict
(FP) at `s₀ = tᵢ`) and the rescaling `Φ v = Ψ(λ v)` (`wideSlabChartRescale'`, the proved (RS)
with the explicit formula, so that the curvature bound on `Ψ`'s image passes to `Φ`'s image).

**Slice-level caveat (J571/J578).** (FP)'s docstring route reads the cone at slice level
(cone radius of the far limit point, Euclidean static ball). It must be proved through the
`ℛ`-level input (Thm 15.80 per link component, `d_{t*}` ≤ the length metric inside each
component of `ℛ_{t*}`, positive mass near the axis per component); (FP) is used here only as a
Prop, not through any proof.

Guard: no lemma proved through SC, SC-a, FX, WC1/WC2, PW-*, K′, D, D-K, K1, K1-a, `CurvBall` or
`Lem_weak_bckwds_pseudo` is used; no `hstar`, no `hessTensorAt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (CB-lo): a far point's centre is far from the base kernel** (Bamler III,
line 7216 (b), lines 7262–7268). On one row, for a slice `s` in the kernel slab and an
`Hₙ`-centre `z` of `(x', T)` at `s`: if `x'` is `A`-far at `s`
(`WeakBckwdsDevKernelFar X s A x'`), then
`A - √(Hₙ (T - s)) ≤ ∫ d_s(z, ·) dν_{x, T; s}`.

*Why true.* Let `h` be the `1`-Lipschitz witness. Then
`∫ h dν_{x'} ≤ h(z) + ∫ d_s(z, ·) dν_{x'} ≤ h(z) + √(Hₙ (T - s))` (Cauchy–Schwarz and the
centre's variance bound, `IsHnCenter.mean_distance_le`) and
`∫ h dν_x ≥ h(z) - ∫ d_s(z, ·) dν_x`; subtract.

*Refute note.* `x' = x` on a static row: no `A > √(Hₙ τ)` is far; for `A ≤ 0` the bound is
trivial. *Size.* 30–50 lines. -/
def WeakBckwdsDevCentreKernelDistLowerStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (s A : ℝ) (x' z : X.data.M),
    X.kernelStart ≤ s → s ≤ X.time →
    WeakBckwdsDevKernelFar X s A x' →
    IsHnCenter X.data.S.base.metric X.kernel x' X.time s z →
    A - Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) ≤
      ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s)

variable (E) in
/-- **Child (CB-up): the centre of a nearby point stays near the base kernel** (Bamler I,
arXiv:2008.07093v3, Lemma 2.7 / Prop. 3.? (`W₁`-monotonicity of conjugate heat kernels under
Ricci flow); Bamler III, lines 7262–7268). On one row whose slab `[s, T]` is regular, for a
slice `s` in the kernel slab and an `Hₙ`-centre `z` of `(x', T)` at `s`:
`∫ d_s(z, ·) dν_{x, T; s} ≤ √(Hₙ (T - s)) + d_T(x, x')`.

*Why true.* `∫ d_s(z, ·) dν_x ≤ ∫ d_s(z, ·) dν_{x'} + d_{W₁}^{g_s}(ν_{x', T; s}, ν_{x, T; s})`
(`d_s(z, ·)` is `1`-Lipschitz; Kantorovich–Rubinstein); the first term is
`≤ √(Hₙ (T - s))` (`IsHnCenter.mean_distance_le`), the second `≤ d_T(x, x')` by
`W₁`-monotonicity along the Ricci flow on `[s, T]` (the regularity hypothesis is needed; cf.
J570's counterexample to the slab-free (KL)).

*Refute note.* Static flat `ℝⁿ`: `z = x'` up to the variance, and
`∫ |z - ·| dν_x ≤ |z - x| + √(2nτ)`. *Size.* 60–120 lines (the `W₁`-monotonicity port). -/
def WeakBckwdsDevCentreKernelDistUpperStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (x' z : X.data.M),
    X.kernelStart ≤ s → s ≤ X.time → Icc s X.time ⊆ X.domain.regular →
    IsHnCenter X.data.S.base.metric X.kernel x' X.time s z →
    (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) +
        weakBckwdsDevDist X X.time X.data.basepoint x'

variable (E) in
/-- **Child (CB-y): the splitting coordinates are bounded at the centres of the far points**
(Bamler III, lines 7262–7276, line 7272). For rows with (i)–(v) and slices of age
`Tᵢ - tᵢ ∈ [1, 2]` there is `C` such that for every `R` and points `x'ᵢ` with, eventually,
`d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R` and `yᵢ(Tᵢ, x'ᵢ) = 0`, eventually `|yᵢⱼ(tᵢ, z)| ≤ C` for every `j` and
every `Hₙ`-centre `z` of `(x'ᵢ, Tᵢ)` at `tᵢ`. (`C` does not depend on `R`.)

*Why true (non-circular route).* (1) The proved second moment
`weakBckwdsDevNoExpansionFarCoordSecondMoment` gives `∫ yⱼ(tᵢ)² dν_{x'ᵢ; tᵢ} ≤ 5` eventually;
Chebyshev over the `n - 2` coordinates and the proved centre mass bound
`weakBckwdsDevCentre_mass_ball` (`≥ 4/5` on `B_{tᵢ}(z, r₀)`, `r₀ = (160 Hₙ + 1)/4`) give a point
`w` with `d_{tᵢ}(z, w) < r₀` and `|yⱼ(tᵢ, w)| ≤ K(n) = √(25 (n - 2) + 1)`. (2) For points `w'`
with `d_{tᵢ}(z, w') < r₀`, (CB-up) gives `d_{W₁}^{g_{tᵢ}}(ν_{xᵢ, Tᵢ; tᵢ}, δ_{w'}) ≤
√(2Hₙ) + R + r₀`, so, as in the (lip-G) route (`Prop_inheriting_bounds`, `□|∇yⱼ|² ≤ 0`, the pole
at `(w', tᵢ)`), `|∇yⱼ|²(w', tᵢ) ≤ 1 + Ψ(εᵢ | Y, R) ≤ 4` eventually; this is (lip-G) with the
pole concentration hypothesis replaced by the centre bound, and does NOT use (WC-x′), which
J578 reduced to (SC-E). (3) (lip-I) along the ball `B_{tᵢ}(z, r₀)`:
`|yⱼ(tᵢ, z)| ≤ K(n) + 2 r₀ =: C`.

*Refute note.* Static flat `ℝⁿ`, `yⱼ` affine with `yⱼ(x') = 0`: the centre is `x'`. Static
cone `C(S¹_θ) × ℝⁿ⁻²`: `|y(z)| ≤ d(z, x') ≤ √(2Hₙ)`. *Size.* 150–250 lines; split (2) first. -/
def WeakBckwdsDevFarCentreCoordBoundStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ C : ℝ, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ z : (X i).data.M,
      IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time (t i) z →
      ∀ j, |y i j (t i) z| ≤ C

/-! ## Rescaling with the explicit formula -/

/-- **(RS) with the formula.** `Φ v = Ψ(λ v)` on `B(0, ρ)`; as `wideSlabChartRescale`, plus
`Φ v = Ψ(λ • v)`. -/
theorem wideSlabChartRescale' (X : ClosedUnitRicciSource.{u} E) (S : Set ℝ) (lam ρ δ : ℝ)
    (hlam : 0 < lam)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞)
    (hsrc : Ψ.source = Metric.ball 0 (lam * ρ))
    (hctl : ∀ s ∈ S, WideSlabChartControlled X s δ Ψ) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E X.data.M) ∞,
      Φ.source = Metric.ball 0 ρ ∧ (∀ v, Φ v = Ψ (lam • v)) ∧
      ∀ s ∈ S, ∀ w ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        (lam * (1 - δ)) ^ 2 * ‖v‖ ^ 2 ≤
          (modelChangedMetric (X.data.S.base.metric s)).inner (Φ w)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v) ∧
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ w)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ w v) ≤ (lam * (1 + δ)) ^ 2 * ‖v‖ ^ 2 := by
  let Dl : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₘ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) lam
      hlam.ne').toContinuousLinearEquiv.toDiffeomorph
  let Φ := Dl.toPartialDiffeomorph.trans Ψ
  have hΦ : ∀ v, Φ v = Ψ (lam • v) := fun v => rfl
  have hmem : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ ↔
        lam • v ∈ Ψ.source := by
    intro v
    rw [hsrc, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hlam.le]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hlam, fun h => lt_of_mul_lt_mul_left h hlam.le⟩
  have hΦsrc : Φ.source = Metric.ball 0 ρ := by
    ext v
    change (v ∈ (univ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ∧
      lam • v ∈ Ψ.source) ↔ _
    exact ⟨fun h => (hmem v).2 h.2, fun h => ⟨mem_univ _, (hmem v).1 h⟩⟩
  refine ⟨Φ, hΦsrc, hΦ, fun s hs w hw v => ?_⟩
  have hmw : lam • w ∈ Ψ.source := (hmem w).1 (hΦsrc ▸ hw)
  have hΨm := (Ψ.mdifferentiableAt (by simp) hmw).hasMFDerivAt
  have hDm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => lam • w) w
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id w).const_smul lam)
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) Φ w v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) Ψ (lam • w) (lam • v) := by
    rw [show (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ModelChanged E X.data.M) =
      (Ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ModelChanged E X.data.M) ∘
        (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => lam • w) from rfl,
      (hΨm.comp w hDm).mfderiv]
    rfl
  rw [hmf, hΦ]
  obtain ⟨h1, h2⟩ := hctl s hs (lam • w) hmw (lam • v)
  rw [norm_smul, Real.norm_of_nonneg hlam.le] at h1 h2
  constructor
  · calc (lam * (1 - δ)) ^ 2 * ‖v‖ ^ 2 = (1 - δ) ^ 2 * (lam * ‖v‖) ^ 2 := by ring
      _ ≤ _ := h1
  · calc _ ≤ (1 + δ) ^ 2 * (lam * ‖v‖) ^ 2 := h2
      _ = (lam * (1 + δ)) ^ 2 * ‖v‖ ^ 2 := by ring

/-- Scale and precision `(1, η)` for `η ≤ 1`, `(η, 1/η)` for `η > 1`; also `δ ≤ η`. -/
theorem exists_wideSlabRescaleParams' {η : ℝ} (hη : 0 < η) :
    ∃ lam δ : ℝ, 0 < lam ∧ 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η ∧ (1 - η) ^ 2 ≤ (lam * (1 - δ)) ^ 2 ∧
      (lam * (1 + δ)) ^ 2 ≤ (1 + η) ^ 2 := by
  rcases le_or_gt η 1 with h | h
  · exact ⟨1, η, one_pos, hη, h, le_rfl, by rw [one_mul], by rw [one_mul]⟩
  · refine ⟨η, 1 / η, hη, by positivity, (div_le_one hη).2 h.le,
      ((div_le_one hη).2 h.le).trans h.le, le_of_eq ?_, le_of_eq ?_⟩
    · rw [mul_sub, mul_one, mul_one_div_cancel hη.ne']
      ring
    · rw [mul_add, mul_one, mul_one_div_cancel hη.ne']
      ring

/-! ## The closure -/

/-- **(E12) over (CB-lo), (CB-up), (CB-y) and (FP).** `A₀ = A₀^{FP} + √(2Hₙ)` with (FP) read at
`(C, λ r₁)`, `C` from (CB-y), `D' = √(2Hₙ) + R`. If bad centres recurred along `L`, extract a
subsequence of them on which (CB) holds, apply (FP) at `s₀ = tᵢ`, and rescale the resulting
`δ`-chart by `λ`: it is `η₀`-controlled on `B(0, r₁)` with `|Rm| ≤ δ ≤ η₀`, a contradiction. -/
theorem weakBckwdsDevFarCentreEarlyChart_of_children
    (hlo : WeakBckwdsDevCentreKernelDistLowerStatement.{u} E)
    (hup : WeakBckwdsDevCentreKernelDistUpperStatement.{u} E)
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevFarCentreEarlyChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL η₀ hη₀ r₁ hr₁
  obtain ⟨C, hC⟩ := hCy n hdim h2n Y X D ε y U ψ h t ht
  obtain ⟨lam, δ, hlam, hδ, hδ1, hδη, hblo, hbhi⟩ := exists_wideSlabRescaleParams' hη₀
  obtain ⟨A₀, hA₀⟩ :=
    hFP n hdim h2n Y X D ε y U ψ h t ht L hL C (lam * r₁) (mul_pos hlam hr₁)
  refine ⟨A₀ + Real.sqrt (Hn (Module.finrank ℝ E) * 2), fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hgood : ∀ᶠ i in atTop, ∀ z : (X i).data.M,
      IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time (t i) z →
      A₀ ≤ (∫ w, weakBckwdsDevDist (X i) (t i) z w
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i))) ∧
      (∫ w, weakBckwdsDevDist (X i) (t i) z w
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 2) + R ∧
      ∀ j, |y i j (t i) z| ≤ C := by
    filter_upwards [hx', h.eventually_slice ht,
      hC R x' (hx'.mono fun i hi => ⟨hi.1, hi.2.2⟩)] with i hi hsl hyi
    intro z hz
    have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - t i)) ≤
        Real.sqrt (Hn (Module.finrank ℝ E) * 2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ht i).2 (Hn_pos _).le)
    have hreg : Icc (t i) (X i).time ⊆ (X i).domain.regular := fun s hs =>
      h.regular i ⟨hsl.1.trans hs.1, hs.2⟩
    refine ⟨?_, ?_, hyi z hz⟩
    · have := hlo (X i) (t i) A (x' i) z hsl.1 hsl.2 hi.2.1 hz
      linarith
    · have := hup (X i) (t i) (x' i) z hsl.1 hsl.2 hreg hz
      linarith [hi.1]
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hφP⟩ :=
    Filter.extraction_of_frequently_atTop ((hσ.eventually hgood).and_frequently hbad)
  choose z hz using fun k => not_forall.mp (hφP k).2
  have hzc : ∀ k, IsHnCenter (X (L.subsequence (φ k))).data.S.base.metric
      (X (L.subsequence (φ k))).kernel (x' (L.subsequence (φ k)))
      (X (L.subsequence (φ k))).time (t (L.subsequence (φ k))) (z k) :=
    fun k => (not_imp.mp (hz k)).1
  obtain ⟨φ', -, hconv⟩ := hA₀ (Real.sqrt (Hn (Module.finrank ℝ E) * 2) + R) φ hφ
    (fun k => t (L.subsequence (φ k))) z
    (fun k => ⟨by linarith [(ht (L.subsequence (φ k))).2], le_rfl⟩)
    (fun k => ((hφP k).1 (z k) (hzc k)).1) (fun k => ((hφP k).1 (z k) (hzc k)).2.1)
    (fun k => ((hφP k).1 (z k) (hzc k)).2.2)
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  obtain ⟨Φ, hΦsrc, hΦ, hband⟩ := wideSlabChartRescale' (X (L.subsequence (φ (φ' k))))
    (Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))))
    lam r₁ δ hlam Ψ hsrc fun s hs => (hctl s hs).1
  refine (not_imp.mp (hz (φ' k))).2 ⟨Φ, hΦsrc, by rw [hΦ, smul_zero, h0],
    fun s hs => ⟨fun w hw v => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hband s hs w hw v
    have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
    exact ⟨(mul_le_mul_of_nonneg_right hblo hv).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right hbhi hv)⟩
  · have hlv : lam • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (lam * r₁) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hlam
    rw [hΦ]
    exact ((hctl s hs).2 _ hlv).trans hδη

/-- **(IG-SC) over (CB-lo), (CB-up), (CB-y) and (FP)**, through J573's
`weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart`. -/
theorem weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreBound
    (hlo : WeakBckwdsDevCentreKernelDistLowerStatement.{u} E)
    (hup : WeakBckwdsDevCentreKernelDistUpperStatement.{u} E)
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart
    (weakBckwdsDevFarCentreEarlyChart_of_children hlo hup hCy hFP)

end RicciFlow.Bamler.Structure
