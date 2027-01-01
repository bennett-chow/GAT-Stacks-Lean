/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevKernelSeparationLimitCentreLowerProof

/-! # (S-2l) over a moment-dominates-radius bound and a kernel mean bound (job J642)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7262–7277; `Thm_limit_from_almost_cone`, lines 5742–5770.

Target: (S-2l) `WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement`
(`WeakBckwdsDevKernelSeparationLimitCentreLowerProof.lean`). Write `ν_s` for the
distinguished conjugate heat flow of the slab limit, `ρ = weakBckwdsDevGaussRadius` (read from
the point `o` at time `0`), `ρ_s(w) = ρ(⟨s, w⟩)` and `M_s(w) = ∫ d_s(w, ·) dν_s`.

**Route verdict.** The pivot `d_s(z, ·)` → `M_s` is free: `M_s` is `1`-Lipschitz for `d_s` by
the triangle inequality, and `M_s(z) ≤ C₃` is the hypothesis. So the difficulty splits into
one distance statement and one kernel statement.
* (S-2l-m) `M_s ≥ ρ_s - C_m` on each slice. This is the only place that needs a LOWER bound
  on `d_s`. It is a sharp Gaussian lower bound for `K(o; ·)`, `f ≤ (d + C)²/(4τ)`, which is
  the Cao–Zhou bound on a shrinker. The smooth proof integrates `|∇ √(4τ f)| ≤ 1` along a
  minimizing geodesic. In the limit that needs geodesics of `d_s` inside `ℛ_s`, which is
  `d_s|ℛ = d_g` in disguise. The intrinsic tools fall short. `W₁` monotonicity and the
  Gaussian regularization law (`MetricFlow.gaussian_regularization`, the `Φ`-Lipschitz law
  for heat flows of indicators) give lower bounds on `d_s` only from kernel separation at
  earlier times. `H_n`-concentration and Bamler's Gaussian upper bound carry the constant `8`
  (or `8 + ε`), not `4`, and they bound `K` from above. We need `K` from below.
  The candidate route is the `Φ`-law with half-space sets `{y_j ≤ c}`. It is exact in the
  `ℝⁿ⁻²` factor: `Φ_T^{-1}(ν_{w; s - T}({y_j ≤ c})) = c - y_j(w)`. The 2-dimensional cone
  factor remains open there. This is mathematical, not implementational.
* (S-2l-k) `∫ ρ_s dν_{q∞; s} ≥ ρ(q∞) - C_k`. It is a pure kernel statement with no distance,
  and it says the apex radius is subharmonic along the kernel.
* Glue (proved here): `C_l = C_m + C_k + C₃`. Pointwise
  `ρ_s(w) - C_m ≤ M_s(w) ≤ d_s(z, w) + C₃`, integrated against `ν_{q∞; s}`, with
  integrability from (S-1) `weakBckwdsDevKernelSeparationLimitIntegrable`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1 or any spine box. No statement uses `d_s|ℛ = d_g`, a single-circle
link, time-shift invariance or `hessTensorAt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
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
/-- **Child (S-2l-m): the base moment dominates the Gaussian radius** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7262–7277; `Thm_limit_from_almost_cone`, lines 5742–5770).
Data of (S-2l). There is `C_m`, independent of the slab limit. Along every slab limit, for the
point `o` at time `0`, every time `s ∈ [-132, -1]` and every `w ∈ 𝒳_s`:
`ρ(⟨s, w⟩) - C_m ≤ ∫ d_s(w, ·) dν_s`.

*Why true.* Off `ℛ`, `ρ = 0`. On `ℛ_s`, the Gaussian form (F2-a) gives
`ρ² = 4|s| W∞ + q∞ + |y∞|² ≤ R²`, where `R` is the distance to the vertex of the metric cone
`C(N) × ℝⁿ⁻² = C(N * S^{n-3})` and `W∞ ≤ 0`. In the limit, `d_s` is the cone metric. So
`∫ d_s(w, ·) dν_s ≥ R(w) - ∫ R dν_s ≥ R(w) - (2n · 132)^{1/2}`. Take
`C_m = (264 n)^{1/2}`. A link with several circles changes nothing.

*Difficulty.* This child is the whole distance crux. It is a sharp (`4τ`) Gaussian lower
bound on `K(o; ·)` in terms of `d_s`. It must be proved without `d_s|ℛ = d_g`; see the
module docstring. *Size:* 250–400. -/
def WeakBckwdsDevLimitRadiusMomentLowerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ Cm : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ s : Rl.times, -132 ≤ (s : ℝ) → (s : ℝ) ≤ -1 →
  ∀ w : Rl.flow.Slice s,
    weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ - Cm ≤
      ∫ v, dist w v ∂(Rl.conjugate.probability s : Measure (Rl.flow.Slice s))

variable (E) in
/-- **Child (S-2l-k): the Gaussian radius is subharmonic along kernels, up to a constant**
(Bamler III, `Thm_limit_from_almost_cone`, lines 5742–5770). Data of (S-2l). There is `C_k`,
independent of the slab limit. Along every slab limit, take a point `q∞` with
`𝔱(q∞) ∈ [-2, -1]`, the point `o` at time `0` and a time `s ∈ [-132, 𝔱(q∞)]`. Then
`w ↦ ρ(⟨s, w⟩)` is `ν_{q∞; s}`-integrable, and `ρ(q∞) - C_k ≤ ∫ ρ(⟨s, ·⟩) dν_{q∞; s}`.

*Why true.* If `s = 𝔱(q∞)`, the kernel is `δ_{q∞}`. Otherwise, with `R` as in (S-2l-m),
`ρ(q∞) ≤ R(q∞)` and `ρ(⟨s, w⟩) ≥ R(w) - (528 |W∞|)^{1/2}`, since
`ρ² = R² + 4|s| W∞`, `|s| ≤ 132` and `W∞ ∈ [-Y, 0]`. `R` is the radial function of an
`n`-dimensional metric cone, so `ΔR = (n - 1)/R ≥ 0` on `ℛ`. It stays subharmonic across
the singular axis, which has codimension `2` and zero capacity. So
`∫ R dν_{q∞; s} ≥ R(q∞)` on the static flow. Integrability holds because `0 ≤ ρ ≤ R` has
finite `ν_{q∞; s}` second moment, and `ρ(⟨s, ·⟩)` is continuous on the open set `ℛ_s` and
`0` off it. Take `C_k = (528 Y)^{1/2}`. If `q∞ ∉ ℛ`, then `ρ(q∞) = 0`.

*Difficulty.* No distance enters. It needs the kernel `ν_{q∞; s}` on `ℛ_s` together with
`ν_{q∞; s}(𝒮_s) = 0`. *Size:* 150–250. -/
def WeakBckwdsDevLimitRadiusKernelMeanStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ Ck : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ qlim : Rl.flow.SpaceTime, (qlim.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
  ∀ o : Rl.flow.SpaceTime, (o.time : ℝ) = 0 →
  ∀ (s : Rl.times) (hs : s ≤ qlim.time), -132 ≤ (s : ℝ) →
    Integrable (fun w : Rl.flow.Slice s => weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩)
        (Rl.flow.kernel s qlim.time hs qlim.point) ∧
      weakBckwdsDevGaussRadius Rl n o qlim - Ck ≤
        ∫ w, weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ ∂(Rl.flow.kernel s qlim.time hs qlim.point)

/-! ## The glue -/

/-- The moment `∫ d(w, ·) dμ` is at most `d(w, z)` plus the moment at `z`. -/
theorem integral_dist_le_dist_add_integral_dist {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (w z : Z)
    (hw : Integrable (fun v => dist w v) μ) (hz : Integrable (fun v => dist z v) μ) :
    ∫ v, dist w v ∂μ ≤ dist w z + ∫ v, dist z v ∂μ := by
  calc ∫ v, dist w v ∂μ ≤ ∫ v, (dist w z + dist z v) ∂μ :=
        integral_mono hw ((integrable_const _).add hz) fun v => dist_triangle _ _ _
    _ = dist w z + ∫ v, dist z v ∂μ := by
        rw [integral_add (integrable_const _) hz, integral_const]
        simp

/-- **(S-2l) over (S-2l-m) and (S-2l-k).** Take `C_m` from (S-2l-m) and `C_k` from (S-2l-k),
and put `C_l = C_m + C_k + C₃`. For `w ∈ 𝒳_s`,
`ρ(⟨s, w⟩) - C_m ≤ ∫ d_s(w, ·) dν_s ≤ d_s(z, w) + C₃`. Integrate against `ν_{q∞; s}` and
apply (S-2l-k). -/
theorem weakBckwdsDevKernelSeparationLimitRadiusLower_of_children
    (hM : WeakBckwdsDevLimitRadiusMomentLowerStatement.{u} E)
    (hK : WeakBckwdsDevLimitRadiusKernelMeanStatement.{u} E) :
    WeakBckwdsDevKernelSeparationLimitRadiusLowerStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C₃
  obtain ⟨Cm, hCm⟩ := hM n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨Ck, hCk⟩ := hK n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨Cm + Ck + C₃, fun ξ hξ hD κ₀ Rl Cr hlim qlim hq o ho s hs h132 z hz => ?_⟩
  have hI := weakBckwdsDevKernelSeparationLimitIntegrable (E := E) n hdim h2n Y X D ε y U ψ
    hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim qlim s hs
  have hs1 : (s : ℝ) ≤ -1 := le_trans (show (s : ℝ) ≤ qlim.time from hs) hq.2
  obtain ⟨hρint, hρ⟩ := hCk ξ hξ hD κ₀ Rl Cr hlim qlim hq o ho s hs h132
  have hpt : ∀ w : Rl.flow.Slice s,
      weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩ - Cm - C₃ ≤ dist z w := by
    intro w
    have h1 := hCm ξ hξ hD κ₀ Rl Cr hlim o ho s h132 hs1 w
    have h2 := integral_dist_le_dist_add_integral_dist
      (Rl.conjugate.probability s : Measure (Rl.flow.Slice s)) w z (hI w).2 (hI z).2
    rw [dist_comm w z] at h2
    linarith
  set ν := Rl.flow.kernel s qlim.time hs qlim.point
  set ρs : Rl.flow.Slice s → ℝ := fun w => weakBckwdsDevGaussRadius Rl n o ⟨s, w⟩
  have hint1 : Integrable (fun w => ρs w - Cm) ν := hρint.sub (integrable_const Cm)
  have hint2 : Integrable (fun w => ρs w - Cm - C₃) ν := hint1.sub (integrable_const C₃)
  have hmono : ∫ w, (ρs w - Cm - C₃) ∂ν ≤ ∫ w, dist z w ∂ν := integral_mono hint2 (hI z).1 hpt
  have hcalc : ∫ w, (ρs w - Cm - C₃) ∂ν = ∫ w, ρs w ∂ν - Cm - C₃ := by
    rw [integral_sub hint1 (integrable_const C₃), integral_sub hρint (integrable_const Cm)]
    simp
  linarith

end RicciFlow.Bamler.Structure
