/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceKernelAtomsSplit
import RicciFlow.Bamler.Structure.LimitRowKernelJetChartBallProof
import RicciFlow.Bamler.Structure.LimitRowScalarChartGramC3BoundProof

/-! # The kernel-potential jet on compacta of `ℛ*`: the `f` atom, and a split (job J443)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`:
`density_lower`).

Target: (K-J) `LimitRowPotentialJetOnCompactStatement` (`WeakBckwdsDevRowSliceKernelAtomsSplit`).

Proved here:

* `limitRowPotentialJetOnCompact_of_atoms`: (K-J) is equivalent to the three single-atom
  statements `LimitRowSliceAtomJetOnCompactStatement` for `f`, `|∇f|²`, `Δf` (take the maximum
  of the three bounds; `LimitRowAtomJetAt.mono`);
* (KJ-f) `limitRowPotentialAtomJetOnCompact`, **unconditional**: the `f` atom, from the proved
  kernel jet `limitRowKernelJetOnCompact` (`K ≤ B`, `|∂_u K| ≤ B`, `|d_x K(v)| ≤ B |v|_g`), the
  floor `K ≥ c₀ > 0` of `density_lower`, the times `t(θ) ∈ [-Δ, -δ] ⊆ (w, 0)` on the compact
  `Q ⊆ ℛ*`, and the log rule (`LimitRow.potentialAtomJetAt`);
* `limitRowPotentialJetOnCompact_of_children`: (K-J) over the two remaining children (KJ-g),
  (KJ-Δ) below;
* `weakBckwdsDevRowLocalJetBoundC3'_of_potentialJet`: the hDevWA shared child (J)
  `WeakBckwdsDevRowLocalJetBoundC3Statement'` over (K-J) alone (the `R` atom's two children are
  the proved `limitRowScalarJetOnCompact`), and over (KJ-g), (KJ-Δ).

Open children (named `Prop`s here):

* (KJ-g) `LimitRowGradSqJetOnCompactStatement`: the `|∇f|²` atom on compacta;
* (KJ-Δ) `LimitRowLaplacianJetOnCompactStatement`: the `Δf` atom on compacta.

Jet order: the proved kernel jet is of order one (value, `∂_u`, `d_x`). `|∇f|² = |∇K|²/K²` has its
value bounded by it, but its `d_x` needs `∇²K` and its `∂_u` needs `∂_u ∇K` and `∂_u g`; `Δf =
|∇K|²/K² - ΔK/K` needs `ΔK` (order two) for its value and `∇ΔK`, `∂_u ΔK` (order three) for its
jet. Both follow, as `limitRowKernelJetOnCompact` does, from `density_joint`, `joint_metric` and
`time_vector` (`C^∞` convergence of the chart reads of `K`, `g` and `∂_t` on compact chart pieces)
at chart order three, with the floor of `density_lower`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, no
`NashRowStarCover`, `NashRowOriginalRadius*` or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Monotonicity of the atom jet in the bound -/

/-- The pointwise atom jet bound is monotone in the constant. -/
theorem LimitRowAtomJetAt.mono {Y : ℝ} {Z : LimitRow.{u} E Y} {a : Z.M → ℝ → ℝ} {x : Z.M}
    {σ B B' : ℝ} (h : LimitRowAtomJetAt Z a x σ B) (hB : B ≤ B') :
    LimitRowAtomJetAt Z a x σ B' := by
  obtain ⟨h0, ⟨d, hd, hdB⟩, h1, h2⟩ := h
  exact ⟨h0.trans hB, ⟨d, hd, hdB.trans hB⟩, h1,
    fun v => (h2 v).trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))⟩

/-! ## (K-J) from the three single atoms -/

/-- **(K-J) from the three single-atom jet bounds on compacta.** -/
theorem limitRowPotentialJetOnCompact_of_atoms
    (hf : LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetPotentialAtom)
    (hg : LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetGradSqAtom)
    (hl : LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetLaplacianAtom) :
    LimitRowPotentialJetOnCompactStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B₁, h₁⟩ := hf Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B₂, h₂⟩ := hg Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B₃, h₃⟩ := hl Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  refine ⟨max B₁ (max B₂ B₃), (h₁.and (h₂.and h₃)).mono fun k hk θ hθ => ?_⟩
  exact ⟨(hk.1 θ hθ).mono (le_max_left _ _),
    (hk.2.1 θ hθ).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (hk.2.2 θ hθ).mono ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ## The `f` atom at one point -/

/-- `|log y| ≤ |log a| + |log b|` for `0 < a ≤ y ≤ b`. -/
theorem abs_log_le_of_mem_Icc {a b y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    |Real.log y| ≤ |Real.log a| + |Real.log b| := by
  have h1 := Real.log_le_log ha hay
  have h2 := Real.log_le_log (ha.trans_le hay) hyb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

namespace LimitRow

variable {Y : ℝ}

/-- The bound of the `f` atom in terms of the kernel jet bound `B`, the kernel floor `c₀` and the
time window `-Δ ≤ σ ≤ -δ`. -/
def potentialAtomBound (n B c₀ δ Δ : ℝ) : ℝ :=
  |Real.log c₀| + |Real.log B| +
    n / 2 * (|Real.log (4 * Real.pi * δ)| + |Real.log (4 * Real.pi * Δ)|) + B / c₀ + n / 2 / δ

/-- **The `f` atom jet at one row point** from the order-one kernel jet, the kernel floor and a
time window `[-Δ, -δ]`, `δ > 0`, inside the smooth slab of the row. -/
theorem potentialAtomJetAt (Z : LimitRow.{u} E Y) (x : Z.M) {σ B c₀ δ Δ : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + σ) (hδ : 0 < δ) (hσδ : σ ≤ -δ)
    (hσΔ : -Δ ≤ σ) (hc₀ : 0 < c₀) (hfl : c₀ ≤ Z.K Z.p Z.T x (Z.T + σ))
    (hKB : Z.K Z.p Z.T x (Z.T + σ) ≤ B) (hR : |Z.kernelRate x σ| ≤ B)
    (hD : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      |mvfderiv 𝓘(ℝ, E) (fun x' => Z.K Z.p Z.T x' (Z.T + σ)) x v| ≤
        B * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v)) :
    LimitRowAtomJetAt Z (sliceJetPotentialAtom Y Z) x σ
      (potentialAtomBound (Module.finrank ℝ E : ℝ) B c₀ δ Δ) := by
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hKpos : 0 < Z.K Z.p Z.T x (Z.T + σ) := hc₀.trans_le hfl
  have hB0 : 0 < B := hKpos.trans_le hKB
  have hσ0 : σ < 0 := by linarith
  have hs : Z.T - (Z.T + σ) = -σ := by ring
  -- the pieces of the bound are nonnegative
  have p1 : 0 ≤ |Real.log c₀| := abs_nonneg _
  have p2 : 0 ≤ |Real.log B| := abs_nonneg _
  have p3 : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 *
      (|Real.log (4 * Real.pi * δ)| + |Real.log (4 * Real.pi * Δ)|) :=
    mul_nonneg hn0 (by positivity)
  have p4 : 0 ≤ B / c₀ := div_nonneg hB0.le hc₀.le
  have p5 : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 / δ := div_nonneg hn0 hδ.le
  unfold potentialAtomBound
  -- the kernel bounds
  have hlogK : |Real.log (Z.K Z.p Z.T x (Z.T + σ))| ≤ |Real.log c₀| + |Real.log B| :=
    abs_log_le_of_mem_Icc hc₀ hfl hKB
  have hlogT : |Real.log (4 * Real.pi * (Z.T - (Z.T + σ)))| ≤
      |Real.log (4 * Real.pi * δ)| + |Real.log (4 * Real.pi * Δ)| := by
    rw [hs]
    exact abs_log_le_of_mem_Icc (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hrate : |Z.kernelRate x σ / Z.K Z.p Z.T x (Z.T + σ)| ≤ B / c₀ := by
    rw [abs_div, abs_of_pos hKpos]
    calc |Z.kernelRate x σ| / Z.K Z.p Z.T x (Z.T + σ) ≤ B / Z.K Z.p Z.T x (Z.T + σ) :=
          div_le_div_of_nonneg_right hR hKpos.le
      _ ≤ B / c₀ := div_le_div_of_nonneg_left hB0.le hc₀ hfl
  -- the time derivative
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hd : HasDerivAt (fun w => Z.K Z.p Z.T x (Z.T + w)) (Z.kernelRate x σ) σ :=
    (hK.adjoint_hasDerivAt (r := Z.T + σ) ⟨hlo, by linarith⟩ le_rfl Z.p x).comp_const_add
      Z.T σ
  have hlin : HasDerivAt (fun w : ℝ => 4 * Real.pi * (Z.T - (Z.T + w))) (-(4 * Real.pi)) σ := by
    have h1 := (((hasDerivAt_id σ).const_add Z.T).const_sub Z.T).const_mul (4 * Real.pi)
    simpa using h1
  have hlin0 : 4 * Real.pi * (Z.T - (Z.T + σ)) ≠ 0 := by
    rw [hs]
    have : 0 < -σ := by linarith
    positivity
  have hf := (hd.log hKpos.ne').neg.sub
    ((hlin.log hlin0).const_mul ((Module.finrank ℝ E : ℝ) / 2))
  have hfrac : |-(4 * Real.pi) / (4 * Real.pi * (Z.T - (Z.T + σ)))| ≤ 1 / δ := by
    rw [hs, show -(4 * Real.pi) / (4 * Real.pi * -σ) = 1 / σ by
      field_simp [Real.pi_ne_zero, hσ0.ne]]
    rw [abs_div, abs_one, abs_of_neg hσ0]
    exact one_div_le_one_div_of_le hδ (by linarith)
  -- spatial smoothness of the kernel slice
  have hkc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x' => Z.K Z.p Z.T x' (Z.T + σ)) :=
    (hK.smooth.contMDiff_spatial hlo.le (by linarith) le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id)
  refine ⟨?_, ⟨_, hf, ?_⟩, ?_, ?_⟩
  · -- the value
    change |-Real.log (Z.K Z.p Z.T x (Z.T + σ)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z.T - (Z.T + σ)))| ≤ _
    have a1 := abs_le.1 hlogT
    have e1 := mul_le_mul_of_nonneg_left a1.2 hn0
    have e2 := mul_le_mul_of_nonneg_left a1.1 hn0
    have e3 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (4 * Real.pi *
      (Z.T - (Z.T + σ))))) hn0
    have e4 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (4 * Real.pi *
      (Z.T - (Z.T + σ))))) hn0
    have a2 := abs_le.1 hlogK
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (Real.log (4 * Real.pi * (Z.T - (Z.T + σ))))]
  · -- the time derivative
    have a1 := abs_le.1 hfrac
    have a2 := abs_le.1 hrate
    have e1 := mul_le_mul_of_nonneg_left a1.2 hn0
    have e2 := mul_le_mul_of_nonneg_left a1.1 hn0
    have e5 : (Module.finrank ℝ E : ℝ) / 2 / δ = (Module.finrank ℝ E : ℝ) / 2 * (1 / δ) := by
      ring
    rw [abs_le]
    constructor <;> nlinarith
  · -- `C¹` in space
    exact (kernelPotential_contMDiff hK hlo.le (by linarith) le_rfl Z.p).of_le (by simp)
  · -- the spatial differential
    intro v
    change |mvfderiv 𝓘(ℝ, E) (fun x' => -Real.log (Z.K Z.p Z.T x' (Z.T + σ)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z.T - (Z.T + σ)))) x v| ≤ _
    have hk : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' => Z.K Z.p Z.T x' (Z.T + σ)) x :=
      (hkc x).mdifferentiableAt (by simp)
    have hlog := Real.hasDerivAt_log hKpos.ne'
    have hlogd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun x' => Real.log (Z.K Z.p Z.T x' (Z.T + σ))) x :=
      hlog.differentiableAt.mdifferentiableAt.comp x hk
    have hl := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
      (f := fun x' => Z.K Z.p Z.T x' (Z.T + σ)) (g := Real.log) x
      hlog.differentiableAt.mdifferentiableAt hk v
    rw [mvfderiv_real_model_eq_fderiv, hlog.hasFDerivAt.fderiv,
      ← mvfderiv_real_eq_mfderiv 𝓘(ℝ, E) (fun x' => Z.K Z.p Z.T x' (Z.T + σ)) x v] at hl
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] at hl
    have hnegd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun x' => -Real.log (Z.K Z.p Z.T x' (Z.T + σ))) x := hlogd.neg
    rw [mvfderiv_fun_sub hnegd mdifferentiableAt_const, mvfderiv_const,
      mvfderiv_fun_neg]
    simp only [neg_apply, sub_zero, abs_neg]
    rw [hl, abs_mul, abs_inv, abs_of_pos hKpos]
    have hs0 : 0 ≤ Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v) := Real.sqrt_nonneg _
    have h1 := mul_le_mul (hD v) (inv_anti₀ hc₀ hfl) (inv_nonneg.2 hKpos.le)
      (mul_nonneg hB0.le hs0)
    have h3 : B / c₀ * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v) ≤
        (|Real.log c₀| + |Real.log B| + (Module.finrank ℝ E : ℝ) / 2 *
          (|Real.log (4 * Real.pi * δ)| + |Real.log (4 * Real.pi * Δ)|) + B / c₀ +
          (Module.finrank ℝ E : ℝ) / 2 / δ) *
          Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v) :=
      mul_le_mul_of_nonneg_right (by linarith) hs0
    have h2 : B * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v) * c₀⁻¹ =
        B / c₀ * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v) := by ring
    linarith

end LimitRow

/-! ## (KJ-f): the `f` atom on compacta, proved -/

/-- **(KJ-f) holds**: the jet of the kernel potential `f` is bounded on compacta of `ℛ*`. -/
theorem limitRowPotentialAtomJetOnCompact :
    LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetPotentialAtom := by
  intro _ Y Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  by_cases hne : Q.Nonempty
  swap
  · exact ⟨0, Eventually.of_forall fun _ θ hθ => absurd ⟨θ, hθ⟩ hne⟩
  obtain ⟨B, hB⟩ := limitRowKernelJetOnCompact Z htol φ R C hlim M w hlt hS hI hIn hcompat
    Dg Q hQc hQs
  obtain ⟨η, hη, c₀, hc₀, hfl⟩ := Dg.density_lower Q hQc hQs
  obtain ⟨θ₁, hθ₁, hmin⟩ := hQc.exists_isMinOn hne R.flow.continuous_time.continuousOn
  obtain ⟨θ₂, hθ₂, hmax⟩ := hQc.exists_isMaxOn hne R.flow.continuous_time.continuousOn
  obtain ⟨hw₂, -⟩ := hQs hθ₂
  refine ⟨LimitRow.potentialAtomBound (Module.finrank ℝ E : ℝ) B c₀ (-(θ₂.time : ℝ))
    (-(θ₁.time : ℝ)), ?_⟩
  filter_upwards [hB, hfl, eventually_ge_atTop M] with k hk hkfl hkM θ hθ
  obtain ⟨hθw, -⟩ := hQs hθ
  have hlo : splittingStart (Z (φ k)).T (Z (φ k)).tolerance 1 < (Z (φ k)).T + (θ.time : ℝ) := by
    have := hlt (k - M)
    rw [Nat.sub_add_cancel hkM, LimitRow.shiftStart_eq] at this
    linarith [hθw.1]
  have h0 := hkfl 0 ⟨by linarith, by linarith⟩ θ hθ
  rw [add_zero] at h0
  have hmx : (θ.time : ℝ) ≤ θ₂.time := hmax hθ
  have hmn : (θ₁.time : ℝ) ≤ θ.time := hmin hθ
  obtain ⟨k1, k2, k3⟩ := hk θ hθ
  exact LimitRow.potentialAtomJetAt _ _ hlo (by linarith [hw₂.2]) (by linarith)
    (by linarith) hc₀ h0 k1 k2 k3

/-! ## The two open children and the closers -/

variable (E) in
/-- **Child (KJ-g): the jet of `|∇f|²` is bounded on compacta of `ℛ*`** (the single-atom
statement for `sliceJetGradSqAtom`).

*Why true (route).* As `limitRowKernelJetOnCompact` (`LimitRowKernelJetChartBallProof`), one
order higher: `|∇f|² = |∇K|²/K²`; on compact chart pieces of `Q` the chart reads of `K`
(`density_joint`), `g`, `g⁻¹` (`joint_metric`) and the time vector (`time_vector`) converge in
`C^∞`, so their coordinate two-jets and one time derivative of their one-jets are eventually
bounded; with `K ≥ c₀ > 0` (`density_lower`) the value, `∂_u` and `d_x` of `|∇f|²` are
polynomials in these and `K⁻¹`; `|v|_g` is comparable with the coordinate norm. Smoothness in
the open slab gives the derivative in `u` and the `C¹` slice (`normGradSqFun_contMDiff`).
Input needed beyond `limitRowKernelJetOnCompact`: `∇²K`, `∂_u ∇K` and `∂_u g` on compacta.

*Refute check.* Static flat rows with the Gaussian pole: `|∇f|² = |x|²/(4τ²)`, `τ = -u ≥ δ` on
`Q`, `|x|` bounded; its `τ`-derivative `-|x|²/(2τ³)` and differential `x/(2τ²)` are bounded. -/
def LimitRowGradSqJetOnCompactStatement : Prop :=
  LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetGradSqAtom

variable (E) in
/-- **Child (KJ-Δ): the jet of `Δf` is bounded on compacta of `ℛ*`** (the single-atom statement
for `sliceJetLaplacianAtom`).

*Why true (route).* `Δf = |∇K|²/K² - ΔK/K`: its value needs the chart two-jet of `K` and the
one-jet of `g`; its `d_x` the three-jet of `K` and two-jet of `g`; its `∂_u` the time derivative
of these two-jets. All converge in `C^∞` on compact chart pieces (`density_joint`,
`joint_metric`, `time_vector`), so they are eventually bounded, and `K ≥ c₀ > 0`
(`density_lower`). Smoothness in the open slab gives the derivative in `u` and the `C¹` slice
(`contMDiff_laplacian_leviCivita`). Input needed beyond `limitRowKernelJetOnCompact`: the kernel
jet of order three in space and the mixed `∂_u ΔK` on compacta.

*Refute check.* Static flat rows with the Gaussian pole: `Δf = n/(2τ)`, bounded with its
`τ`-derivative `-n/(2τ²)` for `τ ≥ δ`; its differential is `0`. -/
def LimitRowLaplacianJetOnCompactStatement : Prop :=
  LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetLaplacianAtom

/-- **(K-J) over (KJ-g) and (KJ-Δ)**; (KJ-f) is proved (`limitRowPotentialAtomJetOnCompact`). -/
theorem limitRowPotentialJetOnCompact_of_children
    (hg : LimitRowGradSqJetOnCompactStatement.{u} E)
    (hl : LimitRowLaplacianJetOnCompactStatement.{u} E) :
    LimitRowPotentialJetOnCompactStatement.{u} E :=
  limitRowPotentialJetOnCompact_of_atoms limitRowPotentialAtomJetOnCompact hg hl

/-- **hDevWA (J) over (K-J) alone**: the `R` atom's two children are proved
(`limitRowScalarJetOnCompact`). -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_potentialJet
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_children limitRowScalarJetOnCompact.1
    limitRowScalarJetOnCompact.2 hK

/-- **hDevWA (J) over (KJ-g) and (KJ-Δ).** -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_atomChildren
    (hg : LimitRowGradSqJetOnCompactStatement.{u} E)
    (hl : LimitRowLaplacianJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_potentialJet
    (limitRowPotentialJetOnCompact_of_children hg hl)

end RicciFlow.Bamler.Structure
