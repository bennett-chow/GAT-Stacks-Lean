/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalSeqC1

/-! # The local `C¹` bound on `qⱼ` over a local jet bound on the kernel and the coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31.

`weakBckwdsDevRowRadialLocalC1'_of_jet` proves the frozen child
`WeakBckwdsDevRowRadialLocalC1Statement'` (`WeakBckwdsDevRowRadialLocalSeqC1.lean`) over one
child, `WeakBckwdsDevRowRadialLocalJetBoundStatement'` (**open**): on the backward parabolic
neighbourhood `{(x, Tⱼ + σ) : σ ∈ [s m - ρ, s m], d_{g(Tⱼ + σ)}(p m, x) < ρ}` the pole kernel
`K` is pinched in `[c₀, B]`, its time rate `∂_u K` (`LimitRow.kernelRate`) and its spatial
differential are bounded by `B`, and the coordinates `yᵢ`, their Laplacians and differentials are
bounded by `B`.

Proved here, with no further input:

* `lc1_mvfderiv_almostRadial_apply`: `dq = 4τ (-K⁻¹ dK) - Σ 2 yᵢ dyᵢ` at slab times;
* the kernel defect `-4(f - W) + 4u (∂_u K)/K + 2n` is bounded by the jet bound, the band of
  slab times `-u ∈ [δ, 3]` (`δ = -t₂/2`) and `W ∈ [-Y, 0]` (`Z.entropy`,
  `limitRowNashNonpos`);
* `|Σ yᵢ Δyᵢ| ≤ (n - 2) B²` and `|dq(w)| ≤ (12 B / c₀ + 2 (n - 2) B²) |w|`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (Sp-L-J′): a local jet bound on the kernel and the coordinates near a regular
point.** In the situation of `WeakBckwdsDevRowRadialLocalC1Statement'`: there are `B`, `c₀ > 0`
and `ρ > 0` such that eventually in `m`, for every slab time `σ ∈ [s m - ρ, s m]` and every row
point `x` with `d_{g(Tⱼ + σ)}(p m, x) < ρ`:

* `c₀ ≤ K(p, T; x, T + σ) ≤ B`, `|∂_u K(p, T; x, T + u)|_{u = σ}| ≤ B` (`kernelRate`) and
  `|d_x K(p, T; ·, T + σ)(w)| ≤ B |w|_{g(T + σ)}`;
* `|yᵢ(x, T + σ)| ≤ B`, `|Δyᵢ(x, T + σ)| ≤ B` and `|d_x yᵢ(·, T + σ)(w)| ≤ B |w|_{g(T + σ)}`.

*Why true (route).* `z ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`). The row points are captured by the
glued maps of Theorem 9.31 (`limitRowSliceChartCaptureAtRegular`,
`LimitRowSliceChartCaptureAtRegular.lean`): `p m = Dg.map c(q', s m)` with `q'` near `q₀` in a
regular chart with `t(z)` an interior chart time. On the compact piece `Q ⊆ ℛ*` of that chart
the pulled back metrics, time vectors and kernels converge in `C^∞`
(`joint_metric`, `time_vector`, `density_joint`) with a kernel floor (`density_lower`), so `K`,
`∂_u K = -ΔK - ½ tr(∂_t g) K` and `dK` are bounded; the coordinates `yᵢ` solve the heat
equation with the curvature-radius floor of `radius_lower`, are bounded in `L²(dν)` by the
splitting normalisation, hence (kernel floor) in `L²` of the chart region, and parabolic interior
estimates bound `yᵢ`, `dyᵢ`, `Δyᵢ = ∂_t yᵢ`. For `ρ` small the backward neighbourhood is
eventually inside `Dg.map(Q)`: the curvature floor bounds the distortion of `g(Tⱼ + σ)` over the
time interval of length `ρ`, and the uniform equivalence of the chart metrics bounds the chart
displacement by a multiple of `ρ`.

*Refute verdict.* Survives. Static flat cone rows `C(S¹_L) × ℝⁿ⁻²` off the axis: `K` is a
Gaussian on the cone, smooth and positive near a fixed regular point, `yᵢ` are the linear
`ℝⁿ⁻²` coordinates (`Δyᵢ = 0`, `|dyᵢ| = 1`). A curvature bubble of scale `δ → 0` in the
neighbourhood would make `z` singular. Only bounds are claimed, with constants depending on `z`
(they enter the eventual index only through the existential). -/
def WeakBckwdsDevRowRadialLocalJetBoundStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∃ B c₀ ρ : ℝ, 0 < c₀ ∧ 0 < ρ ∧ ∀ᶠ m in atTop, ∀ σ ∈ Icc (s m - ρ) (s m),
        ∀ x : (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M,
          riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) (p m) x <
              ENNReal.ofReal ρ →
          c₀ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T x
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ) ∧
          (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T x
            ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ) ≤ B ∧
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).kernelRate x σ| ≤ B ∧
          (∀ w : TangentSpace 𝓘(ℝ, E) x,
            |mvfderiv 𝓘(ℝ, E) (fun x' => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
              (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p
              (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T x'
              ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) x w| ≤
            B * Real.sqrt (((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
              ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)).inner x w w)) ∧
          ∀ i, |y (L.subsequence (ξ (φ (κ m)))) i
              ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ) x| ≤ B ∧
            |sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
              ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)
              (y (L.subsequence (ξ (φ (κ m)))) i
                ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) x| ≤ B ∧
            ∀ w : TangentSpace 𝓘(ℝ, E) x,
              |mvfderiv 𝓘(ℝ, E) (y (L.subsequence (ξ (φ (κ m)))) i
                ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) x w| ≤
              B * Real.sqrt (((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
                ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)).inner x w w)

/-! ## Calculus of `qⱼ` -/

section Calculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
/-- Chain rule for a real function after a real-valued map. -/
theorem lc1_mvfderiv_comp_real {B : M → ℝ} {x : M}
    (hB : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) B x) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (B x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => g (B y)) x v = deriv g (B x) * mvfderiv 𝓘(ℝ, E) B x v := by
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (B x) := hg.mdifferentiableAt
  have hg' : mvfderiv 𝓘(ℝ, ℝ) g (B x) = fderiv ℝ g (B x) := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    rfl
  have hc := mvfderiv_comp_apply x hgm hB v
  change mvfderiv 𝓘(ℝ, E) (g ∘ B) x v = _
  rw [hc, hg']
  have h := fderiv_eq_smul_deriv (f := g) (x := B x) (mvfderiv 𝓘(ℝ, E) B x v)
  rw [smul_eq_mul, mul_comm] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- `mvfderiv` of a finite sum. -/
theorem lc1_mvfderiv_finset_sum {ι : Type*} (T : Finset ι) (f : ι → M → ℝ) {y : M}
    (h : ∀ i ∈ T, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) y) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ∑ i ∈ T, f i z) y ∧
      mvfderiv 𝓘(ℝ, E) (fun z => ∑ i ∈ T, f i z) y = ∑ i ∈ T, mvfderiv 𝓘(ℝ, E) (f i) y := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, mvfderiv_const 0⟩
  | insert a T ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a T)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.add ih1, by rw [mvfderiv_fun_add ha' ih1, ih2]⟩

end Calculus

/-- **The differential of `qⱼ` at one time**: `dq = 4τ (-K⁻¹ dK) - Σ 2 yᵢ dyᵢ`. -/
theorem lc1_mvfderiv_almostRadial_apply {Y : ℝ} (Z : LimitRow.{u} E Y) {k : ℕ}
    (y : Fin k → ℝ → Z.M → ℝ) (t : ℝ) (x : Z.M)
    (hK : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' => Z.K Z.p Z.T x' t) x)
    (hpos : 0 < Z.K Z.p Z.T x t)
    (hy : ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y i t) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y t) x w =
      4 * (Z.T - t) * -(Z.K Z.p Z.T x t)⁻¹ *
          mvfderiv 𝓘(ℝ, E) (fun x' => Z.K Z.p Z.T x' t) x w -
        ∑ i, 2 * y i t x * mvfderiv 𝓘(ℝ, E) (y i t) x w := by
  set kf : Z.M → ℝ := fun x' => Z.K Z.p Z.T x' t with hkf
  set W := pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p with hW
  set c1 := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z.T - t)) with hc1
  set H : ℝ → ℝ := fun r => 4 * (Z.T - t) * (-Real.log r - c1 - W) with hHdef
  have e : almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y t =
      fun x' => H (kf x') - ∑ i, y i t x' ^ 2 := by
    funext x'
    rfl
  have hH : HasDerivAt H (4 * (Z.T - t) * -(kf x)⁻¹) (kf x) :=
    (((Real.hasDerivAt_log hpos.ne').neg.sub_const c1).sub_const W).const_mul (4 * (Z.T - t))
  have hHd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' => H (kf x')) x :=
    hH.differentiableAt.mdifferentiableAt.comp x hK
  have hsqd : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' => y i t x' ^ 2) x := fun i _ =>
    ((differentiableAt_pow 2).mdifferentiableAt).comp x (hy i)
  obtain ⟨hsumd, hsum⟩ := lc1_mvfderiv_finset_sum Finset.univ (fun i x' => y i t x' ^ 2) hsqd
  have hsq : ∀ i, mvfderiv 𝓘(ℝ, E) (fun x' => y i t x' ^ 2) x w =
      2 * y i t x * mvfderiv 𝓘(ℝ, E) (y i t) x w := by
    intro i
    have h1 : mvfderiv 𝓘(ℝ, E) (fun x' => y i t x' ^ 2) x w =
        deriv (fun r : ℝ => r ^ 2) (y i t x) * mvfderiv 𝓘(ℝ, E) (y i t) x w :=
      lc1_mvfderiv_comp_real (g := fun r : ℝ => r ^ 2) (hy i) (differentiableAt_pow 2) w
    rw [h1, (hasDerivAt_pow 2 (y i t x)).deriv]
    norm_num
  have h2 : mvfderiv 𝓘(ℝ, E) (fun x' => H (kf x')) x w =
      deriv H (kf x) * mvfderiv 𝓘(ℝ, E) kf x w :=
    lc1_mvfderiv_comp_real hK hH.differentiableAt w
  rw [e, mvfderiv_fun_sub hHd hsumd, sub_apply, h2, hH.deriv, hsum,
    sum_apply]
  simp only [hsq]
  rfl

/-- **Slice regularity on the slab rows.** Once `Dⱼ ≥ 3`, at slab times `u ∈ (-3, 0)` the kernel
slice is differentiable and positive and the coordinates are differentiable. -/
theorem lc1_slice_mdiff [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) (j : ℕ) (hj : 3 ≤ D (L.subsequence (ξ j)))
    {u : ℝ} (hu : u ∈ Ioo (-3 : ℝ) 0) : ∀ x : (weakBckwdsDevSlabRows h L hξ hD j).M,
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' => (weakBckwdsDevSlabRows h L hξ hD j).K
      (weakBckwdsDevSlabRows h L hξ hD j).p (weakBckwdsDevSlabRows h L hξ hD j).T x'
      ((weakBckwdsDevSlabRows h L hξ hD j).T + u)) x ∧
    0 < (weakBckwdsDevSlabRows h L hξ hD j).K (weakBckwdsDevSlabRows h L hξ hD j).p
      (weakBckwdsDevSlabRows h L hξ hD j).T x ((weakBckwdsDevSlabRows h L hξ hD j).T + u) ∧
    ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (y (L.subsequence (ξ j)) i ((weakBckwdsDevSlabRows h L hξ hD j).T + u)) x := by
  set Z := weakBckwdsDevSlabRows h L hξ hD j with hZ
  intro x
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hstart : splittingStart Z.T Z.tolerance 1 = (X (L.subsequence (ξ j))).kernelStart := by
    change splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 = _
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    ring
  have hZT : Z.T = (X (L.subsequence (ξ j))).time := rfl
  have hlo : splittingStart Z.T Z.tolerance 1 ≤ Z.T + u := by
    rw [hstart, hZT]
    linarith [hu.1]
  have hK := Z.heatKernel
  have hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x' => Z.K Z.p Z.T x' (Z.T + u)) :=
    (hK.smooth.contMDiff_spatial hlo (by linarith [hu.2]) le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id)
  refine ⟨(hk x).mdifferentiableAt (by simp),
    hK.positive _ _ hlo (by linarith [hu.2]) le_rfl Z.p x, fun i => ?_⟩
  have hyi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x' => Function.uncurry (y (L.subsequence (ξ j)) i) (Z.T + u, x')) :=
    (h.smooth (L.subsequence (ξ j)) i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x' => ⟨⟨by rw [hZT]; linarith [hu.1], by rw [hZT]; linarith [hu.2]⟩, mem_univ _⟩)
  exact (hyi x).mdifferentiableAt (by simp)

/-! ## The assembly -/

/-- Two-sided logarithm bound on a pinched interval. -/
theorem lc1_abs_log_le {a b r : ℝ} (ha : 0 < a) (hab : a ≤ r) (hrb : r ≤ b) :
    |Real.log r| ≤ |Real.log a| + |Real.log b| := by
  have h1 : Real.log a ≤ Real.log r := Real.log_le_log ha hab
  have h2 : Real.log r ≤ Real.log b := Real.log_le_log (ha.trans_le hab) hrb
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log b),
    abs_nonneg (Real.log a), abs_nonneg (Real.log b)]

/-- **(Sp-L-C1′) over the local jet bound.** See the module docstring. -/
theorem weakBckwdsDevRowRadialLocalC1'_of_jet
    (hJ : WeakBckwdsDevRowRadialLocalJetBoundStatement'.{u} E) :
    WeakBckwdsDevRowRadialLocalC1Statement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt κ s p hκ
    hconv
  obtain ⟨B, c₀, ρ, hc₀, hρ, hev⟩ := hJ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt
    hS t₂ ht₂ z hz hzt κ s p hκ hconv
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hσ : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  set δ : ℝ := -t₂ / 2 with hδdef
  have hδ : 0 < δ := by linarith
  set d : ℝ := ((z.time : ℝ) + 3) / 2 with hddef
  have hd : 0 < d := by linarith [hzt.1]
  set ρ' : ℝ := min ρ (d / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (by linarith)
  have hk20 : 0 ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnr0 : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  set Lk : ℝ := |Real.log c₀| + |Real.log B| with hLk
  set Lt : ℝ := |Real.log (4 * Real.pi * δ)| + |Real.log (4 * Real.pi * 3)| with hLt
  set Adef : ℝ := 4 * (Lk + (Module.finrank ℝ E : ℝ) / 2 * Lt) + 4 * |Y| + 12 * (B / c₀) +
    2 * (Module.finrank ℝ E : ℝ) with hAdef
  set Agrad : ℝ := 12 * (B / c₀) + 2 * ((n - 2 : ℕ) : ℝ) * B * B with hAgrad
  set A : ℝ := Adef + 2 * ((n - 2 : ℕ) : ℝ) * B * B + Agrad with hAdef'
  refine ⟨⟨max A 0, le_max_right _ _⟩, ρ', hρ', ?_⟩
  filter_upwards [hev, hs.eventually (lt_mem_nhds (show -3 + d < (z.time : ℝ) by
      linarith)), hs.eventually (gt_mem_nhds (show (z.time : ℝ) < t₂ / 2 by
      linarith [hzt.2])), (h.window_tendsto.comp hσ).eventually_ge_atTop 3]
    with m hm hs1 hs2 hD3
  intro σ hσI
  have hD3' : (3 : ℝ) ≤ D (L.subsequence (ξ (φ (κ m)))) := hD3
  have hρle : ρ' ≤ ρ := min_le_left _ _
  have hρle' : ρ' ≤ d / 2 := min_le_right _ _
  have hσJ : σ ∈ Icc (s m - ρ) (s m) := ⟨by linarith [hσI.1], hσI.2⟩
  have hσlo : -3 < σ := by linarith [hσI.1]
  have hσhi : σ ≤ -δ := by linarith [hσI.2]
  have hu : σ ∈ Ioo (-3 : ℝ) 0 := ⟨hσlo, by linarith⟩
  have hreg := lc1_slice_mdiff h L hξ hD (φ (κ m)) hD3' hu
  set Z := weakBckwdsDevSlabRows h L hξ hD (φ (κ m)) with hZ
  obtain ⟨hK1, hK2, hrate, -, hyb⟩ := hm σ hσJ (p m) (by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ)
  have hBc : c₀ ≤ B := hK1.trans hK2
  have hB0 : 0 < B := hc₀.trans_le hBc
  have hBc0 : 0 ≤ B / c₀ := div_nonneg hB0.le hc₀.le
  have hAdef0 : 0 ≤ Adef := by
    have : 0 ≤ Lk + (Module.finrank ℝ E : ℝ) / 2 * Lt := by positivity
    positivity
  have hkBB : 0 ≤ ((n - 2 : ℕ) : ℝ) * B * B := by positivity
  have hAgrad0 : 0 ≤ Agrad := by positivity
  have hAA : A ≤ max A 0 := le_max_left _ _
  refine ⟨?_, ?_⟩
  · -- the time derivative at `p m`
    have hK0pos : 0 < (Z.K Z.p Z.T (p m) (Z.T + σ)) := hc₀.trans_le hK1
    have hlogK : |Real.log (Z.K Z.p Z.T (p m) (Z.T + σ))| ≤ Lk := lc1_abs_log_le hc₀ hK1 hK2
    have hlogt : |Real.log (4 * Real.pi * (Z.T - (Z.T + σ)))| ≤ Lt := by
      have e : Z.T - (Z.T + σ) = -σ := by ring
      rw [e]
      exact lc1_abs_log_le (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have hf : |kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p (p m)| ≤
        Lk + (Module.finrank ℝ E : ℝ) / 2 * Lt := by
      unfold kernelPotential
      have hn2' : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_left hlogt hn2'
      have h4 := mul_le_mul_of_nonneg_left
        (le_abs_self (Real.log (4 * Real.pi * (Z.T - (Z.T + σ))))) hn2'
      have h5 := mul_le_mul_of_nonneg_left
        (neg_abs_le (Real.log (4 * Real.pi * (Z.T - (Z.T + σ))))) hn2'
      rw [abs_le]
      constructor <;> linarith [le_abs_self (Real.log (Z.K Z.p Z.T (p m) (Z.T + σ))),
        neg_abs_le (Real.log (Z.K Z.p Z.T (p m) (Z.T + σ))),
        le_abs_self (Real.log (4 * Real.pi * (Z.T - (Z.T + σ)))),
        neg_abs_le (Real.log (4 * Real.pi * (Z.T - (Z.T + σ))))]
    have hW : |pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p| ≤ |Y| := by
      have h1 := Z.entropy
      have h2 := limitRowNashNonpos (E := E) Y Z
      rw [abs_le]
      constructor <;> linarith [le_abs_self Y, neg_abs_le Y]
    have hr : |4 * σ * (Z.kernelRate (p m) σ / (Z.K Z.p Z.T (p m) (Z.T + σ)))| ≤ 12 * (B / c₀) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hK0pos]
      have h1 : |σ| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      have h2 : |Z.kernelRate (p m) σ| / (Z.K Z.p Z.T (p m) (Z.T + σ)) ≤ B / c₀ :=
        div_le_div₀ hB0.le hrate hc₀ hK1
      have h3 : 0 ≤ |Z.kernelRate (p m) σ| / (Z.K Z.p Z.T (p m) (Z.T + σ)) := by positivity
      calc |(4 : ℝ)| * |σ| * (|Z.kernelRate (p m) σ| / (Z.K Z.p Z.T (p m) (Z.T + σ)))
          ≤ 4 * 3 * (B / c₀) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            gcongr
        _ = 12 * (B / c₀) := by ring
    have hdef : |Z.radialKernelDefect (p m) σ| ≤ Adef := by
      unfold LimitRow.radialKernelDefect
      rw [abs_le]
      constructor <;> linarith [le_abs_self (kernelPotential Z.S.base.metric Z.K (Z.T + σ)
          Z.T Z.p (p m)), neg_abs_le (kernelPotential Z.S.base.metric Z.K (Z.T + σ)
          Z.T Z.p (p m)),
        le_abs_self (pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p),
        neg_abs_le (pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p),
        le_abs_self (4 * σ * (Z.kernelRate (p m) σ / (Z.K Z.p Z.T (p m) (Z.T + σ)))),
        neg_abs_le (4 * σ * (Z.kernelRate (p m) σ / (Z.K Z.p Z.T (p m) (Z.T + σ))))]
    have hpair : |Z.splitLapPairing (y (L.subsequence (ξ (φ (κ m))))) (p m) σ| ≤
        ((n - 2 : ℕ) : ℝ) * B * B := by
      unfold LimitRow.splitLapPairing
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i : Fin (n - 2), B * B := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (hyb i).1 (hyb i).2.1 (abs_nonneg _) hB0.le
        _ = ((n - 2 : ℕ) : ℝ) * B * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    change |Z.radialKernelDefect (p m) σ -
      2 * Z.splitLapPairing (y (L.subsequence (ξ (φ (κ m))))) (p m) σ| ≤ max A 0
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  · -- the spatial differential on the ball
    intro x hx w
    have hxρ : riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) x < ENNReal.ofReal ρ :=
      hx.trans_le (ENNReal.ofReal_le_ofReal hρle)
    obtain ⟨hKx1, -, -, hdK, hyx⟩ := hm σ hσJ x hxρ
    obtain ⟨hKd, hKpos, hyd⟩ := hreg x
    have hfor := lc1_mvfderiv_almostRadial_apply Z (y (L.subsequence (ξ (φ (κ m)))))
      (Z.T + σ) x hKd hKpos hyd w
    change |mvfderiv 𝓘(ℝ, E) (almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p
      (y (L.subsequence (ξ (φ (κ m))))) (Z.T + σ)) x w| ≤
      max A 0 * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x w w)
    rw [hfor]
    set G := Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x w w) with hG
    have hG0 : 0 ≤ G := Real.sqrt_nonneg _
    set a := mvfderiv 𝓘(ℝ, E) (fun x' => Z.K Z.p Z.T x' (Z.T + σ)) x w with ha
    set Kx := Z.K Z.p Z.T x (Z.T + σ) with hKx
    have ha' : |a| ≤ B * G := hdK w
    have h1 : |4 * (Z.T - (Z.T + σ)) * -Kx⁻¹ * a| ≤ 12 * (B / c₀) * G := by
      have e : 4 * (Z.T - (Z.T + σ)) * -Kx⁻¹ * a = -(4 * (-σ)) * (a / Kx) := by
        field_simp
        ring
      rw [e, abs_mul, abs_neg, abs_div, abs_of_pos hKpos,
        abs_of_pos (by linarith : (0 : ℝ) < 4 * (-σ))]
      have h2 : |a| / Kx ≤ B * G / c₀ := div_le_div₀ (by positivity) ha' hc₀ hKx1
      have h3 : 0 ≤ |a| / Kx := by positivity
      calc 4 * -σ * (|a| / Kx) ≤ 12 * (B * G / c₀) := by
            have : 4 * -σ ≤ 12 := by linarith
            exact mul_le_mul this h2 h3 (by norm_num)
        _ = 12 * (B / c₀) * G := by ring
    have h4 : |∑ i, 2 * y (L.subsequence (ξ (φ (κ m)))) i (Z.T + σ) x *
        mvfderiv 𝓘(ℝ, E) (y (L.subsequence (ξ (φ (κ m)))) i (Z.T + σ)) x w| ≤
        2 * ((n - 2 : ℕ) : ℝ) * B * B * G := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i : Fin (n - 2), 2 * B * (B * G) := Finset.sum_le_sum fun i _ => by
            have hh := mul_le_mul (hyx i).1 ((hyx i).2.2 w) (abs_nonneg _) hB0.le
            rw [abs_mul, abs_mul, abs_two]
            linarith
        _ = 2 * ((n - 2 : ℕ) : ℝ) * B * B * G := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have h5 : 12 * (B / c₀) * G + 2 * ((n - 2 : ℕ) : ℝ) * B * B * G ≤ max A 0 * G := by
      calc 12 * (B / c₀) * G + 2 * ((n - 2 : ℕ) : ℝ) * B * B * G = Agrad * G := by
            rw [hAgrad]
            ring
        _ ≤ max A 0 * G := mul_le_mul_of_nonneg_right (by linarith) hG0
    refine (abs_sub _ _).trans ?_
    linarith

end RicciFlow.Bamler.Structure
