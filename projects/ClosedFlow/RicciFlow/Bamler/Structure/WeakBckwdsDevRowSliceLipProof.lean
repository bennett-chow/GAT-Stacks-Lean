/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityOfLocal
import RicciFlow.Bamler.Structure.CentredLimitSplitGradBoundProof

/-! # The three local Lipschitz leaves over one local `C¹` bound each

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31.

The frozen child `WeakBckwdsDevRowSliceQuantityLocalLipStatement' Q`
(`WeakBckwdsDevRowSliceQuantityOfLocal.lean`) is proved here for every `Q`
(`weakBckwdsDevRowSliceQuantityLocalLip'_of_C1`) over one child,
`WeakBckwdsDevRowSliceQuantityLocalC1Statement' Q` (**open**): a uniform `C¹` bound on `Q` on the
backward parabolic neighbourhood `{(x, σ) : σ ∈ [t(z) - ρ₀, t(z)], d_{g(T + σ)}(p m, x) < ρ₀}`.
The proof is the triangle inequality
`|Q(p, t) - Q(x, σ)| ≤ |Q(p, t) - Q(p, σ)| + |Q(p, σ) - Q(x, σ)| ≤ A (t - σ) + A d(p, x) ≤ 2Aρ`,
with the mean value inequality along the worldline of `p m` for the first term and
`abs_sub_le_mul_of_gradBound_edistBall` on the slice ball for the second.

The three hDevWA leaves `hLipScalar`, `hLipTrace`, `hLipBracket` are the instances
`weakBckwdsDevRowSliceScalarLocalLip'_of_C1`, `weakBckwdsDevRowSliceTraceLocalLip'_of_C1`,
`weakBckwdsDevRowSliceBracketLocalLip'_of_C1`.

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

variable (E) in
/-- **Child: a uniform local `C¹` bound for a row quantity near the slice of a regular point.**
In the setting of `WeakBckwdsDevRowSliceQuantityLocalLipStatement'`: there are `A ≥ 0` and
`ρ₀ > 0` such that eventually in `m`, for every slab time `σ ∈ [t(z) - ρ₀, t(z)]`,

* `u ↦ Q(p m, u)` has a derivative at `σ` of size `≤ A`;
* `Q(·, σ)` is `C¹` on the row manifold, and
  `|d_x Q(·, σ)(w)| ≤ A |w|_{g(T + σ)}` at every `x` with `d_{g(T + σ)}(p m, x) < ρ₀`.

*Why true (for the three defects).* `t(z) < 0`, so the window `[T + t(z) - ρ₀, T + t(z)]` lies in
the open smooth slab before the pole time and each defect is smooth in space-time there (the pole
kernel is positive on the closed connected row for times before `T`, so `f = -log K - (n/2)
log(4πτ)` is smooth). `z ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`); on a compact backward parabolic
neighbourhood of `z` in `ℛ` the rows converge smoothly (Bamler II Theorem 9.31) with a kernel
floor, so the curvature, `K`, `K⁻¹` and their space-time derivatives up to third order are
uniformly bounded there. Hence `∂_u(τR) = -R + τ ∂_t R`, `d(τR) = τ dR`, the space-time
derivatives of `τ(R + Δf) - n/2` and of `w - W = τ(2Δf - |∇f|² + R) + f - n - W` (`W` constant in
`(x, u)`) are uniformly bounded; for `ρ₀` small the parabolic ball lies in that neighbourhood
(the curvature bound controls the metric distortion over a time interval of length `ρ₀`). The
same input as `WeakBckwdsDevRowRadialLocalJetBoundStatement'`, one derivative higher.

*Refute check.* Static flat rows (Gaussian pole): all three defects vanish identically, so
`A = 0` works. -/
def WeakBckwdsDevRowSliceQuantityLocalC1Statement'
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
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
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∃ (A : ℝ≥0) (ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ᶠ m in atTop,
      ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ₀) ((z : R.flow.SpaceTime).time : ℝ),
        (∃ d : ℝ, HasDerivAt
            (fun u => Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) (p m) u) d σ ∧
          |d| ≤ A) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
          (fun x => Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) x σ) ∧
        ∀ x ∈ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBall (p m) σ ρ₀,
          ∀ w : TangentSpace 𝓘(ℝ, E) x,
            |mvfderiv 𝓘(ℝ, E)
                (fun x' => Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) x' σ) x w| ≤
              A * Real.sqrt (((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
                ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)).inner x w w)

/-- **A local `C¹` bound gives the local Lipschitz bound** `|Q(p m, t) - Q(x, σ)| ≤ 2Aρ` on the
parabolic ball of radius `ρ ≤ ρ₀`. -/
theorem weakBckwdsDevRowSliceQuantityLocalLip'_of_C1
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (hC : WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E Q) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E Q := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
    hconv
  obtain ⟨A, ρ₀, hρ₀, hev⟩ := hC n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  refine ⟨2 * A, ρ₀, by positivity, hρ₀, fun ρ hρ => ?_⟩
  filter_upwards [hev] with m hm σ hσ x hx
  set Z := weakBckwdsDevSlabRows h L hξ hD (φ (κ m)) with hZ
  set s : ℝ := ((z : R.flow.SpaceTime).time : ℝ) with hs
  have hsub : Icc σ s ⊆ Icc (s - ρ₀) s :=
    Icc_subset_Icc (by linarith [hσ.1, hρ.2]) le_rfl
  have hσ' : σ ∈ Icc (s - ρ₀) s := hsub (left_mem_Icc.2 hσ.2)
  -- time part: the mean value inequality along the worldline of `p m`
  have hder : ∀ v ∈ Icc σ s, ∃ d : ℝ, HasDerivAt (fun u => Q Y Z (p m) u) d v ∧ |d| ≤ A :=
    fun v hv => (hm v (hsub hv)).1
  choose! d hd hdA using hder
  have hmvt := (convex_Icc σ s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Q Y Z (p m) u) (f' := d) (C := (A : ℝ))
    (fun v hv => (hd v hv).hasDerivWithinAt)
    (fun v hv => by rw [Real.norm_eq_abs]; exact hdA v hv)
    (left_mem_Icc.2 hσ.2) (right_mem_Icc.2 hσ.2)
  simp only [Real.norm_eq_abs] at hmvt
  rw [abs_of_nonneg (show (0 : ℝ) ≤ s - σ by linarith [hσ.2])] at hmvt
  have ht : |Q Y Z (p m) s - Q Y Z (p m) σ| ≤ A * ρ := by
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hA0)
    linarith [hσ.1]
  -- space part: the gradient bound on the slice ball
  obtain ⟨-, hsmooth, hgrad⟩ := hm σ hσ'
  have hxρ : riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) x < ENNReal.ofReal ρ := hx
  have hxρ₀ : riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) x < ENNReal.ofReal ρ₀ :=
    hxρ.trans_le (ENNReal.ofReal_le_ofReal hρ.2)
  have key := abs_sub_le_mul_of_gradBound_edistBall (Z.S.base.metric (Z.T + σ)) hsmooth A
    (fun x' hx' w => hgrad x' hx' w) hxρ₀
  have hdr : (riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) x).toReal < ρ :=
    ENNReal.toReal_lt_of_lt_ofReal hxρ
  have hx' : |Q Y Z x σ - Q Y Z (p m) σ| ≤ A * ρ :=
    key.trans (mul_le_mul_of_nonneg_left hdr.le hA0)
  calc |Q Y Z (p m) s - Q Y Z x σ|
      ≤ |Q Y Z (p m) s - Q Y Z (p m) σ| + |Q Y Z x σ - Q Y Z (p m) σ| := by
        rw [abs_sub_comm (Q Y Z x σ)]
        exact abs_sub_le _ _ _
    _ ≤ A * ρ + A * ρ := add_le_add ht hx'
    _ = 2 * A * ρ := by ring

/-! ## The three hDevWA leaves -/

/-- **`hLipScalar` over its local `C¹` bound.** -/
theorem weakBckwdsDevRowSliceScalarLocalLip'_of_C1
    (hC : WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s)) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s) :=
  weakBckwdsDevRowSliceQuantityLocalLip'_of_C1 _ hC

/-- **`hLipTrace` over its local `C¹` bound.** -/
theorem weakBckwdsDevRowSliceTraceLocalLip'_of_C1
    (hC : WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s)) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s) :=
  weakBckwdsDevRowSliceQuantityLocalLip'_of_C1 _ hC

/-- **`hLipBracket` over its local `C¹` bound.** -/
theorem weakBckwdsDevRowSliceBracketLocalLip'_of_C1
    (hC : WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s)) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s) :=
  weakBckwdsDevRowSliceQuantityLocalLip'_of_C1 _ hC

end RicciFlow.Bamler.Structure
