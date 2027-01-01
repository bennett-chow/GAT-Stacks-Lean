/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitDenseExtendChildren
import RicciFlow.Analysis.Heat.SmoothKernelLipschitz

/-! # Child (i-a), the local gradient bound, over the pointwise gradient bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`); Bamler II, arXiv:2008.09298v2, Theorem 9.31.
Units and pointing as in `CentredLimitSplitDenseExtendChildren.lean`.

`centredLimitSplitGradBound_of_children` proves the frozen `CentredLimitSplitGradBoundStatement`
(`CentredLimitSplitDenseExtendChildren.lean`) over one open child, at the parent's binders:

* `CentredLimitSplitGradPointwiseStatement` (**open**): near the regular chart point
  `x = c(q', -1/2)`, the normalized coordinates have differential bounded by `Λ` in the metric
  `g(zᵢ)` at every point of the time-`zᵢ` ball of radius `2ρ` about row points converging to
  points near `x`.

Proved here, with no further input:

* `abs_sub_le_mul_of_gradBound_edistBall` (generic): a `C¹` function whose differential is
  bounded by `L` on the Riemannian ball `{d(x₀, ·) < r}` is `L`-Lipschitz from `x₀` to every
  point of that ball. An almost-minimizing `C¹` path of length `< s < r` stays in the ball (its
  initial segments are shorter than `s`), and the fundamental theorem of calculus along it gives
  `|f y - f x₀| ≤ L s`; let `s ↓ d(x₀, y)`. This is the local form of
  `abs_sub_le_mul_riemannianEDistOf` (`SmoothKernelLipschitz.lean`);
* `centredSplitCoord_slice_contMDiff`: the normalized coordinates at row time `zᵢ` are smooth
  (`CentredPastRows.smooth`, at the interior time `zᵢ` of `[zᵢ - δᵢ⁻¹, zᵢ + 1]`).

The assembly reads the `ρ`-ball inside the `2ρ`-ball.

No statement here takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a
Nash transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay`, nor the chart
jet bound, `CoordPDE`, `HeatDrift` or `CoeffBound`. The open child derives pointwise bounds from
a convergence and carries the row binder `h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Local gradient bounds give local Lipschitz bounds (generic) -/

section Generic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A gradient bound on a ball is a Lipschitz bound from its centre.** If a `C¹` function `f`
satisfies `|df_x(v)| ≤ L |v|_g` at every point `x` with `d_g(x₀, x) < r`, then
`|f y - f x₀| ≤ L d_g(x₀, y)` whenever `d_g(x₀, y) < r`. -/
theorem abs_sub_le_mul_of_gradBound_edistBall (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (L : ℝ≥0) {x₀ : M} {r : ℝ≥0∞}
    (hgrad : ∀ x, riemannianEDistOf (I := I) g x₀ x < r → ∀ v : TangentSpace I x,
      |mvfderiv I f x v| ≤ L * Real.sqrt (g.inner x v v))
    {y : M} (hy : riemannianEDistOf (I := I) g x₀ y < r) :
    |f y - f x₀| ≤ L * (riemannianEDistOf (I := I) g x₀ y).toReal := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  set d := riemannianEDistOf (I := I) g x₀ y with hd
  have hpath : ∀ s, d < s → s < r → edist (f x₀) (f y) ≤ L * s := by
    intro s hds hsr
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt (I := I) (x := x₀) (y := y)
        (a := 0) (b := 1) hds zero_lt_one
    have hin : ∀ τ ∈ Icc (0 : ℝ) 1, riemannianEDistOf (I := I) g x₀ (γ τ) < r := by
      intro τ hτ
      have h1 : riemannianEDist I x₀ (γ τ) ≤ pathELength I γ 0 τ :=
        riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl hτ.1
      have h2 : pathELength I γ 0 τ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hτ.2
      exact (h1.trans h2).trans_lt (hlen.trans hsr)
    have key : edist (f (γ 0)) (f (γ 1)) ≤ L * pathELength I γ 0 1 := by
      set hh : ℝ → ℝ := f ∘ γ with hhdef
      have hC : ContDiff ℝ 1 hh := contMDiff_iff_contDiff.mp (hf.comp hγ)
      have hFTC := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hC.contDiffOn
        (zero_le_one' ℝ)
      rw [edist_comm, edist_eq_enorm_sub]
      refine hFTC.trans ?_
      rw [pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
      have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ τ) :=
        (hf (γ τ)).mdifferentiableAt one_ne_zero
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ := (hγ τ).mdifferentiableAt one_ne_zero
      set v : TangentSpace I (γ τ) := mfderiv 𝓘(ℝ, ℝ) I γ τ 1 with hv
      have hderiv : deriv hh τ = mvfderiv I f (γ τ) v := by
        have hcomp := mvfderiv_comp_apply τ hfd hγd 1
        rw [mvfderiv_eq_fderiv] at hcomp
        rw [← fderiv_apply_one_eq_deriv, hhdef]
        exact hcomp
      have hspeed : ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner (γ τ) v v)) := by
        rw [← ofReal_norm, norm_eq_sqrt_real_inner (F := TangentSpace I (γ τ))]
        rfl
      rw [Real.enorm_eq_ofReal_abs, hderiv, hspeed, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul L.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hgrad _ (hin τ hτ) _)
    rw [hγ0, hγ1] at key
    exact key.trans (mul_le_mul_right hlen.le _)
  have hdr : d < r := hy
  have hdtop : d ≠ ⊤ := ne_top_of_lt hdr
  have hmain : edist (f x₀) (f y) ≤ L * d := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨s₀, hds₀, hs₀r⟩ := exists_between hdr
    set η : ℝ≥0 := ε / (L + 1) with hηdef
    have hL1 : (0 : ℝ≥0) < L + 1 := by positivity
    have hη : 0 < η := div_pos hε hL1
    have hLη : L * η ≤ ε := by
      rw [hηdef, mul_div_assoc', div_le_iff₀ hL1, mul_comm L ε, mul_add, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have hds : d < min s₀ (d + η) :=
      lt_min hds₀ (ENNReal.lt_add_right hdtop (ENNReal.coe_ne_zero.2 hη.ne'))
    refine (hpath _ hds ((min_le_left _ _).trans_lt hs₀r)).trans ?_
    calc (L : ℝ≥0∞) * min s₀ (d + η) ≤ L * (d + η) := mul_le_mul_right (min_le_right _ _) _
      _ = L * d + ((L * η : ℝ≥0) : ℝ≥0∞) := by rw [mul_add, ENNReal.coe_mul]
      _ ≤ L * d + ε := by gcongr
  have hfin : (L : ℝ≥0∞) * d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hdtop
  have := ENNReal.toReal_mono hfin hmain
  rwa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.coe_toReal, abs_sub_comm] at this

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Smoothness of the coordinate slice -/

/-- **The normalized coordinates at row time `zᵢ` are smooth** (`CentredPastRows.smooth` at the
interior time `zᵢ` of `[zᵢ - δᵢ⁻¹, zᵢ + 1]`; the normalization is affine). -/
theorem centredSplitCoord_slice_contMDiff {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) (a : Fin 2) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (centredSplitCoord (B i) (y i) (z i).time (p i) a) := by
  have hmem : (z i).time ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) :=
    ⟨by linarith [h.start_add i], by linarith⟩
  have hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j (z i).time) := fun j =>
    (h.smooth i j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hmem, mem_univ x⟩)
  have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j, B i a j *
      (y i j (z i).time x - y i j (z i).time (p i))) :=
    contMDiff_finsetSum fun j _ => contMDiff_const.mul ((hs j).sub contMDiff_const)
  exact hsum.of_le (by simp)

/-! ## The open child -/

variable (E) in
/-- **Child (i-a-1), open: the pointwise gradient bound on row balls** (Bamler III lines
7127–7129, `Lem_splitting_map_HE_control_beyond`; Bamler II Theorem 9.31). With the binders of
`CentredLimitSplitGradBoundStatement`, there are a neighbourhood `U` of the regular chart point
`x = c(q', -1/2)`, `Λ ≥ 0` and `ρ > 0` such that, for every row sequence `xs` converging within
`C` along `κ ∘ σ` to a point of `U`, eventually every row point `x'` with
`d_{zᵢ}(xs n, x') < 2ρ` has `|d(Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_a)_{x'}(v)| ≤ Λ |v|_{g(zᵢ)}` for all tangent
vectors `v`.

*Why true (route).* `x` is regular, so (Theorem 9.31) the rows converge smoothly near `x`: a
uniform curvature-radius floor `r₀` holds on the images of a compact space-time neighbourhood
`K` of `x`, and for `ρ ≪ r₀` and `U` small, the time-`zᵢ` balls of radius `2ρ` about row points
converging to points of `U` eventually sit, with a parabolic neighbourhood of size `≈ r₀`, in
those images (capture, `centredLimitPointsConverge_chart_capture`). There the normalized
coordinates are bounded by `C(1 + d_{P*})` (`Lem_splitting_map_HE_control_beyond`; the
`P*`-distance to the pole is bounded through `hconv`) and solve the heat equation
(`CentredPastRows.heat`), so the interior parabolic gradient estimate under the curvature floor
bounds `|∇ ·|_{g(zᵢ)}`. Next split: (α) the `C⁰` bound on a parabolic neighbourhood of the
`2ρ`-balls (with the curvature floor); (β) the generic interior gradient estimate for heat
solutions on a Ricci flow parabolic ball with `|Rm| ≤ r₀⁻²`.

*Refute verdict.* Not vacuous: static flat `ℝ⁴` rows, identity correspondence, linear `y`:
`|d(·)| = ‖B row‖`, any `ρ`. Fails at singular points (no uniform gradient), hence a regular
chart point. The differential read is `mvfderiv` of a smooth function
(`centredSplitCoord_slice_contMDiff`), not a junk value; `U`, `Λ`, `ρ` precede `n` and the
sequence, and only eventual statements are made. -/
def CentredLimitSplitGradPointwiseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
    ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)), ∃ (Λ : ℝ≥0) (ρ : ℝ), 0 < ρ ∧
      ∀ x₁ ∈ U, ∀ xs : ∀ n, (X (φ (κ (σ n)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs x₁ →
        ∀ᶠ n in atTop, ∀ (x' : (X (φ (κ (σ n)))).data.M) (a : Fin 2),
          riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric (z (φ (κ (σ n)))).time)
            (xs n) x' < ENNReal.ofReal (2 * ρ) →
          ∀ v : TangentSpace 𝓘(ℝ, E) x',
            |mvfderiv 𝓘(ℝ, E) (centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n))))
                (z (φ (κ (σ n)))).time (p (φ (κ (σ n)))) a) x' v| ≤
              Λ * Real.sqrt (((X (φ (κ (σ n)))).data.S.base.metric
                (z (φ (κ (σ n)))).time).inner x' v v)

/-! ## Assembly -/

/-- **`CentredLimitSplitGradBoundStatement` over the pointwise gradient bound.** A point `y'`
with `d_{zᵢ}(xs n, y') ≤ ρ < 2ρ` lies in the `2ρ`-ball, where the differential is bounded by
`Λ`; the coordinates are smooth (`centredSplitCoord_slice_contMDiff`), so
`abs_sub_le_mul_of_gradBound_edistBall` gives the Lipschitz bound. -/
theorem centredLimitSplitGradBound_of_children
    (hP : CentredLimitSplitGradPointwiseStatement.{u} E) :
    CentredLimitSplitGradBoundStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q'
  obtain ⟨U, hU, Λ, ρ, hρ, hgrad⟩ := hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q'
  refine ⟨U, hU, Λ, ρ, hρ, fun x₁ hx₁ xs hxs => ?_⟩
  filter_upwards [hgrad x₁ hx₁ xs hxs] with n hn y' a hy'
  have hlt : riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric (z (φ (κ (σ n)))).time)
      (xs n) y' < ENNReal.ofReal (2 * ρ) :=
    hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  exact abs_sub_le_mul_of_gradBound_edistBall _
    (centredSplitCoord_slice_contMDiff h (φ (κ (σ n))) a) Λ (fun x hx v => hn x a hx v) hlt

end RicciFlow.Bamler.Structure
