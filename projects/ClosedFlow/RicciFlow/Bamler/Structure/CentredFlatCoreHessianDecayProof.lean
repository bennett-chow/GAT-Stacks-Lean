/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreA2C1Proof

/-! # Hessian decay at the past slice (A2b) over local `L²` decay

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135). The child `CentredPastSliceHessianDecayStatement` of
`CentredFlatCoreA2C1Proof.lean` (uniform decay of the chart Hessians of the past-slice
coordinates on balls) is closed here over

* the sibling child `CentredPastSliceJetBoundsStatement` (A2a), which supplies smoothness and a
  bound on the third derivatives, i.e. a Lipschitz bound on the Hessians, and
* the new child `CentredPastSliceHessianL2DecayStatement`: the Lebesgue `L²` norms of the chart
  Hessians on each ball tend to `0`.

The assembly is the generic `eventually_norm_le_of_lintegral_sq_ball`: on a finite-dimensional
space with an additive Haar measure, local `L²` decay on `B(0, R + 1)` and a uniform Lipschitz
bound on `B̄(0, R + 1)` give uniform decay on `B̄(0, R)`. If `‖fᵢ(x)‖ > ε`, then `‖fᵢ‖ ≥ ε / 2` on
a ball of a fixed radius around `x`, whose measure does not depend on `x`.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Analysis

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Local `L²` decay plus a Lipschitz bound give uniform decay on a ball.** On a
finite-dimensional space with an additive Haar measure, if `fᵢ` is eventually differentiable
on `B̄(0, R + 1)` with `‖Dfᵢ‖ ≤ L` there, and `∫_{B(0, R + 1)} ‖fᵢ‖² → 0`, then eventually
`‖fᵢ‖ ≤ ε` on `B̄(0, R)`. -/
theorem eventually_norm_le_of_lintegral_sq_ball (μ : Measure V) [μ.IsAddHaarMeasure]
    {f : ℕ → V → F} {R L : ℝ}
    (hdiff : ∀ᶠ i in atTop, ∀ q ∈ closedBall (0 : V) (R + 1), DifferentiableAt ℝ (f i) q)
    (hb : ∀ᶠ i in atTop, ∀ q ∈ closedBall (0 : V) (R + 1), ‖fderiv ℝ (f i) q‖ ≤ L)
    (hL2 : Tendsto (fun i => ∫⁻ q in ball (0 : V) (R + 1), ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : V) R, ‖f i x‖ ≤ ε := by
  set ρ := min 1 (ε / (2 * (|L| + 1))) with hρdef
  have hL1 : 0 < |L| + 1 := by positivity
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ 2) * μ (ball (0 : V) ρ) with hcdef
  have hc : 0 < c := by
    refine ENNReal.mul_pos ?_ (measure_ball_pos μ (0 : V) hρ).ne'
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [hL2.eventually (gt_mem_nhds hc), hb, hdiff] with i hi hLi hdi x hx
  by_contra hcon
  rw [not_le] at hcon
  have hsub : ball x ρ ⊆ ball (0 : V) (R + 1) := by
    intro y hy
    rw [mem_ball_zero_iff]
    have h1 : ‖y - x‖ < ρ := mem_ball_iff_norm.1 hy
    have h2 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    have h3 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      have := norm_add_le x (y - x)
      simpa using this
    have h4 : ρ ≤ 1 := min_le_left _ _
    linarith
  have hsubc : ball x ρ ⊆ closedBall (0 : V) (R + 1) := hsub.trans ball_subset_closedBall
  have hlow : ∀ y ∈ ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ≤ ENNReal.ofReal (‖f i y‖ ^ 2) := by
    intro y hy
    have hmv := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdi z (hsubc hz)) (fun z hz => hLi z (hsubc hz)) (mem_ball_self hρ) hy
    have hyx : ‖y - x‖ < ε / (2 * (|L| + 1)) :=
      (mem_ball_iff_norm.1 hy).trans_le (min_le_right _ _)
    have hLy : L * ‖y - x‖ ≤ ε / 2 := by
      calc L * ‖y - x‖ ≤ (|L| + 1) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (norm_nonneg _)
        _ ≤ (|L| + 1) * (ε / (2 * (|L| + 1))) :=
            mul_le_mul_of_nonneg_left hyx.le hL1.le
        _ = ε / 2 := by field_simp
    have hfy : ε / 2 ≤ ‖f i y‖ := by
      have h1 : ‖f i x‖ ≤ ‖f i y‖ + ‖f i y - f i x‖ := by
        have := norm_sub_le (f i y) (f i y - f i x)
        simpa using this
      linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hfy 2)
  have hge : c ≤ ∫⁻ q in ball (0 : V) (R + 1), ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ := by
    calc c = ∫⁻ _ in ball x ρ, ENNReal.ofReal ((ε / 2) ^ 2) ∂μ := by
          rw [setLIntegral_const, Measure.addHaar_ball_center μ x ρ, hcdef]
      _ ≤ ∫⁻ q in ball x ρ, ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ :=
          lintegral_mono_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet hlow)
      _ ≤ ∫⁻ q in ball (0 : V) (R + 1), ENNReal.ofReal (‖f i q‖ ^ 2) ∂μ :=
          lintegral_mono_set hsub
  exact absurd hi (not_lt.2 hge)

end RicciFlow.Analysis

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child A2b-L²: local `L²` decay of the chart Hessians at the past slice** (TeX lines
7128–7135). Same row hypotheses and charts as `CentredPastSliceHessianDecayStatement`. For every
radius `R`, the Lebesgue integral over `B(0, R)` of the squared norm of the chart second
derivative of the coordinates at time `zᵢ - 1/16` tends to `0`.

*Why true.* It is implied by the parent (uniform decay on `B̄(0, R)` and `vol B(0, R) < ∞`),
which holds by the paper's argument: for a strong `(2, δᵢ, 1)`-splitting map
`∫∫ |∇² y|² dν dt ≤ C δᵢ → 0` over the band (`Prop_properties_splitting_map`); the conjugate
heat kernel based at `(pᵢ, zᵢ)` is bounded below on chart images of compact sets over
`[zᵢ - 1/8, zᵢ - 1/16]` (entropy bound `-A`, `r_Rm(pᵢ, zᵢ) ≥ 1`, Gaussian lower bounds), so
`∇² y → 0` in space-time `L²` on chart cylinders; interior parabolic estimates for the
linear system satisfied by `∇² y` carry this to the top slice `zᵢ - 1/16`. Equivalently
(TeX 7128–7133) the coordinates converge locally smoothly to a splitting of the flat limit, whose
Hessian vanishes. The chart Hessian differs from `∇² y` by `Γ * ∂y` with `Γ → 0` by the `C¹`
convergence of the metrics (`FlatWindowConverges`) and `∂y` bounded (A2a).

*Strictly smaller.* An integral bound; no pointwise or uniform statement. -/
def CentredPastSliceHessianL2DecayStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ (R : ℝ) (j : Fin 2), Tendsto (fun i => ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R,
      ENNReal.ofReal
        (‖iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x‖ ^ 2))
      atTop (𝓝 0)

/-- **`CentredPastSliceHessianDecayStatement` over A2a and the `L²` child.** For the radius `R`
take `N = ⌈R⌉₊`, so `B̄(0, R + 1) ⊆ B̄(0, N + 1) ⊆ B(0, N + 2)`; A2a gives smoothness there and a
bound on the third derivatives, which is the Lipschitz bound of the Hessians, and
`eventually_norm_le_of_lintegral_sq_ball` turns the `L²` decay into uniform decay. -/
theorem centredPastSliceHessianDecay_of_children
    (hJ : CentredPastSliceJetBoundsStatement.{u} E)
    (hL2 : CentredPastSliceHessianL2DecayStatement.{u} E) :
    CentredPastSliceHessianDecayStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat R ε hε
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hL' := hL2 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  suffices hj : ∀ j : Fin 2, ∀ᶠ i in atTop, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R,
      ‖iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x‖ ≤ ε by
    filter_upwards [Filter.eventually_all.2 hj] with i hi x hx j using hi j x hx
  intro j
  set N : ℕ := ⌈R⌉₊ with hNdef
  have hRN : R + 1 ≤ (N : ℝ) + 1 := by
    have := Nat.le_ceil R
    linarith
  have hsubN : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (R + 1) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) ((N : ℝ) + 1) :=
    closedBall_subset_closedBall hRN
  have hsubO : closedBall (0 : EuclideanSpace ℝ (Fin 4)) ((N : ℝ) + 1) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 4)) ((N : ℝ) + 2) :=
    closedBall_subset_ball (by linarith)
  have hfin : ∀ m : ℕ, (m : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m => by
    exact_mod_cast ENat.natCast_lt_top m
  obtain ⟨hsm, hbd⟩ := hJ' N j
  obtain ⟨C, hC⟩ := hbd 3
  refine RicciFlow.Analysis.eventually_norm_le_of_lintegral_sq_ball volume (L := C)
    (f := fun i => iteratedFDeriv ℝ 2 (pastChartCoord B y (fun i => (z i).time) p φ χ i j))
    ?_ ?_ (hL' (R + 1) j) hε
  · filter_upwards [hsm] with i hi q hq
    have hq' := hsubO (hsubN hq)
    exact (hi.contDiffAt (isOpen_ball.mem_nhds hq')).differentiableAt_iteratedFDeriv (m := 2)
      (hfin 2)
  · filter_upwards [hC] with i hi q hq
    rw [norm_fderiv_iteratedFDeriv]
    exact hi q (hsubN hq)

end RicciFlow.Bamler.Structure
