/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreA2C1Proof
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof
import RicciFlow.Analysis.Calculus.PointwiseOfLocalL2

/-! # The Gram limit (A2c) and the pole value (A2d) at the past slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135: local smooth convergence `y⃗ᵢ → y⃗_∞` on `ℛ`, and `y⃗_∞` induces a
splitting on `ℛ_{(-∞, -1)}` by `Thm_limit_from_strong_splitting`). Two children of
`CentredFlatCoreA2C1Proof.lean` are closed here.

* `CentredPastSliceGramStatement` (A2c) over the sibling A2a
  (`CentredPastSliceJetBoundsStatement`) and the new child
  `CentredPastSliceGramL2DecayStatement`: the Lebesgue `L²` norm on chart balls of the Gram
  error `⟪∇Yⱼ, ∇Yₖ⟫ - δⱼₖ` tends to `0`. A2a bounds the first and second chart derivatives,
  hence the derivative of the Gram entries (`hasFDerivAt_inner_gradient_bound`), and the
  generic `tendsto_zero_of_lintegral_sq` turns local `L²` decay into pointwise decay at `0`.
* `CentredPastPoleValueStatement` (A2d) over two new children about the Laplacian of the
  centred coordinates along the worldline of `pᵢ` on `[zᵢ - 1/16, zᵢ]`: a uniform bound
  (`CentredPolePastLaplacianBoundStatement`) and uniform decay away from `zᵢ`
  (`CentredPolePastLaplacianDecayStatement`). Since `Y(pᵢ, zᵢ) = 0` and `∂ₛ Y = ΔY`, the mean
  value inequality on `[zᵢ - η, zᵢ]` and on `[zᵢ - 1/16, zᵢ - η]` gives
  `|Y(pᵢ, zᵢ - 1/16)| ≤ C η + ε / 64`.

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

section GramCalculus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The norm of a gradient is the norm of the first derivative. -/
theorem norm_gradient_eq_norm_iteratedFDeriv_one (f : V → ℝ) (x : V) :
    ‖gradient f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]
  exact (InnerProductSpace.toDual ℝ V).symm.norm_map _

/-- **The derivative of a gradient Gram entry.** If `u, v` are `C²` at `q`, then
`x ↦ ⟪∇u(x), ∇v(x)⟫` is differentiable at `q` with derivative of norm at most
`‖Du‖ ‖D²v‖ + ‖D²u‖ ‖Dv‖`. -/
theorem hasFDerivAt_inner_gradient_bound {u v : V → ℝ} {q : V}
    (hu : ContDiffAt ℝ 2 u q) (hv : ContDiffAt ℝ 2 v q) :
    DifferentiableAt ℝ (fun x => inner ℝ (gradient u x) (gradient v x)) q ∧
    ‖fderiv ℝ (fun x => inner ℝ (gradient u x) (gradient v x)) q‖ ≤
      ‖iteratedFDeriv ℝ 1 u q‖ * ‖iteratedFDeriv ℝ 2 v q‖ +
        ‖iteratedFDeriv ℝ 2 u q‖ * ‖iteratedFDeriv ℝ 1 v q‖ := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (fderiv ℝ v) q :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let G : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hGn : ∀ φ, ‖G φ‖ = ‖φ‖ := fun φ => (InnerProductSpace.toDual ℝ V).symm.norm_map φ
  have hgu : HasFDerivAt (gradient u) (G.comp (fderiv ℝ (fderiv ℝ u) q)) q :=
    G.hasFDerivAt.comp q hdu.hasFDerivAt
  have hgv : HasFDerivAt (gradient v) (G.comp (fderiv ℝ (fderiv ℝ v) q)) q :=
    G.hasFDerivAt.comp q hdv.hasFDerivAt
  have hin := hgu.inner ℝ hgv
  have hD2 : ∀ f : V → ℝ, ‖fderiv ℝ (fderiv ℝ f) q‖ = ‖iteratedFDeriv ℝ 2 f q‖ := by
    intro f
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  refine ⟨hin.differentiableAt, ?_⟩
  rw [hin.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  rw [hGn, hGn, norm_gradient_eq_norm_iteratedFDeriv_one, norm_gradient_eq_norm_iteratedFDeriv_one,
    ← hD2 u, ← hD2 v]
  calc _ ≤ ‖iteratedFDeriv ℝ 1 u q‖ * (‖fderiv ℝ (fderiv ℝ v) q‖ * ‖w‖) +
        ‖fderiv ℝ (fderiv ℝ u) q‖ * ‖w‖ * ‖iteratedFDeriv ℝ 1 v q‖ := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end GramCalculus

section GramLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Gram entries at the centre from local `L²` decay.** If `uᵢ, vᵢ` are eventually `C²` on
`B(0, r)` with eventually uniformly bounded first and second derivatives there, and the
`L²(B(0, r))` norm of `⟪∇uᵢ, ∇vᵢ⟫ - c` tends to `0`, then `⟪∇uᵢ(0), ∇vᵢ(0)⟫ → c`. -/
theorem tendsto_inner_gradient_zero_of_lintegral (μ : Measure V) [μ.IsOpenPosMeasure]
    {u v : ℕ → V → ℝ} {c r C : ℝ} (hr : 0 < r)
    (hu : ∀ᶠ i in atTop, ContDiffOn ℝ 2 (u i) (ball (0 : V) r))
    (hv : ∀ᶠ i in atTop, ContDiffOn ℝ 2 (v i) (ball (0 : V) r))
    (hb : ∀ᶠ i in atTop, ∀ x ∈ ball (0 : V) r,
      ‖iteratedFDeriv ℝ 1 (u i) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (u i) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 1 (v i) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (v i) x‖ ≤ C)
    (hL2 : Tendsto (fun i => ∫⁻ x in ball (0 : V) r,
      ENNReal.ofReal ((inner ℝ (gradient (u i) x) (gradient (v i) x) - c) ^ 2) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun i => inner ℝ (gradient (u i) 0) (gradient (v i) 0)) atTop (𝓝 c) := by
  suffices hkey : Tendsto (fun i => inner ℝ (gradient (u i) 0) (gradient (v i) 0) - c) atTop
      (𝓝 0) by
    simpa using hkey.add_const c
  refine tendsto_zero_of_lintegral_sq μ (W := ball (0 : V) r) isOpen_ball
    (f := fun i x => inner ℝ (gradient (u i) x) (gradient (v i) x) - c) ?_ ?_ ?_ 0
    (mem_ball_self hr)
  · intro Q hQ _
    filter_upwards [hu, hv] with i hui hvi q hq
    have hq' : ball (0 : V) r ∈ 𝓝 q := isOpen_ball.mem_nhds (hQ hq)
    exact (hasFDerivAt_inner_gradient_bound (hui.contDiffAt hq')
      (hvi.contDiffAt hq')).1.sub_const c
  · intro Q hQ _
    refine ⟨C * C + C * C, ?_⟩
    filter_upwards [hu, hv, hb] with i hui hvi hbi q hq
    have hq' : ball (0 : V) r ∈ 𝓝 q := isOpen_ball.mem_nhds (hQ hq)
    obtain ⟨b1u, b2u, b1v, b2v⟩ := hbi q (hQ hq)
    have hC : 0 ≤ C := (norm_nonneg _).trans b1u
    rw [fderiv_sub_const]
    refine (hasFDerivAt_inner_gradient_bound (hui.contDiffAt hq')
      (hvi.contDiffAt hq')).2.trans ?_
    exact add_le_add (mul_le_mul b1u b2v (norm_nonneg _) hC)
      (mul_le_mul b2u b1v (norm_nonneg _) hC)
  · intro x hx
    refine ⟨ball (0 : V) r, isOpen_ball.mem_nhds hx, ?_⟩
    simpa only [Real.norm_eq_abs, sq_abs] using hL2

end GramLimit

end RicciFlow.Analysis

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## A2c: the Gram matrix at the centre -/

/-- **Child A2c-L²: local `L²` decay of the chart Gram error at the past slice** (TeX lines
7128–7135). Same row hypotheses and charts as `CentredPastSliceGramStatement`. For every radius
`R`, the Lebesgue integral over `B(0, R)` of `(⟪∇Yⱼ, ∇Yₖ⟫ - δⱼₖ)²`, for the Euclidean chart
gradients of the coordinates at time `zᵢ - 1/16`, tends to `0`.

*Why true.* The strong splitting bound `∫∫ |⟨∇yⱼ, ∇yₖ⟩_g - δⱼₖ| dν dt ≤ δᵢ → 0`
(`IsStrongSplittingMap.gram`), the conjugate heat kernel lower bound on chart images of compact
sets over `[zᵢ - 1/8, zᵢ - 1/16]` (entropy `≥ -A`, `r_Rm(pᵢ, zᵢ) ≥ 1`), and interior estimates
give `⟨∇yⱼ, ∇yₖ⟩_g → δⱼₖ` locally uniformly at the slice (TeX 7128–7133: `y⃗ᵢ → y⃗_∞` locally
smoothly and `y⃗_∞` is a splitting by `Thm_limit_from_strong_splitting`). The chart metric
converges to the Euclidean one (`FlatWindowConverges`) and the gradients are bounded (A2a), so
the Euclidean Gram error tends to `0` uniformly on `B(0, R)`, hence in `L²`.

*Strictly smaller.* An integral bound; no pointwise statement. -/
def CentredPastSliceGramL2DecayStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (R : ℝ) (j k : Fin 2), Tendsto (fun i => ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 4)) R,
      ENNReal.ofReal ((inner ℝ
        (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i j) x)
        (gradient (pastChartCoord B y (fun i => (z i).time) p φ χ i k) x) -
          (if j = k then 1 else 0)) ^ 2)) atTop (𝓝 0)

/-- **`CentredPastSliceGramStatement` over A2a and the `L²` child.** A2a with `N = 0` gives
smoothness on `B(0, 2)` and bounds on the first and second derivatives on `B̄(0, 1)`;
`tendsto_inner_gradient_zero_of_lintegral` on `B(0, 1)` concludes. -/
theorem centredPastSliceGram_of_children
    (hJ : CentredPastSliceJetBoundsStatement.{u} E)
    (hG : CentredPastSliceGramL2DecayStatement.{u} E) :
    CentredPastSliceGramStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat j k
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hG' := hG hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat 1 j k
  obtain ⟨hsj, hbj⟩ := hJ' 0 j
  obtain ⟨hsk, hbk⟩ := hJ' 0 k
  obtain ⟨C1j, hC1j⟩ := hbj 1
  obtain ⟨C2j, hC2j⟩ := hbj 2
  obtain ⟨C1k, hC1k⟩ := hbk 1
  obtain ⟨C2k, hC2k⟩ := hbk 2
  have e1 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have e2 : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
  rw [e1] at hC1j hC2j hC1k hC2k
  rw [e2] at hsj hsk
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hsub2 : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ ball 0 2 :=
    ball_subset_ball (by norm_num)
  refine RicciFlow.Analysis.tendsto_inner_gradient_zero_of_lintegral volume (r := 1)
    (C := max (max C1j C2j) (max C1k C2k)) one_pos ?_ ?_ ?_ hG'
  · filter_upwards [hsj] with i hi
    exact (hi.mono hsub2).of_le (by simp)
  · filter_upwards [hsk] with i hi
    exact (hi.mono hsub2).of_le (by simp)
  · filter_upwards [hC1j, hC2j, hC1k, hC2k] with i a b c d x hx
    exact ⟨(a x (hsub hx)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (b x (hsub hx)).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (c x (hsub hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (d x (hsub hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ## A2d: the pole value -/

/-- **Child A2d-bound: the Laplacian along the worldline of `pᵢ` is bounded near `zᵢ`** (TeX
lines 7128–7129). Same row hypotheses as `CentredPastPoleValueStatement`, no charts. For the
centred coordinates `Y = B (y - y(pᵢ, zᵢ))`, one constant bounds `|Δ_{g(s)} Yⱼ(s)|(pᵢ)` for
`s ∈ [zᵢ - 1/16, zᵢ]`, eventually.

*Why true.* `r_Rm(pᵢ, zᵢ) ≥ 1` bounds the curvature on `P(pᵢ, zᵢ; 1)`;
`Lem_splitting_map_HE_control_beyond` (TeX line 6454) bounds `Y` on `P*`-neighbourhoods of
`(pᵢ, zᵢ)`, which contain `B(pᵢ, s, 1/2)` for `s ∈ [zᵢ - 1/16, zᵢ]` (`HKCorPnbhdinPstar`), and
interior parabolic estimates for `∂ₜ Y = ΔY` then bound `∇² Y`, hence `ΔY`, at `(pᵢ, s)`.

*Strictly smaller.* A bound along one worldline; no convergence. -/
def CentredPolePastLaplacianBoundStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ j : Fin 2, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc ((z i).time - 1 / 16) (z i).time,
      |sliceLaplacian (X i).data.S.base.metric s
        (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)) j s)
        (p i)| ≤ C

/-- **Child A2d-decay: the Laplacian along the worldline of `pᵢ` decays away from `zᵢ`** (TeX
lines 7128–7135). Same row hypotheses as `CentredPastPoleValueStatement`, no charts. For every
`η > 0`, `sup_{s ∈ [zᵢ - 1/16, zᵢ - η]} |Δ_{g(s)} Yⱼ(s)|(pᵢ) → 0`.

*Why true.* Once `δᵢ < η`, the times `s ≤ zᵢ - η` lie in the strong splitting band
`[zᵢ - δᵢ⁻¹, zᵢ - δᵢ]`, where `∫∫ |∇² Y|² dν dt ≤ C δᵢ → 0` (`Prop_properties_splitting_map`);
the conjugate kernel is bounded below on `B(pᵢ, s, 1/2)` for `s ∈ [zᵢ - 1/8, zᵢ - η / 2]`
(entropy `≥ -A`, `r_Rm(pᵢ, zᵢ) ≥ 1`), and interior estimates for the linear system of `∇² Y`
make `∇² Y → 0`, hence `ΔY → 0`, uniformly at `(pᵢ, s)`. Equivalently (TeX 7128–7133) `Y`
converges locally smoothly to a splitting map of the flat limit, which is harmonic.

*Strictly smaller.* Away from `zᵢ` only, along one worldline. -/
def CentredPolePastLaplacianDecayStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (j : Fin 2) (η ε : ℝ), 0 < η → 0 < ε → ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((z i).time - 1 / 16) ((z i).time - η),
        |sliceLaplacian (X i).data.S.base.metric s
          (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)) j s)
          (p i)| ≤ ε

/-- **`CentredPastPoleValueStatement` over its two Laplacian children.** The centred
coordinates vanish at `(pᵢ, zᵢ)` and solve `∂ₛ Y = ΔY` on `[zᵢ - 1/16, zᵢ]`, which lies in the
heat band `[zᵢ - δᵢ⁻¹, zᵢ + 1]` (`δᵢ ≤ 1/100`). For `ε > 0` take
`η = min (1/32) (ε / (4 (|C| + 1)))`: the mean value inequality gives
`|Y(zᵢ) - Y(zᵢ - η)| ≤ C η ≤ ε / 4` and `|Y(zᵢ - η) - Y(zᵢ - 1/16)| ≤ ε / 64`. -/
theorem centredPastPoleValue_of_children
    (hbd : CentredPolePastLaplacianBoundStatement.{u} E)
    (hdec : CentredPolePastLaplacianDecayStatement.{u} E) :
    CentredPastPoleValueStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 j
  obtain ⟨C, hC⟩ := hbd hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    h12 h13 h14 h15 j
  have hdec' := hdec hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 j
  have hheat : ∀ i, ∀ s ∈ Icc ((z i).time - 1 / 16) (z i).time,
      HasDerivWithinAt (fun s => splittingLinearAction (B i)
        (poleShiftedCoordinates (y i) (z i).time (p i)) j s (p i))
        (sliceLaplacian (X i).data.S.base.metric s (splittingLinearAction (B i)
          (poleShiftedCoordinates (y i) (z i).time (p i)) j s) (p i))
        (Icc ((z i).time - 1 / 16) (z i).time) s := by
    intro i s hs
    have hinv : (100 : ℝ) ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (h1 i)]
      calc δ i ≤ 1 / 100 := h3 i
        _ = 100⁻¹ := by norm_num
    have hsub : Icc ((z i).time - 1 / 16) (z i).time ⊆
        Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) := by
      refine Icc_subset_Icc ?_ (by linarith)
      unfold splittingStart
      rw [one_pow, mul_one]
      linarith
    have hall := (poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) (y i) (B i) (z i).time (p i)
      (h9 i) (h10 i)).2 j s (hsub hs) (p i)
    exact hall.mono hsub
  have hzero : ∀ i, splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))
      j (z i).time (p i) = 0 := by
    intro i
    simp [splittingLinearAction, poleShiftedCoordinates]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (1 / 32) (ε / (4 * (|C| + 1))) with hηdef
  have hC1 : 0 < |C| + 1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 32 := min_le_left _ _
  have hη2 : η ≤ ε / (4 * (|C| + 1)) := min_le_right _ _
  have hCη : C * η ≤ ε / 4 := by
    calc C * η ≤ (|C| + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hη.le
      _ ≤ (|C| + 1) * (ε / (4 * (|C| + 1))) := mul_le_mul_of_nonneg_left hη2 hC1.le
      _ = ε / 4 := by field_simp
  filter_upwards [hC, hdec' η (ε / 4) hη (by positivity)] with i hCi hDi
  set Yf : ℝ → ℝ := fun s => splittingLinearAction (B i)
    (poleShiftedCoordinates (y i) (z i).time (p i)) j s (p i)
  have hz : Yf (z i).time = 0 := hzero i
  have hm1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (z i).time - η)
    (b := (z i).time) (f := Yf)
    (fun s hs => (hheat i s ⟨by linarith [hs.1], hs.2⟩).mono (Icc_subset_Icc (by linarith)
      le_rfl))
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hCi s ⟨by linarith [hs.1], hs.2.le⟩) (z i).time ⟨by linarith, le_rfl⟩
  have hm2 := norm_image_sub_le_of_norm_deriv_le_segment' (a := (z i).time - 1 / 16)
    (b := (z i).time - η) (f := Yf)
    (fun s hs => (hheat i s ⟨hs.1, by linarith [hs.2]⟩).mono (Icc_subset_Icc le_rfl
      (by linarith)))
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hDi s ⟨hs.1, hs.2.le⟩) ((z i).time - η) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs, hz, zero_sub, abs_neg] at hm1
  rw [Real.norm_eq_abs] at hm2
  have e1 : (z i).time - ((z i).time - η) = η := by ring
  have e2 : (z i).time - η - ((z i).time - 1 / 16) = 1 / 16 - η := by ring
  rw [e1] at hm1
  rw [e2] at hm2
  have hm2' : ε / 4 * (1 / 16 - η) ≤ ε / 4 * (1 / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change dist (Yf ((z i).time - 1 / 16)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  have ha := abs_le.1 (hm1.trans hCη)
  have hb := abs_le.1 (hm2.trans hm2')
  rw [abs_lt]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

end RicciFlow.Bamler.Structure
