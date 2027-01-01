/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffSmoothProof
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof

/-! # Child (a2-iii-1), the chart heat equation with the time-vector drift, over three children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

`centredChartCoordHeatDrift_of_children` proves the frozen `CentredChartCoordHeatDriftStatement`
(`CentredChartFamilyCoordPDEProof.lean`) over three generic children, none of which mentions
rows, limits or charts of a metric flow:

* `ChartHeatTimeChainStatement` (the chain rule): for `f(x₁, s) = u(t₀ + s, Φ(x₁, s))` with
  `u` jointly differentiable and `∂_t u = D`, `df(w) = w_s D + d(u_{t₀+s})(dΦ w)`;
* `GramTimeVectorStatement` (linear algebra): if `L : ℝ^d → E` has invertible Gram matrix
  `G_ab = B(L e_a, L e_b)` for a symmetric `B` and `d = dim E`, then
  `ℓ v = Σ_k (G^{km} B(v, L e_m)) ℓ(L e_k)` (`v = α^k L e_k` with `G α = τ`);
* `MovingSliceLaplacianStatement` (the Laplacian in a moving slice): the classical coordinate
  formula `Δ f(Ψ x₁) = G^{ab}(∂_a∂_b F - Γ^k_ab ∂_k F)` read off the joint jets of a function
  `F` of `(x₁, s)` whose slice at `s` is `f ∘ Ψ` (from `sliceChartLaplacianFormula`).

The generic assembly is `cchd_core`; the row identification (`Ψᵢ` near `x` is the read
`lrstRead (Dg.map i)`, the slice is `lrstSliceRead`, `ccpMetric` and `ccpTime` are the Gram and
mixed coefficients, the centred coordinates are smooth and solve the heat equation at the
interior row time `Tᵢ + s`) is in `centredChartCoordHeatDrift_of_children`. Size: 415 lines.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child: the time chain rule through a moving map.** For `Φ : ℝ^d × ℝ → M` differentiable
at `x`, `u : ℝ → M → ℝ` jointly differentiable at `(t₀ + x_s, Φ x)` with `∂_t u = D` there, the
function `f(x₁, s) = u(t₀ + s, Φ(x₁, s))` has `df_x(w) - w_s D = d(u_{t₀+x_s})(dΦ_x w)`.

*Why true.* `f = u ∘ (t₀ + s, Φ)`; the chain rule, `d(t₀ + s) = ds`, and the splitting of the
differential of a function on `ℝ × M` into its partial differentials
(`mfderiv_prod_eq_add_apply`). -/
def ChartHeatTimeChainStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (d : ℕ) (u : ℝ → M → ℝ) (Φ : EuclideanSpace ℝ (Fin d) × ℝ → M) (t₀ D : ℝ)
    (x : EuclideanSpace ℝ (Fin d) × ℝ),
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x →
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry u) (t₀ + x.2, Φ x) →
    HasDerivAt (fun t => u t (Φ x)) D (t₀ + x.2) →
    ∀ w : EuclideanSpace ℝ (Fin d) × ℝ,
      fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x w - w.2 * D =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x w)

variable (E) in
/-- **Child: solving for the time vector.** Let `B` be a symmetric bilinear form on `E`,
`L : ℝ^d → E` linear with `d = dim E` and invertible Gram matrix `G_ab = B(L e_a, L e_b)`, and
`τ_m = B(v, L e_m)`. Then for every linear `ℓ`, `ℓ v = Σ_k (Σ_m G^{km} τ_m) ℓ(L e_k)`.

*Why true.* `G` invertible forces `L` injective, hence bijective (equal dimensions); write
`v = L β`. Then `τ = Gᵀ β = G β`, so `G⁻¹ τ = β` and `ℓ v = Σ_k β_k ℓ(L e_k)`. -/
def GramTimeVectorStatement : Prop :=
  ∀ (d : ℕ) (B : E →L[ℝ] E →L[ℝ] ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (v : E)
    (ℓ : E →L[ℝ] ℝ) (G : Matrix (Fin d) (Fin d) ℝ) (τ Df : Fin d → ℝ),
    d = Module.finrank ℝ E → (∀ v w, B v w = B w v) →
    (∀ a b, G a b = B (L (EuclideanSpace.single a 1)) (L (EuclideanSpace.single b 1))) →
    (∀ m, τ m = B v (L (EuclideanSpace.single m 1))) →
    (∀ k, Df k = ℓ (L (EuclideanSpace.single k 1))) → G.det ≠ 0 →
    ℓ v = ∑ k, (∑ m, G⁻¹ k m * τ m) * Df k

variable (E) in
/-- **Child: the Laplacian in a moving slice.** Let `Ψ : ℝ^d → M` be smooth on an open `U ∋ x₁`,
`d = dim M`, `f` smooth on `M`, and let `F, G` be functions of `(x₁', s)` whose slices at
`s = x_s` are `f ∘ Ψ` and the pulled back metric matrix `g(dΨ e_a, dΨ e_b)`. If `F` is `C²` and
the entries of `G` are differentiable at `x`, and `det G(x) ≠ 0`, then
`Δ f(Ψ x₁) = G^{ab}(∂_a∂_b F - ∂_k F Γ^k_ab)` with the joint spatial jets of `F` and `G` at `x`.

*Why true.* `sliceChartLaplacianFormula` gives the formula with the jets of the slices; a spatial
derivative of a function of `(x₁', s)` at `x` is the derivative of its slice
(`fderiv_left_slice_eq_comp_inl`, `hessian_left_slice_apply`). -/
def MovingSliceLaplacianStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (d : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → M) (f : M → ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d) × ℝ),
    d = Module.finrank ℝ E → IsOpen U → x.1 ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Ψ U →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → (∀ z, F (z, x.2) = f (Ψ z)) →
    (∀ z (a b : Fin d), G (z, x.2) a b = g.inner (Ψ z)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ z (EuclideanSpace.single a 1))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ z (EuclideanSpace.single b 1))) →
    ContDiffAt ℝ 2 F x → (∀ a b : Fin d, DifferentiableAt ℝ (fun x' => G x' a b) x) →
    (G x).det ≠ 0 →
    laplacian (LeviCivita g) g f (Ψ x.1) =
      ∑ a, ∑ b, (G x)⁻¹ a b * (iteratedFDeriv ℝ 2 F x
        ![(EuclideanSpace.single a (1 : ℝ), 0), (EuclideanSpace.single b (1 : ℝ), 0)] -
        ∑ k, fderiv ℝ F x (EuclideanSpace.single k (1 : ℝ), 0) * ∑ m, (G x)⁻¹ k m *
          ((fderiv ℝ (fun x' => G x' b m) x (EuclideanSpace.single a 1, 0) +
            fderiv ℝ (fun x' => G x' a m) x (EuclideanSpace.single b 1, 0) -
            fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single m 1, 0)) / 2))

/-! ## The generic assembly -/

/-- The index algebra of the drift: `G^{ab}(H_ab - ∂_k f Γ^k_ab) + β^k ∂_k f` regrouped. -/
theorem cchd_drift_algebra {d : ℕ} (A H : Fin d → Fin d → ℝ) (Γ : Fin d → Fin d → Fin d → ℝ)
    (Df β : Fin d → ℝ) :
    ∑ a, ∑ b, A a b * (H a b - ∑ k, Df k * Γ k a b) + ∑ k, β k * Df k =
      ∑ k, ∑ l, A k l * H k l + ∑ k, (-∑ a, ∑ b, A a b * Γ k a b + β k) * Df k := by
  have h1 : ∑ a, ∑ b, A a b * ∑ k, Df k * Γ k a b =
      ∑ k, (∑ a, ∑ b, A a b * Γ k a b) * Df k := by
    calc ∑ a, ∑ b, A a b * ∑ k, Df k * Γ k a b = ∑ a, ∑ b, ∑ k, A a b * Γ k a b * Df k := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ a, ∑ k, ∑ b, A a b * Γ k a b * Df k :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, A a b * Γ k a b * Df k := Finset.sum_comm
      _ = ∑ k, (∑ a, ∑ b, A a b * Γ k a b) * Df k := by simp_rw [Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, add_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, h1]
  ring

/-- **The drift equation in a moving chart, generic form.** A solution `u` of the heat equation
of `g` at time `t₀ + x_s`, read through `Φ` (whose slice at `x_s` is `Ψ`), satisfies
`∂_s f = G^{kl} ∂_k∂_l f + b^k ∂_k f` at `x` with `b^k = -G^{ab} Γ^k_ab + G^{km} τ_m`, where `G` is
the Gram matrix of the slice and `τ_m = g(∂_s Φ, ∂_m Ψ)`. -/
theorem cchd_core (hchain : ChartHeatTimeChainStatement.{u} E)
    (hgram : GramTimeVectorStatement E) (hlap : MovingSliceLaplacianStatement.{u} E)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (u : ℝ → M → ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) × ℝ → M) (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d) × ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (τ : EuclideanSpace ℝ (Fin d) × ℝ → Fin d → ℝ) (hd : d = Module.finrank ℝ E)
    (hΦ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) ∞ Φ x)
    (hu : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t₀ + x.2, Φ x))
    (hus : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (t₀ + x.2)))
    (hheat : HasDerivAt (fun t => u t (Φ x)) (laplacian (LeviCivita g) g (u (t₀ + x.2)) (Φ x))
      (t₀ + x.2))
    (hU : IsOpen U) (hxU : x.1 ∈ U) (hΨ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Ψ U)
    (hΨΦ : Ψ = fun z => Φ (z, x.2))
    (hGs : ∀ z (a b : Fin d), G (z, x.2) a b = g.inner (Ψ z)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ z (EuclideanSpace.single a 1))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ z (EuclideanSpace.single b 1)))
    (hGd : ∀ a b : Fin d, DifferentiableAt ℝ (fun x' => G x' a b) x)
    (hτ : ∀ m : Fin d, τ x m = g.inner (Φ x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x (0, 1))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x.1 (EuclideanSpace.single m 1)))
    (hdet : (G x).det ≠ 0) :
    fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (0, 1) =
      ∑ k, ∑ l, (G x)⁻¹ k l * iteratedFDeriv ℝ 2 (fun x' => u (t₀ + x'.2) (Φ x')) x
          ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
        ∑ k, (-∑ a, ∑ b, (G x)⁻¹ a b * ∑ m, (G x)⁻¹ k m *
            ((fderiv ℝ (fun x' => G x' b m) x (EuclideanSpace.single a 1, 0) +
              fderiv ℝ (fun x' => G x' a m) x (EuclideanSpace.single b 1, 0) -
              fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single m 1, 0)) / 2) +
          ∑ m, (G x)⁻¹ k m * τ x m) *
          fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0) := by
  subst hΨΦ
  have hΦd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x :=
    hΦ.mdifferentiableAt (by simp)
  have hC1 := hchain M d u Φ t₀ _ x hΦd (hu.mdifferentiableAt (by simp)) hheat
  -- the spatial tangent vectors of `Φ` are those of its slice
  have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (z, x.2))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hL : ∀ v, mfderiv (𝓡 d) 𝓘(ℝ, E) (fun z => Φ (z, x.2)) x.1 v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x (v, 0) := by
    intro v
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ ∘ fun z => (z, x.2)) x.1 v = _
    rw [mfderiv_comp_apply (f := fun z => (z, x.2)) (x := x.1) hΦd
      hι.hasMFDerivAt.mdifferentiableAt, hι.hasMFDerivAt.mfderiv]
    rfl
  have hk : ∀ k : Fin d, fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x
      (EuclideanSpace.single k (1 : ℝ), 0) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (fun z => Φ (z, x.2)) x.1 (EuclideanSpace.single k 1)) : ℝ) := by
    intro k
    have h0 : fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0) =
        fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0) -
          (EuclideanSpace.single k (1 : ℝ), (0 : ℝ)).2 *
            laplacian (LeviCivita g) g (u (t₀ + x.2)) (Φ x) := by simp
    exact h0.trans ((hC1 (EuclideanSpace.single k 1, 0)).trans
      (congrArg (fun v => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x) v)
        (hL (EuclideanSpace.single k 1)).symm))
  -- the time vector
  have hgr : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x (0, 1)) : ℝ) =
      ∑ k, (∑ m, (G x)⁻¹ k m * τ x m) *
        fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0) :=
    hgram d (g.inner (Φ x)) (mfderiv (𝓡 d) 𝓘(ℝ, E) (fun z => Φ (z, x.2)) x.1)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x (0, 1))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x)) (G x) (τ x)
      (fun k => fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k 1, 0))
      hd (fun v w => g.symm (Φ x) v w) (fun a b => hGs x.1 a b) hτ hk hdet
  -- the Laplacian
  have hτs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x' : EuclideanSpace ℝ (Fin d) × ℝ => t₀ + x'.2) x :=
    (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt
  have hFs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x' => u (t₀ + x'.2) (Φ x')) x :=
    hu.comp x (hτs.prodMk hΦ)
  have hF2 : ContDiffAt ℝ 2 (fun x' => u (t₀ + x'.2) (Φ x')) x :=
    (contMDiffAt_iff_contDiffAt.1 hFs).of_le (by simp)
  have hΔ : laplacian (LeviCivita g) g (u (t₀ + x.2)) (Φ x) =
      ∑ a, ∑ b, (G x)⁻¹ a b * (iteratedFDeriv ℝ 2 (fun x' => u (t₀ + x'.2) (Φ x')) x
        ![(EuclideanSpace.single a (1 : ℝ), 0), (EuclideanSpace.single b (1 : ℝ), 0)] -
        ∑ k, fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0) *
          ∑ m, (G x)⁻¹ k m *
          ((fderiv ℝ (fun x' => G x' b m) x (EuclideanSpace.single a 1, 0) +
            fderiv ℝ (fun x' => G x' a m) x (EuclideanSpace.single b 1, 0) -
            fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single m 1, 0)) / 2)) :=
    hlap M g d (fun z => Φ (z, x.2)) (u (t₀ + x.2)) U (fun x' => u (t₀ + x'.2) (Φ x')) G x
      hd hU hxU hΨ hus (fun _ => rfl) hGs hF2 hGd hdet
  have h01 := hC1 (0, 1)
  rw [hgr, sub_eq_iff_eq_add] at h01
  rw [h01, hΔ]
  change _ + (1 : ℝ) * _ = _
  rw [one_mul]
  refine (add_comm _ _).trans ?_
  exact cchd_drift_algebra (fun a b => (G x)⁻¹ a b)
    (fun a b => iteratedFDeriv ℝ 2 (fun x' => u (t₀ + x'.2) (Φ x')) x
      ![(EuclideanSpace.single a (1 : ℝ), 0), (EuclideanSpace.single b (1 : ℝ), 0)])
    (fun k a b => ∑ m, (G x)⁻¹ k m *
      ((fderiv ℝ (fun x' => G x' b m) x (EuclideanSpace.single a 1, 0) +
        fderiv ℝ (fun x' => G x' a m) x (EuclideanSpace.single b 1, 0) -
        fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single m 1, 0)) / 2))
    (fun k => fderiv ℝ (fun x' => u (t₀ + x'.2) (Φ x')) x (EuclideanSpace.single k (1 : ℝ), 0))
    (fun k => ∑ m, (G x)⁻¹ k m * τ x m)

/-! ## The row identification -/

section Window

variable {I : Set ℝ} {Fl : MetricFlow.{u} I}

/-- On the window, the chart window point is the slice read. -/
theorem cchd_window_slice {N : Type*} (ψ : Fl.SpaceTime → N) (c : Fl.RegularChart) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ Icc a b) (hsT : s ∈ c.times) (z : EuclideanSpace ℝ (Fin c.dim)) :
    ψ (stChartWindowPoint c hab hsub (ch.symm z, s)) = lrstSliceRead ψ c ch s hsT z := by
  have he : stChartWindowTime c hab hsub s = ⟨s, hsT⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hs)
  simp only [stChartWindowPoint, lrstSliceRead, he]

/-- On the window, the chart window point is the space-time read. -/
theorem cchd_window_read {N : Type*} (ψ : Fl.SpaceTime → N) (dflt : N) (c : Fl.RegularChart)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ Icc a b) (z : EuclideanSpace ℝ (Fin c.dim)) :
    ψ (stChartWindowPoint c hab hsub (ch.symm z, s)) = lrstRead ψ dflt c ch (s, z) :=
  (cchd_window_slice ψ c hab hsub ch hs (interior_subset (hsub hs)) z).trans
    (congrFun (lrstRead_slice_eq ψ dflt c ch (interior_subset (hsub hs))) z).symm

end Window

omit [FiniteDimensional ℝ E] in
/-- A metric evaluated at equal points. -/
theorem cchd_inner_congr {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {p q : M} (h : p = q)
    (v w : E) :
    g.inner p v w = g.inner q v w := by
  subst h
  rfl

/-- **Child (a2-iii-1) over its three children.** See the module docstring. -/
theorem centredChartCoordHeatDrift_of_children (hchain : ChartHeatTimeChainStatement.{u} E)
    (hgram : GramTimeVectorStatement E) (hlap : MovingSliceLaplacianStatement.{u} E) :
    CentredChartCoordHeatDriftStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub
    hwin j ch hch i x hx hD hdet
  have hs : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  have hsT : x.2 ∈ c.times := interior_subset (hsub hs)
  obtain ⟨hF, -⟩ := ccps_read_setup Dg c hab hsub hwin hch i hx hD
  have hdimc : c.dim = Module.finrank ℝ E :=
    Dg.dim_eq c (ch.symm x.1, stChartWindowTime c hab hsub x.2) (Dg.domain_subset i hD)
  -- the row time is interior to the heat window
  have hTs : (h.limitRow Y hent (φ i)).T + x.2 ∈
      Ioo (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1) := by
    have hσ := hwin hs
    have h1 := h.start_add (φ i)
    change (z (φ i)).time + 1 / 2 + x.2 ∈ _
    constructor <;> linarith [hσ.1, hσ.2]
  obtain ⟨hsm, hht⟩ := centredLinearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1)) (y (φ i)) (B (φ i))
    (z (φ i)).time (p (φ i)) (h.smooth (φ i)) (fun k t ht x => h.heat (φ i) k t ht x)
  -- the moving chart is smooth at `x`
  have hΦev : (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) =ᶠ[𝓝 x]
      lrstRead (Dg.map i) (h.limitRow Y hent (φ i)).p c ch ∘
        fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1) := by
    have hev : ∀ᶠ x' : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x, x'.2 ∈ Ioo a b :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2)
    filter_upwards [hev] with x' hx'
    exact cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hx') x'.1
  have hΦsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x := by
    have hsw : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ)
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1)) x :=
      (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
    exact (hF.comp x hsw).congr_of_eventuallyEq hΦev
  -- the slice and its open set
  have hslice : lrstSliceRead (Dg.map i) c ch x.2 hsT =
      fun z => Dg.map i (stChartWindowPoint c hab hsub (ch.symm z, x.2)) :=
    funext fun z => (cchd_window_slice (Dg.map i) c hab hsub ch hs hsT z).symm
  have hreg : ((x.2, x.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (Dg.domain i) := by
    refine ⟨hsub hs, hx.1, fun h' => ?_⟩
    have he : stChartWindowTime c hab hsub x.2 = ⟨x.2, h'⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hs)
    rw [show stChartWindowPoint c hab hsub (ch.symm x.1, x.2) =
      c.toSpaceTime (ch.symm x.1, ⟨x.2, h'⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x.1, t)) he] at hD
    exact hD
  have hUo : IsOpen {z : EuclideanSpace ℝ (Fin c.dim) |
      (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} :=
    (isOpen_lrstChartRegion₀ c ch (Dg.domain_open i)).preimage
      (continuous_const.prodMk continuous_id)
  have hΨ : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (Dg.map i) c ch x.2 hsT)
      {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)} := by
    have h1 := (Dg.joint_smooth c i ch hch).comp
      ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin c.dim) => (x.2, z)).contMDiff.contMDiffOn)
      (fun z hz => hz)
    refine h1.congr fun z _ => ?_
    exact (congrFun (lrstRead_slice_eq (Dg.map i) _ c ch hsT) z).symm
  -- the time vector of the moving chart
  have hI4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun σ => lrstRead (Dg.map i) (h.limitRow Y hent (φ i)).p c ch (σ, x.1)) x.2 1 =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1) := by
    have hev : (fun σ => lrstRead (Dg.map i) (h.limitRow Y hent (φ i)).p c ch (σ, x.1)) =ᶠ[𝓝 x.2]
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) ∘
          fun σ => (x.1, σ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx.2] with σ hσ
      exact (cchd_window_read (Dg.map i) _ c hab hsub ch (Ioo_subset_Icc_self hσ) x.1).symm
    have hκ : HasFDerivAt (fun σ : ℝ => (x.1, σ))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := HasMFDerivAt.comp (f := fun σ : ℝ => (x.1, σ)) x.2
      (hΦsm.mdifferentiableAt (by simp)).hasMFDerivAt hκ.hasMFDerivAt
    rw [(hcomp.congr_of_eventuallyEq_abuse hev).mfderiv]
    rfl
  have hτ : ∀ m : Fin c.dim, ccpTime (h.limitRow Y hent) φ Dg.map c ch i x m =
      ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + x.2)).inner
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
          (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
            Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (Dg.map i) c ch x.2 hsT) x.1
          (EuclideanSpace.single m 1)) := by
    intro m
    have e1 := cchd_inner_congr
      ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + x.2))
      (cchd_window_read (Dg.map i) (h.limitRow Y hent (φ i)).p c hab hsub ch hs x.1).symm
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun σ => lrstRead (Dg.map i) (h.limitRow Y hent (φ i)).p c ch (σ, x.1)) x.2 1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
        (fun z => lrstRead (Dg.map i) (h.limitRow Y hent (φ i)).p c ch (x.2, z)) x.1
        (EuclideanSpace.single m 1))
    refine e1.trans ?_
    rw [hI4, lrstRead_slice_eq (Dg.map i) _ c ch hsT]
    rfl
  exact cchd_core hchain hgram hlap
    ((h.limitRow Y hent (φ i)).S.base.metric ((h.limitRow Y hent (φ i)).T + x.2))
    (centredPoleCoords B y (fun i => (z i).time) p (φ i) j)
    (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      Dg.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))
    (h.limitRow Y hent (φ i)).T x (lrstSliceRead (Dg.map i) c ch x.2 hsT)
    {z | (x.2, z) ∈ lrstChartRegion₀ c ch (Dg.domain i)}
    (ccpMetric (h.limitRow Y hent) φ Dg.map c ch i) (ccpTime (h.limitRow Y hent) φ Dg.map c ch i)
    hdimc hΦsm ((hsm j).contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem))
    ((hsm j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun _ => ⟨Ioo_subset_Icc_self hTs, mem_univ _⟩)
    ((hht j _ (Ioo_subset_Icc_self hTs) _).hasDerivAt (Icc_mem_nhds hTs.1 hTs.2))
    hUo hreg hΨ hslice
    (fun z a' b' => by
      simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hsT, ↓reduceDIte])
    (fun a' b' => (ccps_metric_contDiffAt Dg c hab hsub hwin hch i hx hD a' b').differentiableAt
      (by simp))
    hτ hdet

end RicciFlow.Bamler.Structure
