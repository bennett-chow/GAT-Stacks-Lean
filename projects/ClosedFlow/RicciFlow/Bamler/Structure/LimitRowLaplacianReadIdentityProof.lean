/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianChartAlgebraSplit
import RicciFlow.Bamler.Structure.LimitRowLaplacianFormulaC1Proof

/-! # (Δ-id-pt): the `Δf` read is the chart formula, over one generic child (job J540)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (Δ-id-pt) `LimitRowLaplacianReadEqFormulaStatement`
(`LimitRowLaplacianChartAlgebraSplit.lean`). It is proved here
(`limitRowLaplacianReadEqFormula_of_param`) over the generic child (Δ-param)
`LrlriParamLaplacianStatement`: the Laplacian through a parametrization `Ψ : ℝᵈ → M` with
positive definite pullback at `z` is the coordinate expression
`G^{ij}(∂_i∂_j u - Γ^l_{ij}∂_l u)` of `u = f ∘ Ψ` in the model basis (`lrlriCoordLap`).

Proof of the glue. At `q = (σ, z)`, `Ψσ = Ψ(σ, ·)`, `f = -log K(p, T; ·, T + σ) - C(σ)`:
* `f` is smooth on the row manifold (`LimitRow.potential_joint_contMDiffOn`), `Ψσ` is `C^∞` at
  `z`, so (Δ-param) gives `Δf(Ψσ z)` as the coordinate expression of `u = f ∘ Ψσ`;
* `u = -log Φ(σ, ·) - C₀`, `Φ > 0` near `q`, so `∂_l u = -ℓ_l/Φ` and
  `∂_i∂_j u = -H_{ij}/Φ + ℓ_iℓ_j/Φ²` with `ℓ, H` the joint partials of `Φ` in the directions
  `(0, e_i)` (the joint derivative restricted to the slice);
* the coefficient matrix and its `z`-derivative are those of the joint Gram read
  `lrsChartGram` (`contDiffAt_pullbackMetricCoefficients_partial`);
* the expression is then `lrlcTrace` (`lrlri_coordLap_log`).

With (Δ-alg) the proved `limitRowLaplacianFormulaC1` (J538), (KJ-Δ′)
`LimitRowLaplacianChartAlgebraStatement` and the hDevWA shared child (J)
`WeakBckwdsDevRowLocalJetBoundC3Statement'` follow over (Δ-param) alone
(`limitRowLaplacianChartAlgebra_of_param`, `weakBckwdsDevRowLocalJetBoundC3'_of_param`).

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis (coefficientGramCLM coefficientGram)
open DifferentialGeometry.Geometry (pullbackMetricCoefficients)
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Matrix Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: the coordinate expression and the child -/

section Generic

/-- **The coordinate Laplacian expression** `G^{ij}(H_{ij} - Γ^l_{ij}β_l)` with
`Γ^l_{ij} = ½ G^{lm}(∂_iG_{jm} + ∂_jG_{im} - ∂_mG_{ij})`, `dG m i j = ∂_mG_{ij}`. -/
def lrlriCoordLap {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ)
    (dG : ι → ι → ι → ℝ) (β : ι → ℝ) (H : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (Matrix.of G)⁻¹ i j *
    (H i j - ∑ l, ((1 / 2 : ℝ) * ∑ m, (Matrix.of G)⁻¹ l m *
      (dG i j m + dG j i m - dG m i j)) * β l)

/-- **The coordinate expression of `-log Φ`** is `lrlcTrace`: with `β_l = -ℓ_l/φ` and
`H'_{ij} = -(H_{ij}/φ - ℓ_iℓ_j/φ²)`. -/
theorem lrlri_coordLap_log {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ)
    (dG : ι → ι → ι → ℝ) (φ : ℝ) (ℓ : ι → ℝ) (H : ι → ι → ℝ) :
    lrlriCoordLap G dG (fun l => -(φ⁻¹ * ℓ l))
        (fun i j => -(φ⁻¹ * H i j + ℓ j * (-(φ ^ 2)⁻¹ * ℓ i))) =
      lrlcTrace G dG φ ℓ H := by
  unfold lrlriCoordLap lrlcTrace
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h : ∑ l, ((1 / 2 : ℝ) * ∑ m, (Matrix.of G)⁻¹ l m *
        (dG i j m + dG j i m - dG m i j)) * -(φ⁻¹ * ℓ l) =
      -∑ l, ((1 / 2 : ℝ) * ∑ m, (Matrix.of G)⁻¹ l m *
        (dG i j m + dG j i m - dG m i j)) * ℓ l / φ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h]
  ring

/-- **Child (Δ-param): the Laplacian through a parametrization, in coordinates.** For a
Riemannian manifold `(M, g)` of dimension `d`, a map `Ψ : ℝᵈ → M` that is `C^∞` at `z` with
positive definite pullback `b = Ψ^* g` at `z`, and a smooth `f : M → ℝ`,
`Δ_g f(Ψ z) = G^{ij}(∂_i∂_j u - Γ^l_{ij}∂_l u)(z)`, `u = f ∘ Ψ`, `G_{ij} = b(e_i, e_j)`,
`∂_mG_{ij} = Db(z)(e_m)(e_i, e_j)`, `e = chartModelBasis ℝᵈ` (`lrlriCoordLap`).

TeX: `\Delta_g f(\Psi(z)) = G^{ij}(\partial_i\partial_j u - \Gamma^l_{ij}\partial_l u)(z)`,
`\Gamma^l_{ij} = \tfrac12 G^{lm}(\partial_i G_{jm} + \partial_j G_{im} - \partial_m G_{ij})`.

*Why true (route, about 200-250 lines).* `dΨ_z` is injective (`b(z) > 0`), hence invertible
(`d = dim M`). (i) If `Ψ` is `C^∞` on a neighbourhood `U` of `z`, the inverse function theorem
(`isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv`) makes `Ψ` a local
diffeomorphism at every point of an open `W ∋ z`; then `rlapid_map_laplacian` with the proved
`rlapidEuclidOpenLaplacian` gives the formula in the standard basis `rsclE` (`rsclLap`), and the
expression `G^{ij}(H_{ij} - Γ^l_{ij}β_l)` is invariant under the constant change of basis
`rsclE ↦ chartModelBasis` (`G ↦ PᵀGP`, `H ↦ PᵀHP`, `β ↦ Pᵀβ`, `∂G` transforms in all three
slots). (ii) Mathlib's `C^∞` at a point only gives `C^k` on `k`-dependent neighbourhoods: both
sides depend only on `Ψ(z)` and the 2-jet of `Ψ` at `z` (`G(z)`, `∂G(z)`, `∂u(z)`, `∂²u(z)`),
so replace `Ψ` by `χ⁻¹ ∘ P₂`, `χ` the chart of `M` at `Ψ z` and `P₂` the quadratic Taylor
polynomial of `χ ∘ Ψ` at `z`, which is `C^∞` near `z` with the same 2-jet.

*Refute check.* `d = 1`, `M = (0, ∞)` with `g = x⁻²dx²`, `Ψ = id`, `f = x`: `G = x⁻²`,
`∂G = -2x⁻³`, `Γ = -x⁻¹`, expression `x²(0 + x⁻¹) = x`; intrinsically `t = log x`, `f = eᵗ`,
`Δf = x`. Flat `ℝⁿ`, `Ψ = id`: `Σ ∂_i∂_i u`. -/
def LrlriParamLaplacianStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → M)
    (f : M → ℝ) (z : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E →
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ z →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < pullbackMetricCoefficients g Ψ z v v) →
    laplacian (LeviCivita g) g f (Ψ z) =
      lrlriCoordLap (coefficientGram (pullbackMetricCoefficients g Ψ) z)
        (fun m i j => fderiv ℝ (pullbackMetricCoefficients g Ψ) z
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) m)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))
        (fun l => fderiv ℝ (f ∘ Ψ) z (chartModelBasis (EuclideanSpace ℝ (Fin d)) l))
        (fun i j => fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (Δ-id-pt) over (Δ-param) -/

/-- **(Δ-id-pt) over (Δ-param)**: the `Δf` read equals the chart formula
(`LimitRowLaplacianReadEqFormulaStatement`). -/
theorem limitRowLaplacianReadEqFormula_of_param
    (hP : LrlriParamLaplacianStatement.{u, uE}) :
    LimitRowLaplacianReadEqFormulaStatement.{u} E := by
  intro Y Z₀ I F ψ c c' hdim q hqt hΨ htime hpos
  have hσ : q.1 ∈ c.times := interior_subset hqt
  set g := Z₀.S.base.metric (Z₀.T + q.1)
  set Ψσ := lrstSliceRead ψ c c' q.1 hσ with hΨσdef
  set f := kernelPotential Z₀.S.base.metric Z₀.K (Z₀.T + q.1) Z₀.T Z₀.p with hfdef
  set Φ := lrphKernelRead Z₀ ψ c c' with hΦdef
  have hread : lrstRead ψ Z₀.p c c' q = Ψσ q.2 := by
    simp only [lrstRead, hσ, ↓reduceDIte, hΨσdef]
  have hΦq : Φ q = Z₀.K Z₀.p Z₀.T (Ψσ q.2) (Z₀.T + q.1) := by
    simp only [hΦdef, lrphKernelRead, hσ, ↓reduceDIte, hΨσdef]
  have hKpos : 0 < Φ q := by
    rw [hΦq]
    exact Z₀.heatKernel.positive (Z₀.T + q.1) Z₀.T htime.1.le htime.2 le_rfl Z₀.p _
  -- the kernel read is smooth at `q`
  have hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => Z₀.K Z₀.p Z₀.T s.2 s.1) (Z₀.T + q.1, lrstRead ψ Z₀.p c c' q) :=
    (Z₀.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z₀.p).contMDiffAt
      (prod_mem_nhds (Ico_mem_nhds htime.1 htime.2) univ_mem)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (Z₀.T + q'.1, lrstRead ψ Z₀.p c c' q')) q :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt.prodMk hΨ
  have hΦc : ContDiffAt ℝ ∞ Φ q := by
    refine (contMDiffAt_iff_contDiffAt.1 (hKs.comp q h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds hqt] with q' hq'
    have h1 : q'.1 ∈ c.times := interior_subset hq'
    simp only [hΦdef, lrphKernelRead, lrstRead, h1, ↓reduceDIte, Function.comp_apply]
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ q) q := (hΦc.differentiableAt (by simp)).hasFDerivAt
  have hslice : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) => Φ (q.1, z'))
      ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)))) q.2 := by
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ q) (q.1, q.2) := hΦd
    exact hΦd'.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  set C₀ : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z₀.T - (Z₀.T + q.1)))
    with hC₀
  have hcomp : f ∘ Ψσ =
      fun z' : EuclideanSpace ℝ (Fin c.dim) => -Real.log (Φ (q.1, z')) - C₀ := by
    funext z'
    simp only [Function.comp_apply, hfdef, kernelPotential, hΦdef, lrphKernelRead, hσ,
      ↓reduceDIte, hΨσdef, hC₀]
  -- `f` is smooth and `Ψσ` is smooth at `z`
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    have hfJ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun r : ℝ × Z₀.M => kernelPotential Z₀.S.base.metric Z₀.K r.1 Z₀.T Z₀.p r.2)
        (Z₀.T + q.1, x) :=
      Z₀.potential_joint_contMDiffOn.contMDiffAt
        (prod_mem_nhds (isOpen_Ioo.mem_nhds htime) univ_mem)
    exact hfJ.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hΨσ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ Ψσ q.2 := by
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
        (fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) q.2 :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have h3 := hΨ.comp q.2 h2
    have h4 : lrstRead ψ Z₀.p c c' ∘ (fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) = Ψσ :=
      lrstRead_slice_eq ψ Z₀.p c c' hσ
    rwa [h4] at h3
  -- the first derivatives of `u = f ∘ Ψσ`
  have hD1at : ∀ z' : EuclideanSpace ℝ (Fin c.dim), DifferentiableAt ℝ Φ (q.1, z') →
      0 < Φ (q.1, z') → ∀ v, fderiv ℝ (f ∘ Ψσ) z' v =
        -((Φ (q.1, z'))⁻¹ * fderiv ℝ Φ (q.1, z') ((0 : ℝ), v)) := by
    intro z' hd hp v
    have hs : HasFDerivAt (fun z'' : EuclideanSpace ℝ (Fin c.dim) => Φ (q.1, z''))
        ((fderiv ℝ Φ (q.1, z')).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)))) z' :=
      hd.hasFDerivAt.comp z' (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 z')
    have hl : HasFDerivAt (fun z'' : EuclideanSpace ℝ (Fin c.dim) => -Real.log (Φ (q.1, z'')) - C₀)
        (-((Φ (q.1, z'))⁻¹ • (fderiv ℝ Φ (q.1, z')).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) z' :=
      (hs.log hp.ne').neg.sub_const C₀
    rw [hcomp, hl.fderiv]
    simp
  have hD1 : ∀ v : EuclideanSpace ℝ (Fin c.dim),
      fderiv ℝ (f ∘ Ψσ) q.2 v = -((Φ q)⁻¹ * fderiv ℝ Φ q ((0 : ℝ), v)) :=
    hD1at q.2 hΦd.differentiableAt hKpos
  -- the second derivatives of `u`
  have hΦS : ContDiffAt ℝ ∞ (fun z' : EuclideanSpace ℝ (Fin c.dim) => Φ (q.1, z')) q.2 :=
    hΦc.comp q.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hu : ContDiffAt ℝ ∞ (f ∘ Ψσ) q.2 := by
    rw [hcomp]
    exact ((hΦS.log hKpos.ne').neg).sub contDiffAt_const
  have hdu : DifferentiableAt ℝ (fderiv ℝ (f ∘ Ψσ)) q.2 :=
    (hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hΦ2 : ContDiffAt ℝ 2 Φ q := hΦc.of_le (by simp)
  have hΦev : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ 2 Φ y := hΦ2.eventually (by simp)
  have hposev : ∀ᶠ y in 𝓝 q, 0 < Φ y := hΦc.continuousAt.eventually (lt_mem_nhds hKpos)
  have ht : Tendsto (fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) (𝓝 q.2) (𝓝 q) :=
    (continuous_const.prodMk continuous_id).tendsto' q.2 q rfl
  have hdd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) q) (q.1, q.2) :=
    ((hΦc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hinv : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) => (Φ (q.1, z'))⁻¹)
      ((-(Φ q ^ 2)⁻¹) • ((fderiv ℝ Φ q).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) q.2 :=
    (hasDerivAt_inv hKpos.ne').comp_hasFDerivAt q.2 hslice
  have hD2 : ∀ v w : EuclideanSpace ℝ (Fin c.dim),
      fderiv ℝ (fderiv ℝ (f ∘ Ψσ)) q.2 v w =
        -((Φ q)⁻¹ * iteratedFDeriv ℝ 2 Φ q ![((0 : ℝ), v), ((0 : ℝ), w)] +
          fderiv ℝ Φ q ((0 : ℝ), w) * (-(Φ q ^ 2)⁻¹ * fderiv ℝ Φ q ((0 : ℝ), v))) := by
    intro v w
    have hwev : (fun z' => fderiv ℝ (f ∘ Ψσ) z' w) =ᶠ[𝓝 q.2]
        fun z' => -((Φ (q.1, z'))⁻¹ * fderiv ℝ Φ (q.1, z') ((0 : ℝ), w)) := by
      filter_upwards [ht.eventually hΦev, ht.eventually hposev] with z' h1 h2
      exact hD1at z' (h1.differentiableAt (by simp)) h2 w
    have hk : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) =>
        fderiv ℝ Φ (q.1, z') ((0 : ℝ), w))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w)).comp
          ((fderiv ℝ (fderiv ℝ Φ) q).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) q.2 :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w)).hasFDerivAt.comp q.2
        (hdd.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2))
    have hprod : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) =>
        -((Φ (q.1, z'))⁻¹ * fderiv ℝ Φ (q.1, z') ((0 : ℝ), w)))
        (-((Φ q)⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w)).comp
            ((fderiv ℝ (fderiv ℝ Φ) q).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) +
          fderiv ℝ Φ q ((0 : ℝ), w) • ((-(Φ q ^ 2)⁻¹) • ((fderiv ℝ Φ q).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))))) q.2 :=
      (hinv.mul hk).neg
    have hA : HasFDerivAt (fun z' => fderiv ℝ (f ∘ Ψσ) z' w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (f ∘ Ψσ)) q.2)) q.2 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q.2 hdu.hasFDerivAt
    have hU := hA.unique (hprod.congr_of_eventuallyEq hwev)
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ => L v) hU
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      _root_.neg_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul] at hv
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hv
  -- the Gram read and its `z`-derivative
  have hG : lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c') q =
      coefficientGram (pullbackMetricCoefficients g Ψσ) q.2 := by
    change coefficientGram (pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + q.1))
      (fun z => lrstRead ψ Z₀.p c c' (q.1, z))) q.2 = _
    rw [lrstRead_slice_eq _ _ c c' hσ]
  have hPc := contDiffAt_pullbackMetricCoefficients_partial Z₀.isSolutionOn.smoothMetric
    isOpen_Ioo Z₀.regularSlab Z₀.T hΨ htime
  have hPd := (hPc.differentiableAt (by simp)).hasFDerivAt
  have hGd : HasFDerivAt (lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c'))
      ((coefficientGramCLM (EuclideanSpace ℝ (Fin c.dim))).comp
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + p.1))
            (fun z => lrstRead ψ Z₀.p c c' (p.1, z)) p.2) q)) q :=
    (coefficientGramCLM (EuclideanSpace ℝ (Fin c.dim))).hasFDerivAt.comp q hPd
  have hPs : HasFDerivAt (pullbackMetricCoefficients g Ψσ)
      ((fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + p.1))
            (fun z => lrstRead ψ Z₀.p c c' (p.1, z)) p.2) q).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)))) q.2 := by
    have hPd' : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + p.1))
          (fun z => lrstRead ψ Z₀.p c c' (p.1, z)) p.2)
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + p.1))
            (fun z => lrstRead ψ Z₀.p c c' (p.1, z)) p.2) q) (q.1, q.2) := hPd
    have h := hPd'.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    have heq : ((fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + p.1))
          (fun z => lrstRead ψ Z₀.p c c' (p.1, z)) p.2) ∘
        fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) =
        pullbackMetricCoefficients g Ψσ := by
      funext z'
      change pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + q.1))
        (fun z => lrstRead ψ Z₀.p c c' (q.1, z)) z' = _
      rw [lrstRead_slice_eq ψ Z₀.p c c' hσ]
    rwa [heq] at h
  have hdG : ∀ (v : EuclideanSpace ℝ (Fin c.dim))
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))),
      fderiv ℝ (lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c')) q ((0 : ℝ), v) i j =
        fderiv ℝ (pullbackMetricCoefficients g Ψσ) q.2 v
          (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j) := by
    intro v i j
    rw [hGd.fderiv, hPs.fderiv]
    rfl
  -- assemble
  have hlhs : lrgsAtomRead Z₀ (sliceJetLaplacianAtom Y Z₀) ψ c c' q =
      laplacian (LeviCivita g) g f (Ψσ q.2) := by
    change sliceLaplacian Z₀.S.base.metric (Z₀.T + q.1) f (lrstRead ψ Z₀.p c c' q) = _
    rw [hread]
    rfl
  refine (hlhs.trans (hP g Ψσ f q.2 hdim hΨσ hf hpos)).trans ?_
  simp only [hD1, hD2, ← hdG, ← hG]
  exact lrlri_coordLap_log _ _ _ _ _

/-! ## (KJ-Δ′) and hDevWA (J) over (Δ-param) -/

/-- **(KJ-Δ′) over (Δ-param)**: (Δ-id-pt) is `limitRowLaplacianReadEqFormula_of_param` and
(Δ-alg) is the proved `limitRowLaplacianFormulaC1` (J538). -/
theorem limitRowLaplacianChartAlgebra_of_param (hP : LrlriParamLaplacianStatement.{u, uE}) :
    LimitRowLaplacianChartAlgebraStatement.{u} E :=
  limitRowLaplacianChartAlgebra_of_children (limitRowLaplacianReadEqFormula_of_param hP)
    limitRowLaplacianFormulaC1

/-- **hDevWA (J) over (Δ-param)**: (KJ-g′) is the proved `limitRowGradSqChartAlgebra`, (Δ-alg)
the proved `limitRowLaplacianFormulaC1`. -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_param (hP : LrlriParamLaplacianStatement.{u, uE}) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_laplacianChildren
    (limitRowLaplacianReadEqFormula_of_param hP) limitRowLaplacianFormulaC1

end RicciFlow.Bamler.Structure
