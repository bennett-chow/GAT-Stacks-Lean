/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartKernelFloorProof
import RicciFlow.Bamler.Structure.CentredChartPoleMassProof
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoRows
import RicciFlow.Analysis.Heat.Evolving.TerminalPotentialCurveBound
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelDiagonal
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedEntropy
import RicciFlow.Geometry.Flow.RicciFlow.ScalarTraceEstimate
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # The local Harnack bound for the kernel column on the flat window, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121). `centredChartKernelHarnack` proves `CentredChartKernelHarnackStatement`
(`CentredChartKernelFloorProof.lean`) outright. Instead of Moser's Harnack inequality in its
Dirichlet comparison form, the proof uses Perelman's differential Harnack inequality for the
actual kernel (Perelman 2002, §9; Bamler I, arXiv:2008.07093v3), already formalized as
`terminalPotential_curve_bound` and `terminalDensity_diagonal_lower`, and the unit mass.

* **Pointwise floor** (`kernel_chart_lower_of_row`). With `|R| ≤ 2` and `χ^* g ≤ 2 δ` on
  `B̄(0, ρ)` for times in `[T - 1/8, T]`, the diagonal bound at the pole for `τ₀ = η/2` and
  Perelman's curve comparison along the smooth chart curve `u ↦ χ(sin²(a (u - τ₀)) x)` from
  `(χ 0, τ₀)` to `(χ x, τ₁)`, `τ₁ = -σ ∈ [η, 1/8]`, give `f(τ₁, χ x) ≤ 3 + 2 (π/η)² ρ²`,
  hence `K(χ 0, T; χ x, T + σ) ≥ c₀(η, ρ) > 0`.
* **Reverse chart area inequality** (`lintegral_le_image_of_le_pullback`). If `χ` is injective
  and `λ δ ≤ χ^* g` on `B`, then `λ² ∫_B φ ∘ χ dz ≤ ∫_{χ(B)} φ dvol_g`.
* **Assembly.** The flat window gives the curvature and metric bounds eventually; the unit mass
  of `K(pᵢ, Tᵢ; ·, Tᵢ - θ)` and the reverse area inequality with `λ = 1/2` give
  `∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz ≤ 4`, so `c = c₀ / 4` works.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer, limit-flow or `hBoot` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The reverse chart area inequality -/

section Area

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Reverse chart area inequality.** If the `C¹` map `χ` is injective on a measurable set
`B ⊆ ℝ⁴` inside its open domain and `λ δ ≤ χ^* g` on `B`, then
`λ² ∫_B φ ∘ χ dz ≤ ∫_{χ(B)} φ dvol_g` for every measurable `φ ≥ 0`. -/
theorem lintegral_le_image_of_le_pullback (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {χ : E4 → M} {U B : Set E4} (hU : IsOpen U)
    (hB : MeasurableSet B) (hBU : B ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) 1 χ U)
    (hinj : InjOn χ B) {lam : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ z ∈ B, ∀ v : E4, lam * ‖v‖ ^ 2 ≤ g.inner (χ z)
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v))
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (lam ^ 2) * ∫⁻ z in B, φ (χ z) ≤
      ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b : OrthonormalBasis (Fin 4) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  set e : E ≃ₗᵢ[ℝ] E4 := b.repr
  set e' : E ≃L[ℝ] E4 := e.toContinuousLinearEquiv
  set B' : Set E := e' ⁻¹' B with hB'def
  have hU' : IsOpen (e' ⁻¹' U) := hU.preimage e'.continuous
  have hB' : MeasurableSet B' := hB.preimage e'.continuous.measurable
  have hBU' : B' ⊆ e' ⁻¹' U := preimage_mono hBU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ ∘ e') (e' ⁻¹' U) :=
    hχ.comp e'.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
  have himg : (χ ∘ e') '' B' = χ '' B := by
    rw [image_comp, hB'def, e'.surjective.image_preimage]
  have hinj' : InjOn (χ ∘ e') B' := hinj.comp e'.injective.injOn (fun x hx => hx)
  have h1 := lintegral_image_eq_lintegral_paramDensity_mul (I := 𝓘(ℝ, E)) g hU' hB' hBU' hF
    hinj' φ hφ.aemeasurable
  rw [himg] at h1
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E)).det :=
    ⟨_, rfl⟩
  have hpd : ∀ x ∈ B', lam ^ 2 * D ≤ paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x := by
    intro x hx
    have hd := rpow_mul_sqrt_det_le_paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u)
      (fun v => by rw [innerₗ_apply_apply]; exact real_inner_self_nonneg) hlam (fun v => by
        have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ ∘ e') x v =
            mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ (e' x) (e' v) :=
          RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv χ id e' x v
        have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
          rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
          exact (congrArg (· ^ 2) (e.norm_map v)).symm
        rw [hd, hnorm]
        exact hlow (e' x) hx (e' v))
    have hexp : (Module.finrank ℝ E : ℝ) / 2 = 2 := by rw [hdim]; norm_num
    rw [hexp, Real.rpow_two, ← hD] at hd
    exact hd
  have hvol : (volume : Measure E) = ENNReal.ofReal D • modelHaar (E := E) := by
    have h := addHaar_withDensity_sqrt_det_gramMatrix_eq_volume (chartModelBasis E)
    have hm : LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E) =
        Matrix.of fun i j => inner ℝ (chartModelBasis E i) (chartModelBasis E j) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, Matrix.of_apply]
    rw [hD, hm, ← h, modelHaar, withDensity_const]
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hmp : MeasurePreserving e (volume : Measure E) (volume : Measure E4) :=
    e.measurePreserving
  calc ENNReal.ofReal (lam ^ 2) * ∫⁻ z in B, φ (χ z)
      = ENNReal.ofReal (lam ^ 2) * ∫⁻ x in B', φ (χ (e x)) ∂(volume : Measure E) := by
        congr 1
        exact (hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun z => φ (χ z)) B).symm
    _ = ∫⁻ x in B', ENNReal.ofReal (lam ^ 2) * (ENNReal.ofReal D * φ (χ (e x)))
          ∂modelHaar (E := E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvol, Measure.restrict_smul,
          lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x in B', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x) *
          φ ((χ ∘ e') x) ∂modelHaar (E := E) := by
        refine setLIntegral_mono' hB' fun x hx => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpd x hx)) (by positivity)
    _ = ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := h1.symm

end Area

/-! ## A smooth chart curve -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A smooth chart curve from `χ 0` to `χ x`.** The curve `u ↦ χ(sin²(a (u - τ₀)) x)`,
`a = π / (2 (τ₁ - τ₀))`, is smooth on `ℝ`, stays in `χ(B̄(0, R))`, joins `χ 0` at `τ₀` to `χ x`
at `τ₁`, and has velocity `dχ(c x)` with `|c| ≤ a`. -/
theorem exists_chart_sinSq_curve {χ : E4 → M} {U : Set E4} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) {R : ℝ} (hRU : closedBall (0 : E4) R ⊆ U)
    {x : E4} (hx : x ∈ closedBall (0 : E4) R) {τ₀ τ₁ : ℝ} (h01 : τ₀ < τ₁) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧ γ τ₀ = χ 0 ∧ γ τ₁ = χ x ∧
      ∀ u, ∃ z ∈ closedBall (0 : E4) R, ∃ c : ℝ, |c| ≤ Real.pi / (2 * (τ₁ - τ₀)) ∧
        γ u = χ z ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u 1 = mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z (c • x) := by
  set a : ℝ := Real.pi / (2 * (τ₁ - τ₀)) with ha
  have hgap : 0 < τ₁ - τ₀ := sub_pos.mpr h01
  have ha0 : 0 ≤ a := by have := Real.pi_pos; positivity
  let f : ℝ → ℝ := fun u => a * (u - τ₀)
  let ψ : ℝ → ℝ := fun u => Real.sin (f u) * Real.sin (f u)
  let ψ' : ℝ → ℝ := fun u => Real.cos (f u) * a * Real.sin (f u) +
    Real.sin (f u) * (Real.cos (f u) * a)
  have hf : ∀ u, HasDerivAt f a u := by
    intro u
    have h := ((hasDerivAt_id' u).sub_const τ₀).const_mul a
    rw [mul_one] at h
    exact h
  have hψd : ∀ u, HasDerivAt ψ (ψ' u) u := fun u => (hf u).sin.mul (hf u).sin
  have habs : ∀ u, |ψ' u| ≤ a := by
    intro u
    have hsc := Real.sin_sq_add_cos_sq (f u)
    have k1 : a - ψ' u = a * (Real.sin (f u) - Real.cos (f u)) ^ 2 := by
      simp only [ψ']
      linear_combination (-a) * hsc
    have k2 : ψ' u + a = a * (Real.sin (f u) + Real.cos (f u)) ^ 2 := by
      simp only [ψ']
      linear_combination (-a) * hsc
    have p1 := mul_nonneg ha0 (sq_nonneg (Real.sin (f u) - Real.cos (f u)))
    have p2 := mul_nonneg ha0 (sq_nonneg (Real.sin (f u) + Real.cos (f u)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let γ0 : ℝ → E4 := fun u => ψ u • x
  have hγ0d : ∀ u, HasDerivAt γ0 (ψ' u • x) u := fun u => (hψd u).smul_const x
  have hψc : ContDiff ℝ ∞ ψ := by
    have hfc : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact (Real.contDiff_sin.comp hfc).mul (Real.contDiff_sin.comp hfc)
  have hγ0c : ContDiff ℝ ∞ γ0 := hψc.smul contDiff_const
  have hγ0R : ∀ u, γ0 u ∈ closedBall (0 : E4) R := by
    intro u
    have hs1 : ψ u ≤ 1 := by
      have := Real.sin_sq_le_one (f u)
      simp only [ψ]
      nlinarith
    have hs0 : 0 ≤ ψ u := mul_self_nonneg _
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg x) hs1).trans (mem_closedBall_zero_iff.mp hx)
  have hγ0U : ∀ u, γ0 u ∈ U := fun u => hRU (hγ0R u)
  have hχat : ∀ u, ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ (γ0 u) := fun u =>
    (hχ (γ0 u) (hγ0U u)).contMDiffAt (hU.mem_nhds (hγ0U u))
  have hγc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (χ ∘ γ0) := fun u =>
    (hχat u).comp u (hγ0c.contMDiff u)
  refine ⟨χ ∘ γ0, hγc, ?_, ?_, fun u => ⟨γ0 u, hγ0R u, ψ' u, habs u, rfl, ?_⟩⟩
  · simp [γ0, ψ, f]
  · have h2 : f τ₁ = Real.pi / 2 := by
      simp only [f, ha]
      field_simp
    simp [γ0, ψ, h2]
  · have hχd : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E) χ (γ0 u) :=
      (hχat u).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) γ0 u :=
      (hγ0d u).differentiableAt.mdifferentiableAt
    have hη1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) γ0 u 1 = ψ' u • x := by
      rw [mfderiv_eq_fderiv]
      exact (show ψ' u • x = fderiv ℝ γ0 u 1 by rw [(hγ0d u).hasFDerivAt.fderiv]; simp).symm
    rw [mfderiv_comp u hχd hγd, ContinuousLinearMap.comp_apply, hη1]

end Curve

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The pointwise floor on one row -/

/-- The floor `c₀(η, ρ) = e^{-(3 + 2 (π/η)² ρ²)} / 10`. -/
def kernelHarnackRowConstant (η ρ : ℝ) : ℝ :=
  Real.exp (-(3 + 2 * (Real.pi / η) ^ 2 * ρ ^ 2)) / 10

theorem kernelHarnackRowConstant_pos (η ρ : ℝ) : 0 < kernelHarnackRowConstant η ρ := by
  unfold kernelHarnackRowConstant
  positivity

/-- **Pointwise kernel floor on one row** (Perelman's Harnack inequality along a chart curve).
With the rows regular on `[T - 1, T + 1]`, `R ≤ 2` and `χ^* g ≤ 2 δ` on `B̄(0, ρ)` for times
in `[T - 1/8, T]`, the kernel based at `(χ 0, T)` is at least `c₀(η, ρ)` at `(χ x, T + σ)`
for `σ ∈ [-1/8, -η]` and `|x| ≤ ρ`. -/
theorem kernel_chart_lower_of_row (hdim : Module.finrank ℝ E = 4)
    (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 1) (T + 1) ⊆ X.domain.regular) (hks : X.kernelStart ≤ T - 1)
    (htime : T + 1 ≤ X.time) {U : Set E4} {χ : E4 → X.data.M} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hρU : closedBall (0 : E4) ρ ⊆ U)
    (hscal : ∀ s ∈ Icc (T - 1 / 8) T, ∀ z ∈ closedBall (0 : E4) ρ,
      X.data.S.scalar s (χ z) ≤ 2)
    (hup : ∀ s ∈ Icc (T - 1 / 8) T, ∀ z ∈ closedBall (0 : E4) ρ, ∀ v : E4,
      (X.data.S.base.metric s).inner (χ z) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v)
        (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v) ≤ 2 * ‖v‖ ^ 2)
    {σ : ℝ} (hσ : σ ∈ Icc (-1 / 8 : ℝ) (-η)) {x : E4} (hx : x ∈ closedBall (0 : E4) ρ) :
    kernelHarnackRowConstant η ρ ≤ X.kernel (χ 0) T (χ x) (T + σ) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hS : IsSolutionOn X.data.S := X.data.isSolution
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (T - 1 / 2) (T + 1) X.kernel :=
    X.isKernel.restrict_of_collar hgT hks (by linarith) (by linarith) htime
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ X.domain.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hflow : Ioo (T - 1 / 2) (T + 1) ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg2
  have hEnt := hK.weightedTerminalEntropyLaw hg
  have hdiag := hK.diagonalBoundaryLaw hg
  have hT : T ∈ Ioc (T - 1 / 2) (T + 1) := ⟨by linarith, by linarith⟩
  set τ₁ : ℝ := -σ with hτ₁
  set τ₀ : ℝ := η / 2 with hτ₀
  have hτ₁η : η ≤ τ₁ := by linarith [hσ.2]
  have hτ₁8 : τ₁ ≤ 1 / 8 := by linarith [hσ.1]
  have hτ₀0 : 0 < τ₀ := by positivity
  have hτ01 : τ₀ < τ₁ := by linarith
  have hτ₁0 : 0 < τ₁ := by linarith
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := exists_chart_sinSq_curve hU hχ hρU hx hτ01
  set A : ℝ := 2 + 2 * (Real.pi / η) ^ 2 * ρ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ s ∈ Icc τ₀ τ₁, X.data.S.scalar (T - s) (γ s) +
      (X.data.S.base.metric (T - s)).inner (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s 1) ≤ A := by
    intro s hs
    obtain ⟨z, hz, c, hc, hγz, hγd'⟩ := hγd s
    have hsw : T - s ∈ Icc (T - 1 / 8) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hγd', hγz]
    have h1 := hscal (T - s) hsw z hz
    have h2 := hup (T - s) hsw z hz (c • x)
    have hc' : |c| ≤ Real.pi / η :=
      hc.trans (div_le_div_of_nonneg_left Real.pi_pos.le hη (by linarith))
    have h3 : c ^ 2 ≤ (Real.pi / η) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg c) hc' 2
    have h4 : ‖x‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
    have hcx : ‖c • x‖ ^ 2 ≤ (Real.pi / η) ^ 2 * ρ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    rw [hA]
    linarith
  have hc := terminalPotential_curve_bound X.data.S hS hflow hg hK hEnt hT hτ₀0 hτ01.le
    (by linarith) (χ 0) γ hγ hA0 hbound
  rw [hγ0, hγ1] at hc
  have hdg := (terminalDensity_diagonal_lower X.data.S hS hflow hg hK hEnt hdiag hT
    (τ := τ₀) ⟨hτ₀0, by linarith⟩ (χ 0) 2
    (fun r hr => hscal (T - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ 0
      (mem_closedBall_self hρ))).1
  set n := Module.finrank ℝ E with hndef
  set F0 := terminalPotential n X.kernel (χ 0) T τ₀ (χ 0) with hF0
  set F1 := terminalPotential n X.kernel (χ 0) T τ₁ (χ x) with hF1
  have hsq : Real.sqrt τ₀ ≤ Real.sqrt τ₁ := Real.sqrt_le_sqrt hτ01.le
  have hs1 : 0 < Real.sqrt τ₁ := Real.sqrt_pos.mpr hτ₁0
  have k1 : Real.sqrt τ₀ * F0 ≤ Real.sqrt τ₁ * 1 := by
    calc Real.sqrt τ₀ * F0 ≤ Real.sqrt τ₀ * (2 * τ₀ / 3) :=
          mul_le_mul_of_nonneg_left hdg (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt τ₁ * (2 * τ₀ / 3) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ Real.sqrt τ₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hs1.le
  have k2 : A / 2 * Real.sqrt τ₁ * (τ₁ - τ₀) ≤ Real.sqrt τ₁ * A := by
    have : A * ((τ₁ - τ₀) / 2) ≤ A := mul_le_of_le_one_right hA0 (by linarith)
    calc A / 2 * Real.sqrt τ₁ * (τ₁ - τ₀) = Real.sqrt τ₁ * (A * ((τ₁ - τ₀) / 2)) := by ring
      _ ≤ Real.sqrt τ₁ * A := mul_le_mul_of_nonneg_left this hs1.le
  have k3 : Real.sqrt τ₁ * F1 ≤ Real.sqrt τ₁ * (1 + A) := by linarith
  have hF : F1 ≤ 1 + A := le_of_mul_le_mul_left k3 hs1
  have hKeq : X.kernel (χ 0) T (χ x) (T + σ) = terminalDensity X.kernel (χ 0) T τ₁ (χ x) := by
    rw [show T + σ = T - τ₁ by rw [hτ₁]; ring]
    rfl
  have he := congrFun (density_potential n (terminalDensity X.kernel (χ 0) T τ₁) hτ₁0
    (fun z => terminalDensity_pos hK hT.2 ⟨hτ₁0, by linarith⟩ (χ 0) z)) (χ x)
  change perelmanDensityPrefactor n τ₁ * Real.exp (-F1) =
    terminalDensity X.kernel (χ 0) T τ₁ (χ x) at he
  rw [hKeq, ← he]
  have hpref : 1 / 10 ≤ perelmanDensityPrefactor n τ₁ := by
    have hpi := Real.pi_pos
    have hb : 0 < 4 * Real.pi * τ₁ := by positivity
    have hp : perelmanDensityPrefactor n τ₁ = ((4 * Real.pi * τ₁) ^ 2)⁻¹ := by
      unfold perelmanDensityPrefactor
      rw [hdim, show -((4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num]
      change (4 * Real.pi * τ₁) ^ (-((2 : ℕ) : ℝ)) = _
      rw [Real.rpow_neg hb.le, Real.rpow_natCast]
    rw [hp]
    have hpt : Real.pi * τ₁ ≤ 4 * (1 / 8) :=
      mul_le_mul Real.pi_le_four hτ₁8 hτ₁0.le (by norm_num)
    have h2 : 4 * Real.pi * τ₁ ≤ 2 := by linarith
    have hle : (4 * Real.pi * τ₁) ^ 2 ≤ 10 := by
      nlinarith [pow_le_pow_left₀ hb.le h2 2]
    rw [one_div]
    exact inv_anti₀ (by positivity) hle
  have hexp : Real.exp (-(3 + 2 * (Real.pi / η) ^ 2 * ρ ^ 2)) ≤ Real.exp (-F1) :=
    Real.exp_le_exp.mpr (by rw [hA] at hF; linarith)
  have hcs : kernelHarnackRowConstant η ρ =
      1 / 10 * Real.exp (-(3 + 2 * (Real.pi / η) ^ 2 * ρ ^ 2)) := by
    unfold kernelHarnackRowConstant
    ring
  rw [hcs]
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (prefactor_pos n hτ₁0).le

/-! ## The assembly -/

/-- **The local Harnack bound for the kernel column on the flat window**, proved. -/
theorem centredChartKernelHarnack : CentredChartKernelHarnackStatement.{u} E := by
  intro hdim X T p hreg hks htime U χ hch hflat η R θ hθ hθη
  have hη : 0 < η := hθ.trans hθη
  by_cases hη8 : η ≤ 1 / 8
  swap
  · refine ⟨1, one_pos, Eventually.of_forall fun i σ hσ x _ => ?_⟩
    exfalso
    linarith [hσ.1, hσ.2, not_le.mp hη8]
  set ρ : ℝ := max R 1 with hρdef
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ0 : 0 ≤ ρ := by linarith
  have hc0 := kernelHarnackRowConstant_pos η ρ
  refine ⟨kernelHarnackRowConstant η ρ / 4, by positivity, ?_⟩
  have hgeo := centredFlatWindowLocalGeometry' hdim X T p U χ hreg hch hflat ρ
  have hsl := hflat.uniform_slice hreg hch (by norm_num) (by norm_num)
    (isCompact_closedBall (0 : E4) ρ) 0 (by norm_num : (0 : ℝ) < 1 / 5)
  filter_upwards [hgeo, hsl] with i hgi hsi σ hσ x hx
  obtain ⟨hKU, hsl⟩ := hsi
  have hp0 : χ i 0 = p i := (hch.1 i).2.2
  have hC0' : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : E4) ρ,
      ∀ u : E4, ‖u‖ ≤ 1 →
        |pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z u u - ‖u‖ ^ 2| ≤
          1 / 5 := by
    intro s hs z hz u hu
    have h := hsl s hs z hz u u hu hu
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, real_inner_self_eq_norm_sq] at h
    rw [pullbackMetricCoefficients_apply]
    exact h
  have hlow : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : E4) ρ,
      ∀ v : E4, 1 / 2 * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z v v := by
    intro s hs z hz v
    refine le_bilin_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' s hs z hz u hu.le)).1
    rw [hu] at h
    linarith
  have hupw : ∀ s ∈ Icc (T i + -1 / 8) (T i + 1 / 8), ∀ z ∈ closedBall (0 : E4) ρ,
      ∀ v : E4, pullbackMetricCoefficients ((X i).data.S.base.metric s) (χ i) z v v ≤
        6 / 5 * ‖v‖ ^ 2 := by
    intro s hs z hz v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' s hs z hz u hu)).2
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  -- curvature and metric bounds on `[Tᵢ - 1/8, Tᵢ]`
  have hscal : ∀ s ∈ Icc (T i - 1 / 8) (T i), ∀ z ∈ closedBall (0 : E4) ρ,
      (X i).data.S.scalar s (χ i z) ≤ 2 := by
    intro s hs z hz
    have hR := (hgi z hz).2 (T i) ⟨by linarith, by linarith⟩ s ⟨hs.1, by linarith [hs.2]⟩
      (χ i z) (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    have htr := scalar_sq_div_finrank_le_ricciNormSq (X i).data.S s (χ i z)
    simp only [SolutionOn.ricci, SolutionOn.ricciAt, SolutionFamily.ricci_apply,
      SolutionOn.family_metric] at htr hR
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hdim, h4] at htr
    set N := normSq0S ((X i).data.S.base.metric s) (χ i z) 2
      ((X i).data.S.base.ricciAt s (χ i z)) with hN
    have hN1 : N ≤ 1 := by
      by_cases hN0 : 0 ≤ N
      · have := Real.sq_sqrt hN0
        nlinarith [Real.sqrt_nonneg N]
      · linarith
    have hsq : (X i).data.S.scalar s (χ i z) ^ 2 ≤ 4 := by
      linarith
    nlinarith [sq_nonneg ((X i).data.S.scalar s (χ i z) - 2)]
  have hup : ∀ s ∈ Icc (T i - 1 / 8) (T i), ∀ z ∈ closedBall (0 : E4) ρ, ∀ v : E4,
      ((X i).data.S.base.metric s).inner (χ i z) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) (χ i) z v)
        (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) (χ i) z v) ≤ 2 * ‖v‖ ^ 2 := by
    intro s hs z hz v
    rw [← pullbackMetricCoefficients_apply]
    have := hupw s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z hz v
    nlinarith [sq_nonneg ‖v‖]
  -- the pointwise floor
  have hlower := kernel_chart_lower_of_row hdim (X i) (hreg i) (hks i) (htime i)
    (hch.1 i).1 (hch.2.2 i).1 hρ0 hη hKU hscal hup hσ
    (closedBall_subset_closedBall (le_max_left R 1) hx)
  rw [hp0] at hlower
  -- the chart mass at time `Tᵢ - θ`
  set s : ℝ := T i - θ with hsdef
  have hθ8 : θ < 1 / 8 := by linarith
  have hs : s ∈ Icc (T i + -1 / 8) (T i + 1 / 8) := ⟨by linarith, by linarith⟩
  have hsT : s < T i := by linarith
  have hks' : (X i).kernelStart ≤ s := by linarith [hks i]
  have htT : T i ≤ (X i).time := by linarith [htime i]
  have h1ρ : closedBall (0 : E4) 1 ⊆ closedBall (0 : E4) ρ := closedBall_subset_closedBall hρ1
  have hKc : Continuous fun y => (X i).kernel (p i) (T i) y s :=
    ((X i).isKernel.smooth.contMDiff_spatial hks' hsT htT).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKpos : ∀ y, 0 < (X i).kernel (p i) (T i) y s :=
    fun y => (X i).isKernel.positive s (T i) hks' hsT htT (p i) y
  have hχc : ContinuousOn (χ i) (closedBall (0 : E4) 1) :=
    (hch.2.2 i).1.continuousOn.mono (h1ρ.trans hKU)
  have hint : IntegrableOn (fun z => (X i).kernel (p i) (T i) (χ i z) s) (ball (0 : E4) 1) :=
    ((hKc.comp_continuousOn hχc).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have : IsFiniteMeasure (sliceVolume (X i).data.S.base.metric s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hintM : Integrable (fun y => (X i).kernel (p i) (T i) y s)
      (sliceVolume (X i).data.S.base.metric s) :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass := (X i).isKernel.mass s (T i) hks' hsT htT (p i)
  have hball : ball (0 : E4) 1 ⊆ U i := ball_subset_closedBall.trans (h1ρ.trans hKU)
  have hrev := lintegral_le_image_of_le_pullback hdim ((X i).data.S.base.metric s)
    (hch.1 i).1 measurableSet_ball hball ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
    ((hch.2.2 i).2.1.mono hball) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun z hz v => by
      rw [← pullbackMetricCoefficients_apply]
      exact hlow s hs z (h1ρ (ball_subset_closedBall hz)) v)
    (φ := fun y => ENNReal.ofReal ((X i).kernel (p i) (T i) y s))
    hKc.measurable.ennreal_ofReal
  have htot : ∫⁻ y in χ i '' ball (0 : E4) 1, ENNReal.ofReal ((X i).kernel (p i) (T i) y s)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M ((X i).data.S.base.metric s) ≤
      ENNReal.ofReal 1 := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    rw [← hmass]
    exact (ofReal_integral_eq_lintegral_ofReal hintM
      (ae_of_all _ fun y => (hKpos y).le)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => (hKpos (χ i z)).le), ← ENNReal.ofReal_mul (by norm_num)] at hrev
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hrev.trans htot)
  have hM : ∫ z in ball (0 : E4) 1, (X i).kernel (p i) (T i) (χ i z) s ≤ 4 := by
    nlinarith
  calc kernelHarnackRowConstant η ρ / 4 *
        ∫ z in ball (0 : E4) 1, (X i).kernel (p i) (T i) (χ i z) s
      ≤ kernelHarnackRowConstant η ρ / 4 * 4 :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ = kernelHarnackRowConstant η ρ := by ring
    _ ≤ _ := hlower

end RicciFlow.Bamler.Structure
