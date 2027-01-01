/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ImprovedGradientKato
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorDegreeOne
import RicciFlow.CheegerNaber2015.Laplacian.HigherOrderEstimate
import RicciFlow.CheegerNaber2015.Laplacian.AllPrefixScale
import RicciFlow.CheegerNaber2015.Laplacian.SplittingRank
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace

/-!
# The one-dimensional harmonic estimate

In dimension one the trace of the Hessian determines the full Hessian. The
gradient of any harmonic function has constant length on each connected
harmonic domain. These facts give vanishing variation and scalar energy.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle Integral.Measure
  Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A harmonic scalar function on a one-dimensional manifold has zero Hessian
energy at each point of the harmonic domain. -/
theorem normSq_hessTensorAt_eq_zero_of_harmonic_dim_one (hn : Module.finrank ℝ E = 1)
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) {x : M} (hx : x ∈ U)
    (hΔ : laplacian (LeviCivita g) g u x = 0) :
    normSq0S g x 2 (hessTensorAt g u x) = 0 := by
  have hbas : ∃ B : Module.Basis (Fin 1) ℝ (TangentSpace I x),
      ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    rw [← hn]
    exact exists_orthonormal_basis g x
  obtain ⟨B, hB⟩ := hbas
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn g hU hu hx B hB, Fin.sum_univ_one] at hΔ
  simp only [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB,
    Fin.sum_univ_one, hΔ, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- On a one-dimensional manifold the gradient energy of a smooth harmonic
function is locally constant. -/
theorem isLocallyConstant_normGradSqFun_of_harmonic_dim_one (hn : Module.finrank ℝ E = 1)
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0) : IsLocallyConstant (normGradSqFun g u) := by
  apply isLocallyConstant_of_mfderiv_eq_zero
    ((normGradSqFun_contMDiff g hu).mdifferentiable (by simp))
  intro x
  have hh := finrank_mul_normGradSq_gradient_energy_le_of_laplacian_eq_zero g hu (hharm x)
  simp only [hn, Nat.cast_one, one_mul, sub_self, mul_zero, zero_mul] at hh
  have he0 : normGradSqFun g (normGradSqFun g u) x = 0 :=
    le_antisymm hh (normGradSqFun_nonneg _ _ _)
  have hg0 : gradFun g (normGradSqFun g u) x = 0 := by
    by_contra hne
    exact (g.pos x _ hne).ne' he0
  ext v
  rw [← inner_gradFun g (normGradSqFun g u) x v, hg0]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (map_zero (g.inner x))

/-- A harmonic scalar gradient has a single constant length on a connected
one-dimensional open domain, with smoothness only on that domain. -/
theorem exists_gradient_length_eq_const_of_harmonic_dim_one (hn : Module.finrank ℝ E = 1)
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [PreconnectedSpace U]
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0) :
    ∃ c : ℝ, ∀ x : U, Real.sqrt (normGradSqFun g u x) = c := by
  let f : U → ℝ := fun x => u x
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := fun x =>
    contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (U.isOpen.mem_nhds x.property))
  have hh (x : U) : laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U) f x = 0 := by
    rw [laplacian_restrictOpen_of_contMDiffOn g U U.isOpen hu x x.property]
    exact hharm x x.property
  obtain ⟨c, hc⟩ := (isLocallyConstant_normGradSqFun_of_harmonic_dim_one hn
    (g.restrictOpen U) hf hh).exists_eq_const
  refine ⟨Real.sqrt c, fun x => congrArg Real.sqrt ?_⟩
  rw [← normGradSqFun_restrictOpen_of_mdifferentiableAt g U x
    ((hu.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))]
  exact congrFun hc x

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In dimensions zero and one, both higher-order masses vanish. Any positive
accuracy and any weight exponent are therefore valid. -/
theorem higherOrderSplittingEstimates_of_dimension_le_one
    (hn : Module.finrank ℝ E ≤ 1) (g : SmoothRiemannianMetric I M)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ} (h : IsComponentSplittingOnBall g u o 2 δ)
    (hk : k ≤ Module.finrank ℝ E) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasHigherOrderSplittingEstimates g u o α ε := by
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let A := riemannianBallOf g o (3 / 2)
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hAU : A ⊆ U := fun x hx =>
    (show riemannianEDistOf g o x < ENNReal.ofReal (3 / 2) from hx).trans_le
      (ENNReal.ofReal_le_ofReal (by norm_num))
  have hpos : 0 < ENNReal.ofReal ε * μ A := by
    apply ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne' (hA.measure_pos μ ⟨o, ?_⟩).ne'
    change riemannianEDistOf g o o < ENNReal.ofReal (3 / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  constructor
  · intro a
    have h1 : Module.finrank ℝ E = 1 := by have ha := a.isLt; omega
    have hz : ∀ x ∈ A, weightedHessianEnergy g (u a) α x = 0 := by
      intro x hx
      have hh := normSq_hessTensorAt_eq_zero_of_harmonic_dim_one h1 g U.isOpen
        (h.smooth a) (hAU hx) (h.harmonic a x (hAU hx))
      rw [weightedHessianEnergy, hh, ENNReal.ofReal_zero, ENNReal.zero_div]
    have he := setLIntegral_congr_fun (μ := μ) hA.measurableSet (g := fun _ => 0) hz
    exact (he.trans lintegral_zero).trans_lt hpos
  · intro ℓ
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : MeasurableSpace U := borel U
    let : BorelSpace U := ⟨rfl⟩
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
      (isPathConnected_riemannianBallOf g o (by norm_num : (0 : ℝ) < 2)).isConnected.isPreconnected
    have hq : ∃ c : ℝ, ∀ x : U, prefixDifferentialWedgeNorm g u ℓ x = c := by
      rcases ℓ with ⟨j, hj⟩
      cases j with
      | zero => exact ⟨1, fun x => differentialWedgeNorm_fin_zero _ _ _⟩
      | succ j =>
        have hj0 : j = 0 := by omega
        subst j
        have hdim : Module.finrank ℝ E = 1 := by omega
        let v : Fin 1 → M → ℝ := fun a => u (Fin.castLE (Nat.le_of_lt_succ hj) a)
        obtain ⟨c, hc⟩ := exists_gradient_length_eq_const_of_harmonic_dim_one hdim g U
          (h.smooth (Fin.castLE (Nat.le_of_lt_succ hj) 0))
          (h.harmonic (Fin.castLE (Nat.le_of_lt_succ hj) 0))
        exact ⟨c, fun x => (norm_exterior_mfderiv_degree_one_eq_gradient_length g v x).trans (hc x)⟩
    obtain ⟨c, hc⟩ := hq
    refine ⟨0, 0, inferInstance, inferInstance, inferInstance, inferInstance,
      Measure.MutuallySingular.zero_right, Measure.AbsolutelyContinuous.zero _,
      Measure.singularPart_zero _, ?_, ?_, fun _ => Measure.singularPart_zero _, ?_⟩
    · simp
    · simpa only [add_zero, Measure.coe_zero, Pi.zero_apply] using hpos
    · intro φ hφ
      have he := (isLaplacianMeasureOn_const (g.restrictOpen U) c isOpen_univ).test φ hφ
        (subset_univ _)
      simpa only [hc, VectorMeasure.integral_zero_vectorMeasure, integral_zero_measure, sub_zero]
        using! he

end DifferentialGeometry
