/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricH1
import HarmonicMaps.Analysis.Sobolev.WeakEnergy

import HarmonicMaps.Analysis.Integration.ParametricL2Bounds
import HarmonicMaps.Analysis.FiniteDimensional.MetricPairingFrameBounds

/-! # H1 transport on a uniformly controlled parametrization source

A lower Jacobian bound and an upper metric differential bound upgrade the
local weak-coordinate identities to H1 on the entire coordinate source.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The retained coordinate directional gradient is L2 on the full chart
source when its Jacobian and metric differential have uniform bounds. -/
theorem HasWeakRiemannianGradLp.memLp_two_parametric_gradient_of_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (b : OrthonormalBasis ι ℝ E) {c β : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ b z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : E), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, E) I Ψ z w) (mfderiv 𝓘(ℝ, E) I Ψ z w)) ≤ β * ‖w‖)
    (w : E) :
    MemLp (fun z => g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w))
      2 (volume.restrict Ψ.source) := by
  borelize E
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hn := memLp_two_comp_parametrization_of_density_lower_bound g Ψ₁ b
    Ψ.open_source.measurableSet Subset.rfl hc hJ hGn
  have hm := (hG.locallyIntegrableOn_parametric_gradient
    (hGn.locallyIntegrable (by norm_num)) Ψ w).aestronglyMeasurable
  apply (hn.const_mul (β * ‖w‖)).mono' hm
  exact ae_restrict_of_forall_mem Ψ.open_source.measurableSet fun z hz => by
    rw [Real.norm_eq_abs]
    calc |g.inner (Ψ z) (G (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w)|
        ≤ Real.sqrt (g.inner (Ψ z) (G (Ψ z)) (G (Ψ z))) *
            Real.sqrt (g.inner (Ψ z) (mfderiv 𝓘(ℝ, E) I Ψ z w)
              (mfderiv 𝓘(ℝ, E) I Ψ z w)) :=
          SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g (Ψ z) _ _
      _ ≤ Real.sqrt (g.inner (Ψ z) (G (Ψ z)) (G (Ψ z))) * (β * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hA z hz w) (Real.sqrt_nonneg _)
      _ = (β * ‖w‖) * Real.sqrt (g.inner (Ψ z) (G (Ψ z)) (G (Ψ z))) := mul_comm _ _

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original intrinsic weak-gradient data give an actual H1 witness on
the entire source of a uniformly controlled smooth parametrization. -/
def HasWeakRiemannianGradLp.parametricMemH1WitnessOfBounds
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖) :
    DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z)) Ψ.source := by
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  refine { memLp := ?_
           weakGrad := fun z => WithLp.toLp 2 (fun i =>
             g.inner (Ψ z) (G (Ψ z))
               (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z (EuclideanSpace.single i 1)))
           weakGrad_component_memLp := ?_
           isWeakGrad := ?_ }
  · exact memLp_two_comp_parametrization_of_density_lower_bound g
      (Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)) (EuclideanSpace.basisFun (Fin d) ℝ)
      Ψ.open_source.measurableSet Subset.rfl hc hJ hu
  · intro i
    exact hG.memLp_two_parametric_gradient_of_bounds hGn Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) hc hJ hA (EuclideanSpace.single i 1)
  · intro i
    exact hG.hasWeakPartialDeriv_parametric (hu.locallyIntegrable (by norm_num))
      (hGn.locallyIntegrable (by norm_num)) Ψ i

/-- The full-source H1 witness retains the original gradient and the actual
parametrization differential, pointwise and componentwise. -/
theorem HasWeakRiemannianGradLp.parametricMemH1WitnessOfBounds_weakGrad
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hG.parametricMemH1WitnessOfBounds hu hGn Ψ hc hJ hA).weakGrad z i =
      g.inner (Ψ z) (G (Ψ z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z (EuclideanSpace.single i 1)) := rfl

/-- The full coordinate weak-gradient norm has the sharp differential factor,
without summing an individual directional bound over the source dimension. -/
theorem HasWeakRiemannianGradLp.parametricMemH1WitnessOfBounds_norm_sq_le
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ψ.source) :
    ‖(hG.parametricMemH1WitnessOfBounds hu hGn Ψ hc hJ hA).weakGrad z‖ ^ 2 ≤
      β ^ 2 * g.inner (Ψ z) (G (Ψ z)) (G (Ψ z)) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, parametricMemH1WitnessOfBounds_weakGrad]
  convert g.sum_sq_pairing_le_of_norm_bound (Ψ z) (EuclideanSpace.basisFun (Fin d) ℝ)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z) (G (Ψ z)) hβ (hA z hz) using 1
  simp only [EuclideanSpace.basisFun_apply]
  rfl

/-- Actual coordinate energy is bounded on every measurable subset by the
original metric energy on its actual image, with factor beta squared over c. -/
theorem HasWeakRiemannianGradLp.parametricMemH1WitnessOfBounds_energy_le
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSs : S ⊆ Ψ.source) :
    (∫ z in S, ‖(hG.parametricMemH1WitnessOfBounds hu hGn Ψ hc hJ hA).weakGrad z‖ ^ 2) ≤
      β ^ 2 / c * (∫ q in Ψ '' S, g.inner q (G q) (G q)
        ∂riemannianVolumeMeasure I M g) := by
  let hv := hG.parametricMemH1WitnessOfBounds hu hGn Ψ hc hJ hA
  let Ψ₁ := Ψ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have he : Integrable (fun q => g.inner q (G q) (G q))
      (riemannianVolumeMeasure I M g) := by
    apply hGn.integrable_sq.congr
    exact Filter.Eventually.of_forall fun q =>
      Real.sq_sqrt (metric_inner_self_nonneg g q (G q))
  have hi := integrableOn_comp_parametrization_of_density_lower_bound g Ψ₁ b
    hS hSs hc (fun z hz => hJ z (hSs hz)) he.integrableOn
  have hvint := hv.weakGrad_memLp.norm.integrable_sq.mono_measure
    (Measure.restrict_mono hSs le_rfl)
  have hcomp := integral_comp_parametrization_le_of_density_lower_bound g Ψ₁ b
    hS hSs hc (fun z hz => hJ z (hSs hz)) he.integrableOn
    (fun q _ => metric_inner_self_nonneg g q (G q))
  calc (∫ z in S, ‖hv.weakGrad z‖ ^ 2)
      ≤ ∫ z in S, β ^ 2 * g.inner (Ψ z) (G (Ψ z)) (G (Ψ z)) := by
        apply integral_mono_ae hvint (hi.const_mul (β ^ 2))
        exact ae_restrict_of_forall_mem hS fun z hz =>
          hG.parametricMemH1WitnessOfBounds_norm_sq_le hu hGn Ψ hc hβ hJ hA (hSs hz)
    _ = β ^ 2 * ∫ z in S, g.inner (Ψ z) (G (Ψ z)) (G (Ψ z)) := integral_const_mul _ _
    _ ≤ β ^ 2 * ((∫ q in Ψ '' S, g.inner q (G q) (G q)
          ∂riemannianVolumeMeasure I M g) / c) :=
        mul_le_mul_of_nonneg_left hcomp (sq_nonneg β)
    _ = _ := by ring

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
