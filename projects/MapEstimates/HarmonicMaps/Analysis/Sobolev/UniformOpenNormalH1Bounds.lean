/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenParametricH1
import HarmonicMaps.Analysis.Sobolev.WeakEnergy

import HarmonicMaps.Geometry.Riemannian.UniformOpenNormalChartBounds
import HarmonicMaps.Analysis.Sobolev.ParametricVectorEnergyBounds

/-! # Quantitative H1 transport for the original normal-domain map

Geometry chooses one full normal chart into the original open domain before
any finite-target map. Actual function and weak-energy integrals on measurable
coordinate subsets are bounded by the original integrals on their chart images.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A single actual chart into original U gives full-source H1 and quantitative
function/energy bounds for every original finite-target Sobolev map. -/
theorem exists_uniform_normal_chart_memH1_bounds_restrictOpen
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) U ∞,
      Φ.source = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * ρ) ∧
      Φ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Φ.source, (Φ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Φ.source, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I (framedExpMap g x) z) ∧
      ∀ (n : ℕ) (u : U → EuclideanSpace ℝ (Fin n))
        (G : Fin n → (q : U) → TangentSpace I q),
        (∀ a, HasWeakRiemannianGradLp (g.restrictOpen U) (fun q => u q a) (G a)) →
        MemLp u 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) →
        (∀ a, MemLp (fun q => Real.sqrt ((g.restrictOpen U).inner q (G a q) (G a q))) 2
          (riemannianVolumeMeasure I U (g.restrictOpen U))) →
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z) a) Φ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Φ z) (G a (Φ z))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z (EuclideanSpace.single i 1))) ∧
          ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S → S ⊆ Φ.source →
            (∫ z in S, ‖u (Φ z)‖ ^ 2) ≤
              (∫ q in Φ '' S, ‖u q‖ ^ 2 ∂riemannianVolumeMeasure I U (g.restrictOpen U)) /
                (159 / 160 : ℝ) ^ d ∧
            (∫ z in S, DeGiorgi.weakEnergyDensity hv z) ≤
              (161 / 160 : ℝ) ^ 2 / (159 / 160 : ℝ) ^ d *
                (∫ q in Φ '' S, ∑ a, (g.restrictOpen U).inner q (G a q) (G a q)
                  ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨Φ, hsrc, htgt, hval, hdiff, _, hJac, hdiffbounds⟩ :=
    exists_uniform_normal_chart_bounds_restrictOpen g p U hBU hK hι hinj hsec
      (EuclideanSpace.basisFun (Fin d) ℝ) x hx
  have hc : 0 < (159 / 160 : ℝ) ^ d := by positivity
  have hJ : ∀ z ∈ Φ.source, (159 / 160 : ℝ) ^ d ≤
      orthonormalParamDensity (g.restrictOpen U) Φ (EuclideanSpace.basisFun (Fin d) ℝ) z := by
    intro z hz
    simpa only [finrank_euclideanSpace_fin] using (hJac z hz).1
  have hA : ∀ z ∈ Φ.source, ∀ (w : EuclideanSpace ℝ (Fin d)),
      Real.sqrt ((g.restrictOpen U).inner (Φ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Φ z w)) ≤ (161 / 160 : ℝ) * ‖w‖ := by
    intro z hz w
    have hb := (hdiffbounds z hz).2 w
    have hδ := (hdiffbounds z hz).1
    exact hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))
  refine ⟨Φ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u G hG hu hGn
  let hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Φ z) a) Φ.source :=
    fun a => (hG a).parametricMemH1WitnessOfBounds (hu.eval_piLp a) (hGn a) Φ hc hJ hA
  refine ⟨hv, fun a z i => rfl, ?_⟩
  intro S hS hSs
  refine ⟨?_, ?_⟩
  · exact integral_norm_sq_comp_parametrization_le (g.restrictOpen U)
      (Φ.ofLE (by norm_num : (1 : ℕ∞ω) ≤ ∞)) (EuclideanSpace.basisFun (Fin d) ℝ)
      hS hSs hc (fun z hz => hJ z (hSs hz)) hu
  · exact integral_parametric_weakEnergyDensity_le hG (fun a => hu.eval_piLp a) hGn Φ
      hc (by norm_num : (0 : ℝ) ≤ 161 / 160) hJ hA hS hSs

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
