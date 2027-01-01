/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds


/-! # Actual weak differentials in arbitrary coordinate directions

The retained basis coefficients identify the full weak differential. In a
normal chart, radial cancellation is made before squaring the displacement.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Retained coordinate coefficients determine the actual weak differential
in every direction, for the same map, chart and weak-gradient witnesses. -/
theorem weakDifferential_eq_parametric_pairing
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (x : M) → TangentSpace I x}
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source)
    (hgrad : ∀ a z i, (hv a).weakGrad z i = g.inner (Ψ z) (G a (Ψ z))
      (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1)))
    (z w : E) (a : Fin n) :
    (DeGiorgi.weakDifferential hv z w) a =
      g.inner (Ψ z) (G a (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w) := by
  rw [DeGiorgi.weakDifferential_apply_component]
  have hw : (∑ i : Fin d, w i • EuclideanSpace.single i 1) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  let T : E →L[ℝ] ℝ := (g.inner (Ψ z) (G a (Ψ z))).comp (mfderiv 𝓘(ℝ, E) I Ψ z)
  have hT : T w = ∑ i : Fin d, w i * T (EuclideanSpace.single i 1) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg T hw).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial, hgrad]
  exact hT.symm

/-- The actual normal-coordinate residual loses the root radial term before
squaring; the only error cost is the squared moving-center field error. -/
theorem norm_parametric_weakDifferential_displacement_sq_le
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (x : M) → TangentSpace I x}
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source)
    (hgrad : ∀ a z i, (hv a).weakGrad z i = g.inner (Ψ z) (G a (Ψ z))
      (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1)))
    (z ξ : E) (Yx Yy : TangentSpace I (Ψ z))
    (hrad : mfderiv 𝓘(ℝ, E) I Ψ z z = Yx) {C : ℝ}
    (herr : Real.sqrt (g.inner (Ψ z)
      (Yx - Yy - mfderiv 𝓘(ℝ, E) I Ψ z ξ)
      (Yx - Yy - mfderiv 𝓘(ℝ, E) I Ψ z ξ)) ≤ C) :
    ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2 ≤
      2 * (∑ a, (g.inner (Ψ z) (G a (Ψ z)) Yy) ^ 2) +
        2 * C ^ 2 * ∑ a, g.inner (Ψ z) (G a (Ψ z)) (G a (Ψ z)) := by
  let A : E →L[ℝ] TangentSpace I (Ψ z) := mfderiv 𝓘(ℝ, E) I Ψ z
  change A z = Yx at hrad
  let Z := Yx - Yy - A ξ
  change Real.sqrt (g.inner (Ψ z) Z Z) ≤ C at herr
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans herr
  have hZ : g.inner (Ψ z) Z Z ≤ C ^ 2 := by
    have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hC).mpr herr
    rwa [Real.sq_sqrt (metric_inner_self_nonneg g (Ψ z) Z)] at hh
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [Real.norm_eq_abs, sq_abs, weakDifferential_eq_parametric_pairing Ψ hv hgrad]
  change (g.inner (Ψ z) (G a (Ψ z)) (A (ξ - z))) ^ 2 ≤ _
  rw [map_sub, hrad, map_sub]
  have hpair := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    g (Ψ z) (G a (Ψ z)) Z
  have hpair' := hpair.trans (mul_le_mul_of_nonneg_left hZ
    (metric_inner_self_nonneg g (Ψ z) (G a (Ψ z))))
  dsimp only [Z] at hpair'
  simp only [map_sub] at hpair'
  have hs := sq_nonneg (g.inner (Ψ z) (G a (Ψ z)) Yy -
    (g.inner (Ψ z) (G a (Ψ z)) Yx - g.inner (Ψ z) (G a (Ψ z)) Yy -
      g.inner (Ψ z) (G a (Ψ z)) (A ξ)))
  nlinarith


section OriginalData
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full-source H1 witness constructed from the original weak gradients has
this arbitrary-direction formula, without an assumed coordinate chain rule. -/
theorem parametricMemH1WitnessOfBounds_weakDifferential
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (x : M) → TangentSpace I x}
    (hG : ∀ a, HasWeakRiemannianGradLp g (fun x => u x a) (G a))
    (hu : ∀ a, MemLp (fun x => u x a) 2 (riemannianVolumeMeasure I M g))
    (hGn : ∀ a, MemLp (fun x => Real.sqrt (g.inner x (G a x) (G a x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖) :
    let hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source :=
      fun a => (hG a).parametricMemH1WitnessOfBounds (hu a) (hGn a) Ψ hc hJ hA
    ∀ z w a, (DeGiorgi.weakDifferential hv z w) a =
      g.inner (Ψ z) (G a (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z w) := by
  intro hv z w a
  exact weakDifferential_eq_parametric_pairing Ψ hv (fun _ _ _ => rfl) z w a

end OriginalData

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
