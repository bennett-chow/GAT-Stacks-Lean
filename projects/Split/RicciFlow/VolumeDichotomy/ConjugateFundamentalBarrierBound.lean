/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassPairing
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierMeasure

/-! # Fundamental subprobability suffices for the actual cutoff derivative bound -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Subprobability, rather than stochasticity, suffices to pay the actual
compact potential-cutoff residual in the moving density pairing. -/
theorem IsConjugateFundamentalDensity.regularitySpatialCutoff_pairing_deriv_le_of_subprobability
    {hn : normalizedGradientRicciSoliton g f} (hdim : Module.finrank ℝ E = 4)
    {Q : ℝ} (hQ : 0 < Q) {l h : ℝ} {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h,
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) (hh : h < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo l h) :
    deriv (fun s => ∫ x, regularitySpatialCutoff hn Q χ R s x*k s x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ s)) t ≤
      4*C/(Q*R) := by
  let G := localSignScaledMetric hn Q hQ
  let res := fun x => deriv (fun s => regularitySpatialCutoff hn Q χ R s x) t-
    laplacian (LeviCivita (G t)) (G t) (regularitySpatialCutoff hn Q χ R t) x
  let D := 4*C/(Q*R)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let : IsFiniteMeasure (ν t) := ⟨(hm t ht).trans_lt (by simp)⟩
  have hM : (ν t).real univ ≤ 1 := by
    simpa only [Measure.real,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) (hm t ht)
  have hbound (x : M) : |res x| ≤ D :=
    (regularity_spatial_cutoff_bounds hn hdim hχ hC hzero hd hQ hR (ht.2.trans hh) x).2
  have hcont : Continuous res :=
    regularitySpatialCutoff_heatResidual_continuous hn hdim hQ (ht.2.trans hh) hχ R
  have hi : Integrable res (ν t) := (integrable_const D).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound x)
  have hupper := integral_mono hi (integrable_const D)
    (fun x => (le_abs_self (res x)).trans (hbound x))
  rw [integral_const,smul_eq_mul] at hupper
  have hflux : (∫ x, k t x*res x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) =
      ∫ x, res x ∂ν t := by
    rw [H.integral_eq_density hrep ht res]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  calc
    _ = ∫ x, k t x*res x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t) :=
      (H.regularitySpatialCutoff_pairing_hasDerivAt hQ hh hχ hzero hR ht).deriv
    _ = ∫ x, res x ∂ν t := hflux
    _ ≤ D := hupper.trans (mul_le_of_le_one_left hD hM)

end RicciFlow.VolumeDichotomy
