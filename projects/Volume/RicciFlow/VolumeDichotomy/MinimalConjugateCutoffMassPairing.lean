/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassFlow
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffGerm

/-! # Actual compact potential-cutoff pairing for fundamental densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section Support
variable [NeZero (Module.finrank ℝ E)]

/-- The literal cutoff in the actual scaled canonical metric has the compact
moving-test derivative. Neither stochasticity nor minimality is assumed. -/
theorem IsConjugateFundamentalDensity.regularitySpatialCutoff_pairing_hasDerivAt
    {hn : normalizedGradientRicciSoliton g f} {Q : ℝ} (hQ : 0 < Q)
    {l h : ℝ} {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hh : h < Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Ioo l h) :
    HasDerivAt (fun s => ∫ x, regularitySpatialCutoff hn Q χ R s x*k s x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ s))
      (∫ x, k t x*(deriv (fun s => regularitySpatialCutoff hn Q χ R s x) t-
        laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
          (localSignScaledMetric hn Q hQ t) (regularitySpatialCutoff hn Q χ R t) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)) t := by
  let a := (l+t)/2
  let b := (t+h)/2
  have hla : l < a := by dsimp [a]; linarith [ht.1]
  have hbh : b < h := by dsimp [b]; linarith [ht.2]
  have htab : t ∈ Ioo a b := by dsimp [a,b]; constructor <;> linarith [ht.1,ht.2]
  have hab : a ≤ b := htab.1.le.trans htab.2.le
  have hflow := (localSignScaledMetric_isRicciFlowOn hn hQ).mono
    (show Icc a b ⊆ Iio Q from fun s hs => hs.2.trans_lt (hbh.trans hh))
  have hcut := (regularitySpatialCutoff_joint_smooth hn hQ hχ R).mono
    (fun z (hz : z ∈ Ioo a b ×ˢ (univ : Set M)) =>
      ⟨hz.1.2.trans (hbh.trans hh),hz.2⟩)
  obtain ⟨K,hK,hzeroK⟩ := regularitySpatialCutoff_mul_uniform_support hn hQ hh hR hzero
    (fun _ _ => (1 : ℝ))
  have hsupp : ∀ s ∈ Ioo a b, ∀ x ∉ K, regularitySpatialCutoff hn Q χ R s x = 0 := by
    intro s hs x hx
    simpa only [one_mul] using hzeroK s (hs.2.le.trans hbh.le) x hx
  exact H.compact_pairing_hasDerivAt hla hbh hab hflow
    (regularitySpatialCutoff hn Q χ R) hcut hK hsupp htab

end Support

/-- The scalar heat residual of the actual cutoff is continuous on each
preterminal slice, by its exact potential/gradient formula. -/
theorem regularitySpatialCutoff_heatResidual_continuous
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q t : ℝ} (hQ : 0 < Q) (ht : t < Q) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    Continuous (fun x => deriv (fun s => regularitySpatialCutoff hn Q χ R s x) t-
      laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (regularitySpatialCutoff hn Q χ R t) x) := by
  let G := localSignScaledMetric hn Q hQ t
  have hF := scalarCanonicalPotential_smooth hn (t/Q)
  have hd₁ := (hχ.continuous_deriv (by simp)).comp (hF.continuous.div_const R)
  have hd₂ := ((contDiff_infty_iff_deriv.mp hχ).2.continuous_deriv (by simp)).comp
    (hF.continuous.div_const R)
  have hE := normGradSqFun_continuous G hF
  convert (((hd₁.const_mul (-(2/Q))).div_const R).sub
    ((hd₂.div_const (R ^ 2)).mul hE)) using 1
  funext x
  exact (regularitySpatialCutoff_formulas hn hdim hQ ht hχ R x).2

end RicciFlow.VolumeDichotomy
