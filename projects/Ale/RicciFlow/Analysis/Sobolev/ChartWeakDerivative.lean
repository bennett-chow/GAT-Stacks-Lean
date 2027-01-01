/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
/-!
# Sobolev regularity of the actual scalar H1 chart derivative

The weighted-L2 derivative constructed by completion is identified with the
chosen distributional derivative for Lebesgue measure. Therefore it inherits
one fewer Sobolev order from the actual localized chart value. No Laplacian
domain membership or smoothness of the H1 element is assumed.

The uniqueness lemma uses local integrability on the open set, so it does not
require integrability across the boundary of a coordinate chart.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ContDiff
namespace DeGiorgi.HasWeakPartialDeriv
/-- Distributional partials agree almost everywhere under local integrability on the open set. -/
theorem ae_eq_of_locallyIntegrableOn
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {i : Fin d} {a b f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : DeGiorgi.HasWeakPartialDeriv i a f Ω)
    (hb : DeGiorgi.HasWeakPartialDeriv i b f Ω)
    (haL : MeasureTheory.LocallyIntegrableOn a Ω MeasureTheory.volume)
    (hbL : MeasureTheory.LocallyIntegrableOn b Ω MeasureTheory.volume) :
    a =ᵐ[MeasureTheory.volume.restrict Ω] b := by
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (haL.sub hbL)
  have hi {v : EuclideanSpace ℝ (Fin d) → ℝ}
      (hv : MeasureTheory.LocallyIntegrableOn v Ω MeasureTheory.volume)
      {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
      MeasureTheory.Integrable (fun x => ψ x * v x) := by
    have h := (hv.integrableOn_compact_subset hs hc).mul_continuousOn
      hψ.continuous.continuousOn hc
    apply (MeasureTheory.integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left ψ v).trans (subset_tsupport ψ))).mp
    simpa only [mul_comm] using h
  have hzero : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Ω → (a - b) x = 0 := by
    apply hz
    intro ψ hψ hc hs
    have hset (v : EuclideanSpace ℝ (Fin d) → ℝ) :
        (∫ x in Ω, v x * ψ x) = ∫ x, ψ x * v x := by
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact MeasureTheory.integral_congr_ae
          (Filter.Eventually.of_forall fun x => mul_comm _ _)
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero]
    have h₁ := ha ψ hψ hc hs
    have h₂ := hb ψ hψ hc hs
    rw [hset] at h₁ h₂
    change (∫ x, ψ x * (a x - b x)) = 0
    simp_rw [mul_sub]
    rw [MeasureTheory.integral_sub (hi haL hψ hc hs) (hi hbL hψ hc hs)]
    linarith
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hΩ.measurableSet]
  exact hzero.mono fun x hx hxm => sub_eq_zero.mp (hx hxm)
end DeGiorgi.HasWeakPartialDeriv

namespace DifferentialGeometry.Analysis.Laplacian
open Bundle Integral.Measure Sobolev.Chart Sobolev.Euclidean
  H1ComplWeakPartialLimit H1ComplGradientH1LipschitzBound
  ChartPushedWeakPartialOnVolume LaplacianDomainChartData
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual completed chart partial equals the chosen Lebesgue weak derivative. -/
theorem chartPushedWeakPartialLp_ae_chosen_of_memW1p
    (g : SmoothRiemannianMetric I M) (a : M) (u : H1Compl (I := I) (M := M) g)
    (hmem : DeGiorgi.MemW1p 2
      (chartPushed (chartAtlasPOU I M) a (H1ComplToLp g u : M → ℝ))
      (chartTargetEuclid (I := I) a)) (i : Fin (Module.finrank ℝ E)) :
    (chartPushedWeakPartialLp g a i (chartPushedPartialLipschitzCanonical g a i) u : EuclN → ℝ)
      =ᵐ[volume.restrict (chartTargetEuclid (I := I) a)]
      chosenWeakPartialOrZero 2 i
        (chartPushed (chartAtlasPOU I M) a (H1ComplToLp g u : M → ℝ))
        (chartTargetEuclid (I := I) a) := by
  let Ω := chartTargetEuclid (I := I) (M := M) a
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) a
  apply DeGiorgi.HasWeakPartialDeriv.ae_eq_of_locallyIntegrableOn hΩ
    (hasWeakPartialDeriv_chartPushedWeakPartialLp_on_chartTarget g a i u)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hmem i)
  · apply (locallyIntegrableOn_iff hΩ.isLocallyClosed).mpr
    intro K hKΩ hK
    let : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
    exact (chartPushedWeakPartialLp_locally_memLp g a i u hK hKΩ).integrable (by norm_num)
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict
      ((chosenWeakPartialOrZero_memLp_of_mem hmem i).locallyIntegrable (by norm_num))

/-- Actual completed chart derivatives inherit one fewer Sobolev order from the value. -/
theorem chartPushedWeakPartialLp_memWkp
    (g : SmoothRiemannianMetric I M) (a : M) (u : H1Compl (I := I) (M := M) g)
    {m : ℕ} (hmem : MemWkp (m + 1) 2
      (chartPushed (chartAtlasPOU I M) a (H1ComplToLp g u : M → ℝ))
      (chartTargetEuclid (I := I) a)) (i : Fin (Module.finrank ℝ E)) :
    MemWkp m 2
      (chartPushedWeakPartialLp g a i (chartPushedPartialLipschitzCanonical g a i) u : EuclN → ℝ)
      (chartTargetEuclid (I := I) a) := by
  have he := chartPushedWeakPartialLp_ae_chosen_of_memW1p g a u hmem.memW1p i
  exact (MemWkp_congr_ae (by norm_num) (chartTargetEuclid_isOpen (I := I) a) he).mpr
    (hmem.chosenWeakPartial_mem i)
end DifferentialGeometry.Analysis.Laplacian
