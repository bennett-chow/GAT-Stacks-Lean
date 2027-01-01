/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PerelmanEndpoints

/-!
# Finite-scale comparison of Perelman and Nash entropy

An actual smooth positive conjugate density has nonincreasing backward
W entropy. For a probability density, the derivative of scale times Nash
entropy is W, so its finite increment is controlled by the earlier W value.
The reference time need not lie in the physical flow interval.

This is the general Perelman step in the proof of Bamler I,
arXiv:2008.07093v3, `Thm_NLC`. Producing the density from terminal data and
passing to cutoff squares are separate obligations.
-/

set_option autoImplicit false
noncomputable section

open Bundle Set MeasureTheory Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- W entropy is nonincreasing on the entire closed positive-scale
interval. No unit-mass premise is needed for this dissipation statement. -/
theorem densityWEntropy_antitoneOn_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier) :
    AntitoneOn (fun r => densityWEntropy (S.family.metric (T - r)) r (u r)) (Icc δ L) := by
  have hd (r : ℝ) (hr : r ∈ Icc δ L) :=
    densityWEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
      hg hflow hcarrier hr
  have hp : ∀ r ∈ (RealTimeInterval.closed δ L hδL.le).regular ∩ Ioi (0 : ℝ),
      ∀ x, 0 < u r x :=
    fun r hr => hpos r ⟨hr.1.1.le, hr.1.2.le⟩
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun r hr => (hd r hr).continuousWithinAt)
  · intro r hr
    have hri : r ∈ Ioo δ L := by simpa only [interior_Icc] using hr
    exact (densityWEntropy_hasDerivAt S hS T u hu hp hri
      (hδ.trans hri.1) (hflow r hri)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hri : r ∈ Ioo δ L := by simpa only [interior_Icc] using hr
    exact densityWEntropy_deriv_nonpos S hS T u hu hp hri
      (hδ.trans hri.1) (hflow r hri)

/-- The finite increment of scale times Nash entropy is bounded by the
initial W entropy times the scale gap. At `L = 2δ` this is
`2 N(L) ≤ W(δ) + N(δ)`. Both physical endpoints are retained. -/
theorem scale_densityNashEntropy_sub_le_gap_mul_densityWEntropy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ < L)
    (u : ℝ → M → ℝ)
    (hu : IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (huj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc δ L ×ˢ univ))
    (hpos : ∀ r ∈ Icc δ L, ∀ x, 0 < u r x)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc δ L ×ˢ univ))
    (hflow : ∀ r ∈ Ioo δ L, T - r ∈ D.regular)
    (hcarrier : ∀ r ∈ Icc δ L, T - r ∈ D.carrier)
    (hmass : ∀ r ∈ Icc δ L, (∫ x, u r x ∂riemannianVolumeMeasure
      (I := I) (M := M) (S.family.metric (T - r))) = 1) :
    L * densityNashEntropy (S.family.metric (T - L)) L (u L) -
        δ * densityNashEntropy (S.family.metric (T - δ)) δ (u δ) ≤
      (L - δ) * densityWEntropy (S.family.metric (T - δ)) δ (u δ) := by
  let W : ℝ → ℝ := fun r => densityWEntropy (S.family.metric (T - r)) r (u r)
  let N : ℝ → ℝ := fun r => densityNashEntropy (S.family.metric (T - r)) r (u r)
  have hW : AntitoneOn W (Icc δ L) :=
    densityWEntropy_antitoneOn_Icc S hS T hδ hδL u hu huj hpos hg hflow hcarrier
  have hd (r : ℝ) (hr : r ∈ Icc δ L) :
      HasDerivWithinAt (fun q => q * N q - W δ * q) (W r - W δ) (Icc δ L) r := by
    have h := (scale_densityNashEntropy_hasDerivWithinAt_Icc S hS T hδ hδL u hu huj hpos
      hg hflow hcarrier hmass hr).sub
        ((hasDerivWithinAt_id r (Icc δ L)).const_mul (W δ))
    simpa only [id_eq, mul_one, Pi.sub_apply, N, W] using! h
  have hanti : AntitoneOn (fun r => r * N r - W δ * r) (Icc δ L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun r hr => (hd r hr).continuousWithinAt)
    · intro r hr
      exact (hd r (interior_subset hr)).mono interior_subset
    · intro r hr
      exact sub_nonpos.mpr (hW ⟨le_rfl, hδL.le⟩ (interior_subset hr)
        (interior_subset hr).1)
  have h := hanti ⟨le_rfl, hδL.le⟩ ⟨hδL.le, le_rfl⟩ hδL.le
  change L * N L - δ * N δ ≤ (L - δ) * W δ
  nlinarith only [h]

end DifferentialGeometry.PDE.RicciFlow.Entropy
