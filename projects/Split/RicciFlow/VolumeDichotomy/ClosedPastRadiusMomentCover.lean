/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentRegion
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentExclusion
import RicciFlow.Bamler.Structure.StrongStratificationCover
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Actual low-radius covers from a precise normalized regularity input

The checked covering theorem needs only the original two-radius history.
The geometric regularity input below is deliberately explicit: both the
selfsimilar strong3 branch and the selfsimilar normalized-static strong1
branch must control the genuine radius. It is not identified with h17:
h17 is unit-radius strong1 plus raw staticity only. No desired volume or
moment bound occurs in this missing regularity premise.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}

/-- The genuine closed P-star radius sublevel, in the spatial-first convention
used by the pinned quantitative-stratification cover. -/
def closedPastLowRadiusSet (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {K : KernelFunction M} (R : ℝ≥0)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (p : M) (s : ℝ) : Set (M × ℝ) :=
  {z | (z.2, z.1) ∈ closedPastKernelMomentRegion R hK p ∧
    curvatureRadius S z.1 z.2 ≤ ENNReal.ofReal s}

/-- A true low-radius sublevel has a finite sharp cover. The supplied
regularity is pointwise on actual selfsimilar splitting operands, while
all covering/cardinality conclusions are derived from the checked theorem. -/
theorem closedPast_low_radius_finite_cover
    (hdim : Module.finrank ℝ E = 4) {η c Y : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hc : 0 < c)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} (R : ℝ≥0) (hR : 0 < (R : ℝ)) (p : M)
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * (R : ℝ) ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * (R : ℝ) ^ 2) 0)
    (hflow : Ioo (-2 * (R : ℝ) ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * (R : ℝ) ^ 2) 0 ⊆ D.carrier)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (-(R : ℝ) ^ 2) 0 p)
    (hregularity : ∀ z ∈ kernelParabolicBall hK (p, 0) R, ∀ u ∈ Ioo (0 : ℝ) (η * (R : ℝ)),
      ((IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 3) ∨
        (IsAlmostSelfsimilar S K z.2 η u z.1 ∧
          IsScaleNormalizedAlmostStatic S K z.2 η u z.1 ∧
          IsStronglySplit S.base.metric K z.2 η u z.1 1)) →
        ENNReal.ofReal (c * u) ≤ curvatureRadius S z.1 z.2)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (c * η * (R : ℝ) / 2)) :
    let τ := Real.toNNReal (2 * s / (c * (R : ℝ)))
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ closedPastLowRadiusSet S R hK p s ∧
      (u.card : ℝ) ≤ strongStratificationCoverConstant 4 Y η * (τ : ℝ) ^ (-2 - η) ∧
      closedPastLowRadiusSet S R hK p s ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (τ * R) := by
  intro τ
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have htau : 0 < 2 * s / (c * (R : ℝ)) :=
    div_pos (mul_pos zero_lt_two hs.1) (mul_pos hc hR)
  have hτcoe : (τ : ℝ) = 2 * s / (c * (R : ℝ)) := Real.coe_toNNReal _ htau.le
  have hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) η := by
    rw [hτcoe]
    refine ⟨htau, (div_lt_iff₀ (mul_pos hc hR)).mpr ?_⟩
    nlinarith [hs.2]
  let Q := closedPastLowRadiusSet S R hK p s
  have hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K η 2
      ((τ : ℝ) * R) (ENNReal.ofReal (η * R)) ∩ kernelParabolicBall hK (p, 0) R := by
    intro z hz
    refine ⟨?_, hz.1.2⟩
    have hτR : (τ : ℝ) * R = 2 * s / c := by
      rw [hτcoe]
      field_simp [hc.ne', hR.ne']
    have hsmall : s ≤ c * ((τ : ℝ) * R) := by
      calc
        s ≤ 2 * s := by linarith [hs.1]
        _ = c * ((τ : ℝ) * R) := by rw [hτR]; field_simp
    apply closedPast_mem_strong_stratum_of_curvatureRadius_le S K 2 z.1
      (hcarrier ⟨by nlinarith [hz.1.1.1, sq_nonneg (R : ℝ)], hz.1.1.2⟩) hc
      (mul_nonneg hτ.1.le hR.le) (hz.2.trans (ENNReal.ofReal_le_ofReal hsmall))
    intro u hu hupper halt
    have huR := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη.1 hR)).mp hupper
    exact hregularity z hz.1.2 u ⟨(mul_pos hτ.1 hR).trans hu, huR⟩ (by simpa using halt)
  obtain ⟨u, hu, hcard, hcover⟩ := exists_finset_scaleNormalized_strong_stratum_cover
    2 (p, 0) R τ hR ⟨hη.1, by linarith [hη.2]⟩ hτ hS hK hg hflow hcarrier
    Q hQ (by simpa only [zero_sub] using hN) (by nlinarith [sq_nonneg (R : ℝ)])
  refine ⟨u, hu, ?_, hcover⟩
  simpa only [hdim, Nat.cast_ofNat] using hcard

end RicciFlow.VolumeDichotomy
