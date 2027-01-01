/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Uniform kernel bounds on positive backward-time windows

One original-reference Nash bound and an admitted waiting interval give
a geometric-independent bound on the actual kernel away from its pole
time. Scalar curvature and shorter-scale entropy bounds are produced.
This supplies scalar bounds for changing-flow parabolic extraction; it
does not assert uniform small-time entropy or bounds through the pole.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

/-- A coefficient depending only on dimension, original entropy deficit
and positive distance in backward time from the pole. -/
def entropyKernelWindowBound (n : ℕ) (Y δ : ℝ) : ℝ :=
  kernelBound n ((n : ℝ) / 2) / δ ^ ((n : ℝ) / 2) * Real.exp Y

/-- The explicit coefficient is positive at every positive time margin. -/
theorem entropyKernelWindowBound_pos {n : ℕ} (hn : 0 < n) (Y : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : 0 < entropyKernelWindowBound n Y δ :=
  mul_pos (div_pos (kernelBound_pos hn (by positivity))
    (Real.rpow_pos_of_pos hδ _)) (Real.exp_pos Y)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original entropy at scale rho controls the same actual kernel on
every positive window delta<=tau<=rho, provided twice rho is admitted.
The bound is independent of the flow, total volume, rho and spatial point. -/
theorem kernel_abs_le_of_original_entropy_window
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T ρ δ Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hpast : a ≤ T - 2 * ρ) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M)
    (hN : -Y ≤ pointedNashEntropy S.family.metric K (T - ρ) T x) :
    ∀ τ ∈ Icc δ ρ, ∀ y : M,
      |K x T y (T - τ)| ≤ entropyKernelWindowBound (Module.finrank ℝ E) Y δ := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hρa : ρ ≤ T - a := by linarith
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb
    (fun _ ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun _ ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩) hn x
  intro τ hτ y
  have hτpos : 0 < τ := hδ.trans_le hτ.1
  have hτa : τ ≤ T - a := hτ.2.trans hρa
  have hNτ : -Y ≤ pointedNashEntropy S.family.metric K (T - τ) T x :=
    hN.trans (hmono ⟨hτpos, hτa⟩ ⟨hρ, hρa⟩ hτ.2)
  let Rmin : ℝ := -(n : ℝ) / (2 * ρ)
  have hR (z : M) : Rmin ≤ metricScalarAt (S.family.metric (T - τ)) z := by
    have hwait : T - 2 * ρ < T - τ := by linarith only [hτ.2, hρ]
    have hs := scalar_lower_bound_from_earlier_slice S hS hwait
      (fun q hq => hcarrier ⟨hpast.trans hq.1, by linarith [hq.2]⟩)
      (fun q hq => hflow ⟨hpast.trans_lt hq.1, by linarith [hq.2]⟩) z
    have hden : 2 * ρ ≤ 2 * ((T - τ) - (T - 2 * ρ)) := by linarith only [hτ.2]
    have hrat := div_le_div_of_nonneg_left hn0 (by positivity : 0 < 2 * ρ) hden
    exact (show Rmin ≤ -(n : ℝ) / (2 * ((T - τ) - (T - 2 * ρ))) by
      simpa only [Rmin, neg_div] using neg_le_neg hrat).trans hs.le
  have hRneg : 0 ≤ -Rmin := by
    simp only [Rmin, neg_div, neg_neg]
    positivity
  have hdeficit : -Rmin * (T - (T - τ)) ≤ (n : ℝ) / 2 := by
    rw [sub_sub_cancel]
    calc
      -Rmin * τ ≤ -Rmin * ρ := mul_le_mul_of_nonneg_left hτ.2 hRneg
      _ = (n : ℝ) / 2 := by dsimp only [Rmin]; field_simp [hρ.ne']
  have hu := kernel_normalized_le_universal S hS hK hg hflow hcarrier
    (show a ≤ T - τ by linarith only [hτa]) (by linarith only [hτpos]) hTb hn
    Rmin hR ((n : ℝ) / 2) (by positivity) hdeficit T
    ⟨by linarith only [hτpos], le_rfl⟩ x y
  rw [sub_sub_cancel] at hu
  have hpower : δ ^ ((n : ℝ) / 2) ≤ τ ^ ((n : ℝ) / 2) :=
    Real.rpow_le_rpow hδ.le hτ.1 (by positivity)
  have hnormal : δ ^ ((n : ℝ) / 2) * Real.exp (-Y) ≤
      τ ^ ((n : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K (T - τ) T x) :=
    mul_le_mul hpower (Real.exp_le_exp.mpr hNτ) (Real.exp_pos _).le
      (Real.rpow_pos_of_pos hτpos _).le
  have hpos : 0 < δ ^ ((n : ℝ) / 2) * Real.exp (-Y) :=
    mul_pos (Real.rpow_pos_of_pos hδ _) (Real.exp_pos _)
  have hh : |K x T y (T - τ)| ≤ kernelBound n ((n : ℝ) / 2) /
      (δ ^ ((n : ℝ) / 2) * Real.exp (-Y)) :=
    (le_div_iff₀ hpos).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hnormal (abs_nonneg _)).trans hu)
  simpa only [entropyKernelWindowBound, Real.exp_neg, div_mul_eq_div_div,
    div_inv_eq_mul, n] using hh

end RicciFlow.Bamler.Entropy
