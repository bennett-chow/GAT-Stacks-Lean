/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularConstructedCollars
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.InteriorPoissonCutoff

/-! Actual smooth compact cutoffs with constants depending only on dimension. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis

/-- A dimension-only bound for the squared gradient and absolute Laplacian of
our actual annular cutoff. All scalar choices precede the geometric construction. -/
def ricciCutoffBound (n : ℕ) : ℝ :=
  let D := CutoffProfile.derivBound
  let η := annularCutoffCollar n
  let c := annularCutoffGap n
  let δ := annularCutoffForcing n
  let G := 4 * chengYauEnergyConstant n * ((η / 16)⁻¹ ^ 2 + 1)
  1 + (D / (c / 8)) ^ 2 * G +
    (D / (c / 8)) * δ + (D / (c / 8) ^ 2) * G

/-- The numerical cutoff bound is positive in positive dimension. -/
theorem ricci_cutoff_bound_pos {n : ℕ} (hn : 0 < n) :
    0 < ricciCutoffBound n := by
  have hd := CutoffProfile.derivBound_nonneg
  have hcg := (chengYauEnergyConstant_pos hn).le
  obtain ⟨hδ, _, hc, _, _⟩ := annular_cutoff_forcing_gap_properties n
  unfold ricciCutoffBound
  positivity
end DifferentialGeometry.Analysis
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

/-- A complete manifold with the actual Ricci lower bound on B6 admits a
smooth compact cutoff equal to one on B1 and supported in closed B(3/2).
The squared gradient and absolute Laplacian are bounded by a fixed function
of dimension. No Poisson solution, trace, collar or cutoff is supplied. -/
theorem exists_smooth_ricci_cutoff
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o 1) ∧
      (∀ x, normGradSqFun g χ x ≤ ricciCutoffBound (Module.finrank ℝ E)) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤
        ricciCutoffBound (Module.finrank ℝ E)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let δ := annularCutoffForcing n
  let c := annularCutoffGap n
  let η := annularCutoffCollar n
  obtain ⟨hδ, _, hc, _, _⟩ := annular_cutoff_forcing_gap_properties n
  obtain ⟨hη, hη1, _⟩ := annular_cutoff_collar_properties n
  obtain ⟨k, hk, hkr, hklap, hki, hko⟩ :=
    exists_annular_poisson_with_uniform_collars g hg hn o hRic
  have hRicA : ricciBoundedBelowOn g
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx
    have hxB : x ∈ riemannianBallOf g o 6 :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr
        (hx.2.trans (by norm_num))
    simpa only [one_pow, neg_mul, mul_neg, mul_one, n] using hRic x hxB
  obtain ⟨χ, hχ, hχc, hχs, hχr, hχi, hχg, hχl⟩ :=
    exists_smooth_cutoff_of_interior_annular_poisson g hg o hη hη1
      (show 1 - c / 4 < 1 - c / 8 by dsimp only [c]; linarith)
      (by norm_num : (0 : ℝ) ≤ 1) hδ.le hk hkr hklap hRicA hki hko
  have hsep : (1 - c / 8) - (1 - c / 4) = c / 8 := by ring
  rw [hsep] at hχg hχl
  let D := CutoffProfile.derivBound
  let G := 4 * chengYauEnergyConstant n * ((η / 16)⁻¹ ^ 2 + 1)
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hG : 0 ≤ G := by
    have hcg := (chengYauEnergyConstant_pos (NeZero.pos n)).le
    dsimp only [G]
    positivity
  have hbound1 : (D / (c / 8)) ^ 2 * G ≤ ricciCutoffBound n := by
    unfold ricciCutoffBound
    change (D / (c / 8)) ^ 2 * G ≤
      1 + (D / (c / 8)) ^ 2 * G + (D / (c / 8)) * δ + (D / (c / 8) ^ 2) * G
    have h1 : 0 ≤ (D / (c / 8)) * δ := by positivity
    have h2 : 0 ≤ (D / (c / 8) ^ 2) * G := by positivity
    linarith
  have hbound2 : (D / (c / 8)) * δ + (D / (c / 8) ^ 2) * G ≤
      ricciCutoffBound n := by
    unfold ricciCutoffBound
    change _ ≤ 1 + (D / (c / 8)) ^ 2 * G +
      (D / (c / 8)) * δ + (D / (c / 8) ^ 2) * G
    have h1 : 0 ≤ (D / (c / 8)) ^ 2 * G := by positivity
    linarith
  refine ⟨χ, hχ, hχc, hχs, hχr, ?_, ?_, ?_⟩
  · intro x hx
    apply hχi
    exact hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro x
    exact (hχg x).trans (by simpa only [one_pow, D, G, η, c] using hbound1)
  · intro x
    exact (hχl x).trans (by simpa only [one_pow, D, G, η, c, δ] using hbound2)
end DifferentialGeometry
