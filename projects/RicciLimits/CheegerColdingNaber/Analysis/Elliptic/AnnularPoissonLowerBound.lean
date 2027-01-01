/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.AnnularExponentialBarrier
import CheegerColdingNaber.Analysis.Elliptic.StrictLowerSupportComparison

/-! Actual lower barriers for annular Poisson solutions without smooth boundary assumptions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The explicit annular profile bounds any actual Poisson solution with
smaller forcing and the stated boundary values. No smoothness of metric spheres is assumed. -/
theorem annular_exponential_le_of_laplacian_lt
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R : ℝ} (hR : 1 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (k : M → ℝ)
    (hkc : ContinuousOn k {x | (riemannianEDistOf g o x).toReal ∈ Icc 1 R})
    (hks : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 R})
    (hk1 : ∀ x, (riemannianEDistOf g o x).toReal = 1 → 1 ≤ k x)
    (hkR : ∀ x, (riemannianEDistOf g o x).toReal = R → 0 ≤ k x)
    (hklap : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 R →
      laplacian (LeviCivita g) g k x <
        (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
          Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * R) /
          (Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) -
            Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * R))) :
    ∀ x, (riemannianEDistOf g o x).toReal ∈ Icc 1 R →
      annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) R
        (riemannianEDistOf g o x).toReal ≤ k x := by
  let d := fun x => (riemannianEDistOf g o x).toReal
  let K := {x | d x ∈ Icc 1 R}
  let U := {x | d x ∈ Ioo 1 R}
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let Φ := annularExponentialProfile (3 * m + 1) R
  have hd : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hK : IsCompact K := (hg.closedEBall_isCompact o R).of_isClosed_subset
    (isClosed_Icc.preimage hd) (by
      intro x hx
      exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x)
        (by linarith : 0 ≤ R)).mpr hx.2)
  have hU : IsOpen U := isOpen_Ioo.preimage hd
  have hUK : U ⊆ K := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  obtain ⟨_, hΦ, _, hΦ1, hΦR, _, _⟩ :=
    annular_exponential_profile_properties (m := m) (Nat.cast_nonneg _) hR
  change Φ 1 = 1 at hΦ1
  change Φ R = 0 at hΦR
  apply le_on_compact_of_strict_laplacian_lower_supports g hK hU hUK
    ((hΦ.continuous.comp hd).continuousOn) hkc hks
  · intro x hx
    have hends : d x = 1 ∨ d x = R := by
      have hcc : 1 ≤ d x ∧ d x ≤ R := hx.1
      have hnot : ¬ (1 < d x ∧ d x < R) := hx.2
      rcases le_or_gt (d x) 1 with h | h
      · exact Or.inl (le_antisymm h hcc.1)
      · exact Or.inr (le_antisymm hcc.2 (le_of_not_gt (fun hr => hnot ⟨h, hr⟩)))
    rcases hends with h | h
    · change Φ (d x) ≤ k x
      rw [h, hΦ1]
      exact hk1 x h
    · change Φ (d x) ≤ k x
      rw [h, hΦR]
      exact hkR x h
  · intro x hx
    obtain ⟨ψ, hψ, heq, hle, hlap⟩ :=
      exists_lower_annular_exponential_support g hg o hR hRic hx.1.le hx.2
    exact ⟨ψ, hψ, heq, hle, (hklap x hx).trans_le hlap⟩
end DifferentialGeometry
