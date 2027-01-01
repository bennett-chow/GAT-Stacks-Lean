/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RiemannianDistanceComparison
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularExponentialProfile

/-! Positive Laplacian lower supports for normalized exponential annular barriers. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A normalized exponential of actual distance has uniformly positive smooth
lower Laplacian supports on any positive inner-radius annulus. Ricci control is
required only on the outer ball, and the cut locus is included. -/
theorem exists_lower_exponential_annular_support_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {a R q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hxa : a ≤ (riemannianEDistOf g o x).toReal)
    (hxR : (riemannianEDistOf g o x).toReal < R) :
    let C := 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / a +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q
    let A := C + 1
    let S := R - a + 1
    let Φ := annularExponentialProfile A S
    let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
    0 < δ ∧ ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧
      ψ x = Φ ((riemannianEDistOf g o x).toReal - a + 1) ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ Φ ((riemannianEDistOf g o y).toReal - a + 1)) ∧
      δ ≤ laplacian (LeviCivita g) g ψ x := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let C := 2 * m / a + m * q
  let A := C + 1
  let S := R - a + 1
  let Φ := annularExponentialProfile A S
  let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
  have hC : 0 ≤ C := by dsimp only [C, m]; positivity
  have hS : 1 < S := by dsimp only [S]; linarith
  have hAeq : 3 * (C / 3) + 1 = A := by dsimp only [A]; ring
  have hprop := annular_exponential_profile_properties (m := C / 3)
    (div_nonneg hC (by norm_num)) hS
  rw [hAeq] at hprop
  obtain ⟨hδ, hΦ, hmono, _, _, _, hdiff⟩ := hprop
  have hox : o ≠ x := by
    intro heq
    rw [← heq, riemannianEDistOf_self, ENNReal.toReal_zero] at hxa
    linarith
  obtain ⟨ρ, hρ, heq, hup, hunit, hlap⟩ :=
    exists_upper_riemannian_distance_support_of_local_ricci g hg o hq hRic hox hxR
  let s := fun y => ρ y - (a - 1)
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ s x := hρ.sub contMDiffAt_const
  have hsx : s x = (riemannianEDistOf g o x).toReal - a + 1 := by
    dsimp only [s]
    rw [heq]
    ring
  have hs1 : 1 ≤ s x := by rw [hsx]; linarith
  have hsS : s x ≤ S := by rw [hsx]; dsimp only [S]; linarith
  have hg : gradientFun g s x = gradientFun g ρ x := by
    dsimp only [s]
    rw [gradientFun_sub g (hρ.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  have hunit' : g.inner x (gradientFun g s x) (gradientFun g s x) = 1 := by
    rw [hg]
    exact hunit
  have hlaps : laplacian (LeviCivita g) g s x = laplacian (LeviCivita g) g ρ x := by
    have hh := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g hρ
      (contMDiffAt_const (c := a - 1))
    simpa only [laplacian_const, sub_zero] using hh
  have hlapC : laplacian (LeviCivita g) g s x ≤ C := by
    rw [hlaps]
    apply hlap.trans
    have hdiv : 2 * m / (riemannianEDistOf g o x).toReal ≤ 2 * m / a :=
      div_le_div_of_nonneg_left (by dsimp only [m]; positivity) ha hxa
    dsimp only [C, m] at *
    linarith
  have hψ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Φ (s y)) x :=
    hΦ.contMDiff.contMDiffAt.comp x hs
  refine ⟨hδ, fun y => Φ (s y), hψ, ?_, ?_, ?_⟩
  · change Φ (s x) = _
    rw [hsx]
  · filter_upwards [hup] with y hy
    apply hmono
    dsimp only [s]
    linarith
  · have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) s y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hs.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hd : Differentiable ℝ (deriv Φ) :=
      ((hΦ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).deriv' (n := 1)).differentiable
        (by simp)
    have hcomp := laplacian_comp_at (LeviCivita g) g (hΦ.differentiable (by simp))
      (hd (s x)) hnear ((gradientFun_contMDiffAt g hs).mdifferentiableAt (by simp))
    change δ ≤ laplacian (LeviCivita g) g (fun y => Φ (s y)) x
    rw [hcomp, hunit', mul_one]
    apply hdiff (s x) ⟨hs1, hsS⟩
    simpa only [show 3 * (C / 3) = C by ring] using hlapC
end DifferentialGeometry
