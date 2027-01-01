/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularExponentialProfile
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.DistanceCutoffViscosity

/-! Explicit positive-forcing annular lower barriers through the cut locus. -/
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
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A concrete exponential distance profile has uniformly positive lower
Laplacian supports on the original annulus, under only local Ricci control. -/
theorem exists_lower_annular_exponential_support
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R : ℝ} (hR : 1 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {x : M} (hx1 : 1 ≤ (riemannianEDistOf g o x).toReal)
    (hxR : (riemannianEDistOf g o x).toReal < R) :
    let A := 3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1
    let Φ := annularExponentialProfile A R
    let δ := A * Real.exp (-A * R) / (Real.exp (-A) - Real.exp (-A * R))
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧
      ψ x = Φ (riemannianEDistOf g o x).toReal ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ Φ (riemannianEDistOf g o y).toReal) ∧
      δ ≤ laplacian (LeviCivita g) g ψ x := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let A := 3 * m + 1
  let Φ := annularExponentialProfile A R
  let δ := A * Real.exp (-A * R) / (Real.exp (-A) - Real.exp (-A * R))
  obtain ⟨_, hΦ, hmono, _, _, _, hdiff⟩ :=
    annular_exponential_profile_properties (m := m) (Nat.cast_nonneg _) hR
  have hOx : o ≠ x := by
    intro heq
    rw [← heq, riemannianEDistOf_self, ENNReal.toReal_zero] at hx1
    norm_num at hx1
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  obtain ⟨tail, _, hρ, hρx, hupper, _, _, hunit, hlap⟩ :=
    exists_calabiData_lt g hEnorm 1 (by norm_num) (R := R)
      (fun _ y hy v => by
        have hy' : y ∈ riemannianBallOf g o R := by
          change riemannianEDist I y o < ENNReal.ofReal R at hy
          change riemannianEDist I o y < ENNReal.ofReal R
          rwa [riemannianEDist_comm] at hy
        simpa only [one_pow, mul_one] using hRic y hy' v)
      hOx (riemannianEDistOf_ne_top g o x) hxR
  let ρ := fun y =>
    tail.initialLength + Geometry.Riemannian.Exponential.branchRadius g tail.branch y
  have heq : ρ x = (riemannianEDistOf g o x).toReal := hρx
  have hρ1 : 1 ≤ ρ x := by rw [heq]; exact hx1
  have hρR : ρ x ≤ R := by rw [heq]; exact hxR.le
  have hρlap : laplacian (LeviCivita g) g ρ x ≤ 3 * m := by
    have hfrac : 2 * m / ρ x ≤ 2 * m := by
      have hh := div_le_div_of_nonneg_left (show 0 ≤ 2 * m by dsimp [m]; positivity)
        (by norm_num : (0 : ℝ) < 1) hρ1
      simpa only [div_one] using hh
    have hh : laplacian (LeviCivita g) g ρ x ≤ 2 * m / ρ x + m := by
      rw [heq]
      simpa only [mul_one] using! hlap
    linarith
  have hψ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Φ (ρ y)) x :=
    hΦ.contMDiff.contMDiffAt.comp x hρ
  refine ⟨fun y => Φ (ρ y), hψ, ?_, ?_, ?_⟩
  · change Φ (ρ x) = _
    rw [heq]
  · filter_upwards [hupper] with y hy
    exact hmono hy
  · have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hd : Differentiable ℝ (deriv Φ) :=
      ((hΦ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).deriv' (n := 1)).differentiable
        (by simp)
    have hl := laplacian_comp_at (LeviCivita g) g (hΦ.differentiable (by simp))
      (hd (ρ x)) hnear ((gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp))
    change δ ≤ laplacian (LeviCivita g) g (fun y => Φ (ρ y)) x
    rw [hl, hunit, mul_one]
    exact hdiff (ρ x) ⟨hρ1, hρR⟩ _ hρlap
end DifferentialGeometry
