/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SquaredDistanceCenterSupport

/-! Uniform upper Laplacian supports for the squared distance, including the center. -/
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

/-- Actual squared distance admits uniformly bounded smooth upper Laplacian
supports on a Ricci-controlled ball, with no exception at the center or cut locus. -/
theorem exists_upper_squared_distance_support_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : (riemannianEDistOf g o x).toReal < R) :
    ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧
      ψ x = (riemannianEDistOf g o x).toReal ^ 2 ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ^ 2 ≤ ψ y) ∧
      laplacian (LeviCivita g) g ψ x ≤
        4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) +
          2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * R + 2 := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  by_cases hox : o = x
  · subst x
    obtain ⟨ψ, hψ, heq, hupper, hlap⟩ := exists_upper_squared_distance_support_at_center g hg o
    refine ⟨ψ, hψ, ?_, hupper, ?_⟩
    · simpa only [riemannianEDistOf_self, ENNReal.toReal_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using heq
    · rw [hlap]
      have hn : (Module.finrank ℝ E : ℝ) = m + 1 := by
        have hh := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))
        dsimp only [m]
        exact_mod_cast hh.symm
      rw [hn]
      have hp := mul_nonneg (mul_nonneg hm hq) hR.le
      change 2 * (m + 1) ≤ 4 * m + 2 * m * q * R + 2
      nlinarith
  · let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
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
      exists_calabiData_lt g hEnorm q hq (R := R)
        (fun _ y hy v => by
          have hy' : y ∈ riemannianBallOf g o R := by
            change riemannianEDist I y o < ENNReal.ofReal R at hy
            change riemannianEDist I o y < ENNReal.ofReal R
            rwa [riemannianEDist_comm] at hy
          simpa only [mul_neg] using hRic y hy' v)
        hox (riemannianEDistOf_ne_top g o x) hx
    let ρ := fun y =>
      tail.initialLength + Geometry.Riemannian.Exponential.branchRadius g tail.branch y
    have heq : ρ x = (riemannianEDistOf g o x).toReal := hρx
    have hρ0 : 0 < ρ x := by
      rw [heq]
      exact ENNReal.toReal_pos (by
        intro hz
        exact hox (Geometry.Riemannian.Exponential.riemannianEDist_eq_zero_imp_eq
          (I := I) o x hz)) (riemannianEDistOf_ne_top g o x)
    have hρR : ρ x < R := by rw [heq]; exact hx
    refine ⟨fun y => ρ y ^ 2, hρ.pow 2, congrArg (fun r : ℝ => r ^ 2) heq, ?_, ?_⟩
    · filter_upwards [hupper] with y hy
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hy 2
    · have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
        ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
          (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
      have hgρ := (gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp)
      have hl := laplacian_mul_at (LeviCivita g) g hnear hnear hgρ hgρ
      have hlapρ : laplacian (LeviCivita g) g ρ x ≤ 2 * m / ρ x + m * q := by
        rw [heq]
        exact hlap
      have hmul := mul_le_mul_of_nonneg_left hlapρ hρ0.le
      have hc : ρ x * (2 * m / ρ x + m * q) = 2 * m + m * q * ρ x := by
        field_simp
      rw [hc] at hmul
      have hb := mul_le_mul_of_nonneg_left hρR.le (mul_nonneg hm hq)
      simp only [pow_two]
      rw [hl, hunit]
      change _ ≤ 4 * m + 2 * m * q * R + 2
      nlinarith
end DifferentialGeometry
