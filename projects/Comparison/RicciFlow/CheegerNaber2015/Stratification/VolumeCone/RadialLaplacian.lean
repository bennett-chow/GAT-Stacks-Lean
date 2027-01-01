/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.CalabiSupport
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.SquaredDistanceCenterSupport

/-! The sharp dimensional term in the Laplacian comparison for squared distance. -/

noncomputable section

open Bundle Manifold Filter Set MeasureTheory
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.Exponential
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The Laplacian of any smooth lower test of the squared distance is bounded by
2n + 2(n−1)q d(o,x). This includes the pole and the cut locus. -/
theorem laplacian_lower_test_squared_distance_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {o x : M} {q : ℝ} (hq : 0 ≤ q)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    {ψ : M → ℝ} (hψ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x)
    (hm : IsLocalMin (fun y => (riemannianEDistOf g o y).toReal ^ 2 - ψ y) x) :
    laplacian (LeviCivita g) g ψ x ≤ 2 * (Module.finrank ℝ E : ℝ) +
      2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q * (riemannianEDistOf g o x).toReal := by
  let r := (riemannianEDistOf g o x).toReal
  let m : ℝ := (Module.finrank ℝ E - 1 : ℕ)
  have hn : (Module.finrank ℝ E : ℝ) = m + 1 := by
    dsimp only [m]
    have hpos := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  have htest (f : M → ℝ) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (he : f x = r ^ 2)
      (hu : ∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ^ 2 ≤ f y) :
      laplacian (LeviCivita g) g ψ x ≤ laplacian (LeviCivita g) g f x := by
    let θ := fun y => ψ y - (ψ x - f x)
    have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ x := hψ.sub contMDiffAt_const
    have hθ : θ x = f x := by dsimp only [θ]; ring
    have hle : ∀ᶠ y in 𝓝 x, θ y ≤ f y := by
      filter_upwards [hu, hm] with y hy hmin
      change r ^ 2 - ψ x ≤ (riemannianEDistOf g o y).toReal ^ 2 - ψ y at hmin
      dsimp only [θ]
      linarith
    have H := Geometry.Topology.laplacian_le_of_smooth_upper_support g hs hf hθ hle
    have hlin := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g hψ
      (contMDiffAt_const (c := ψ x - f x))
    change laplacian (LeviCivita g) g θ x = _ at hlin
    simpa only [hlin, laplacian_const, sub_zero] using H
  by_cases hx : o = x
  · subst x
    obtain ⟨f, hf, he, hu, hl⟩ := exists_upper_squared_distance_support_at_center g hg o
    have hr : r = 0 := by simp [r, riemannianEDistOf_self]
    have hh := htest f hf (by simpa [hr] using he) hu
    simpa only [riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero, add_zero, hl] using hh
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  have hr : 0 < r := dist_pos.mpr hx
  have H (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1 / 2) :
      laplacian (LeviCivita g) g ψ x ≤ 2 * m / (1 - s) + 2 * m * q * r + 2 := by
    obtain ⟨ρ, hρ, he, hup, hunit, hl⟩ :=
      exists_calabi_distance_support_at_fraction g hg hx hq hs hs' hRic
    have ht := htest (fun y => ρ y ^ 2) (hρ.pow 2) (congrArg (fun z : ℝ => z ^ 2) he)
      (hup.mono fun _ h => pow_le_pow_left₀ ENNReal.toReal_nonneg h 2)
    have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
        (hρ.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
    have hgρ := (gradientFun_contMDiffAt g hρ).mdifferentiableAt (by simp)
    have hl' := laplacian_mul_at (LeviCivita g) g hnear hnear hgρ hgρ
    simp only [pow_two] at ht
    rw [hl', he] at ht
    change g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 at hunit
    rw [hunit] at ht
    change laplacian _ _ _ _ ≤ m / ((1 - s) * r) + m * q at hl
    have hh := mul_le_mul_of_nonneg_left hl hr.le
    have heq : r * (m / ((1 - s) * r) + m * q) = m / (1 - s) + m * q * r := by
      field_simp [hr.ne', (by linarith : 1 - s ≠ 0)]
    rw [heq] at hh
    change laplacian _ _ _ _ ≤ r * _ + r * _ + _ at ht
    rw [show 2 * m / (1 - s) = 2 * (m / (1 - s)) by ring]
    linarith only [ht, hh]
  have hf : Tendsto (fun s : ℝ => 2 * m / (1 - s) + 2 * m * q * r + 2) (𝓝[>] 0)
      (𝓝 (2 * m + 2 * m * q * r + 2)) := by
    have hc : ContinuousAt (fun s : ℝ => 2 * m / (1 - s) + 2 * m * q * r + 2) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt.tendsto (s := Ioi 0)
  have hhalf : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ => le_of_lt
  have hb := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := laplacian (LeviCivita g) g ψ x))
    hf (by filter_upwards [self_mem_nhdsWithin, hhalf] with s hs hs'; exact H s hs hs')
  change _ ≤ 2 * (Module.finrank ℝ E : ℝ) + 2 * m * q * r
  rw [hn]
  linarith

end DifferentialGeometry
