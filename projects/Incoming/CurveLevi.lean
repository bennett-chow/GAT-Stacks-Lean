/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar and local equations on a curve.
-/
import KltFrameMetric
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # The scalar flow in the preferred charts of a complex curve

The density of the adapted volume in the chart centered at x is the
ratio R at x times the chart density of the reference metric there.
In complex dimension one the factorial in the volume law is one.
-/

noncomputable section
open Set Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, F)

/-- Both real tangent slots of the local Levi form give the prescribed
metric. Its chart Gram determinant gives the exponential speed identity. -/
theorem curve_levi_flow (hd : Module.finrank ℂ F = 1)
    (h : SmoothRiemannianMetric II V) {R : V → ℝ} (_hc : Continuous R) (hp : ∀ x, 0 < R x)
    {T : ℝ} {H K : V → V → ℝ} {A B : Form F V 2}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |φ t x| ≤ C)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        (1 - t / T) • A + (t / T) • B + manifoldDdc J (φ t) (φ t).contMDiff)
    (hspeed : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => φ s x)
      (2 * Real.log (riemannianVolumeDensity h (g t) x / R x)) t) :
    nativeDiscPointLeviFlow (F := F) T H K (fun t => ⇑(φ t))
      (fun x => R x * chartDensity h x x) := by
  refine ⟨hφ, hslab, ?_⟩
  intro t ht x f G e M
  have haff : (1 - t / T) • A + (t / T) • B = A + t • (T⁻¹ • (B - A)) := by
    rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
    abel
  obtain ⟨hherm, hform⟩ := hg t ht
  rw [haff] at hform
  have hpair (u w : TangentSpace II x) : G u w = (g t).inner x u w :=
    klt_levi_pair ha hb hherm hform x u w
  have hgram : M = chartGramMatrix (g t) x x := by
    ext i j
    exact hpair (e i) (e j)
  refine ⟨?_, _, hspeed t ht x, ?_⟩
  · intro u hu
    rw [hpair]
    exact (g t).pos x u hu
  rw [hgram, hd, Nat.factorial_one, Nat.cast_one, one_mul,
    mul_div_cancel_left₀ _ two_ne_zero,
    Real.exp_log (div_pos (riemannianVolumeDensity_pos h (g t) x) (hp x))]
  change R x * chartDensity h x x * _ = _
  rw [mul_comm (R x) (chartDensity h x x), mul_assoc, mul_div_cancel₀ _ (hp x).ne']
  exact chartDensity_mul_riemannianVolumeDensity (g t) h x (mem_chart_source F x)

end MMPCheck
end
