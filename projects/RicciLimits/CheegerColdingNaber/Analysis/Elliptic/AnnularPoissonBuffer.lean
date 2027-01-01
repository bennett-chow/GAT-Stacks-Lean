/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.AnnularPoissonLowerBound
import CheegerColdingNaber.Analysis.Elliptic.AnnularPoissonUpperBound

/-! Deriving geometric transition buffers from the actual two Poisson barriers. -/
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

/-- Numerical separation of the explicit comparison profiles yields actual
inner/outer height bounds and a uniform ball buffer for the transition set. -/
theorem annular_poisson_transition_buffer
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {δ η a b : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η < 1 / 4)
    (hδupper : δ <
      (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
        Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2) /
        (Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) -
          Real.exp (-(3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) * 2)))
    (hab : a < b) (hb1 : b < 1)
    (ha : 1 - min (δ / (2 * (8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2)))
      (1 / 2) / 4 < a)
    (hb : b < annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)
      2 (1 + η))
    (k : M → ℝ) (hkc : Continuous k)
    (hks : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (hk1 : ∀ x, (riemannianEDistOf g o x).toReal ≤ 1 → k x = 1)
    (hk2 : ∀ x, 2 ≤ (riemannianEDistOf g o x).toReal → k x = 0)
    (hklap : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      laplacian (LeviCivita g) g k x = δ) :
    (∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, 3 / 2 ≤ (riemannianEDistOf g o x).toReal → k x < a) ∧
      (∀ x, (riemannianEDistOf g o x).toReal ≤ 1 + η → b < k x) ∧
      ∀ x, a ≤ k x → k x ≤ b → riemannianBallOf g x (η / 2) ⊆
        {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2} := by
  let d := fun x => (riemannianEDistOf g o x).toReal
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let c := min (δ / (2 * (8 * m + 2))) (1 / 2)
  let Φ := annularExponentialProfile (3 * m + 1) 2
  have hR : (1 : ℝ) < 2 := by norm_num
  have hlocalRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-m) :=
    fun x _ v => hRic x (mem_univ _) v
  have hlower := annular_exponential_le_of_laplacian_lt g hg o hR hlocalRic k
    hkc.continuousOn hks
    (fun x hx => (hk1 x hx.le).ge) (fun x hx => (hk2 x hx.ge).ge)
    (fun x hx => by rw [hklap x hx]; exact hδupper)
  obtain ⟨hc, hc1, hupper, hgap⟩ := annular_poisson_le_one_sub_quadratic_gap
    g hg o hR hδ hRic k hkc.continuousOn hks
    (fun x hx => (hk1 x hx.le).le) (fun x hx => (hk2 x hx.ge).le)
    (fun x hx => (hklap x hx).ge)
  change 0 < c at hc
  change c ≤ 1 / 2 at hc1
  change 1 - c / 4 < a at ha
  have ha0 : 0 < a := by linarith
  obtain ⟨_, _, hmono, _, _, hΦ01, _⟩ :=
    annular_exponential_profile_properties (m := m) (Nat.cast_nonneg _) hR
  have hinner : ∀ x, d x ≤ 1 + η → b < k x := by
    intro x hx
    by_cases hx1 : d x ≤ 1
    · rw [hk1 x hx1]
      exact hb1
    · have hxcc : d x ∈ Icc 1 2 := ⟨(lt_of_not_ge hx1).le, by linarith⟩
      have hl : Φ (d x) ≤ k x := hlower x hxcc
      have hm : Φ (1 + η) ≤ Φ (d x) := hmono hx
      exact hb.trans_le (hm.trans hl)
  have houter : ∀ x, 3 / 2 ≤ d x → k x < a := by
    intro x hx
    by_cases hx2 : 2 ≤ d x
    · rw [hk2 x hx2]
      exact ha0
    · have hxU : d x ∈ Ioo 1 2 := ⟨by linarith, lt_of_not_ge hx2⟩
      have hg : k x ≤ 1 - c * min (d x - 1) 1 ^ 2 := hgap x hxU
      have hr : (1 / 2 : ℝ) ≤ min (d x - 1) 1 := le_min (by linarith) (by norm_num)
      have hrsq : (1 / 4 : ℝ) ≤ min (d x - 1) 1 ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hrsq hc.le
      linarith
  refine ⟨?_, houter, hinner, ?_⟩
  · intro x hx
    have hx' : d x ∈ Icc 1 2 := ⟨hx.1.le, hx.2.le⟩
    exact ⟨((hΦ01 (d x) hx').1).trans (hlower x hx'), hupper x hx'⟩
  · intro x hxa hxb y hy
    have hxinner : 1 + η < d x := lt_of_not_ge (fun hx =>
      (not_lt_of_ge hxb) (hinner x hx))
    have hxouter : d x < 3 / 2 := lt_of_not_ge (fun hx =>
      (not_lt_of_ge hxa) (houter x hx))
    have hxy : (riemannianEDistOf g x y).toReal < η / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal hy
    have htri1 := riemannianEDistOf_toReal_triangle g o x y
      (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
    have htri2 := riemannianEDistOf_toReal_triangle g o y x
      (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
    rw [riemannianEDistOf_comm g y x] at htri2
    change d y ≤ d x + (riemannianEDistOf g x y).toReal at htri1
    change d x ≤ d y + (riemannianEDistOf g x y).toReal at htri2
    change 1 < d y ∧ d y < 2
    constructor <;> linarith
end DifferentialGeometry
