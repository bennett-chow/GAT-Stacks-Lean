/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CenterPacking

/-!
# Enclosing active center balls in an enlarged transport slice

Every short-time center ball of a pole in an original transport
neighborhood lies in one fixed enlarged neighborhood slice. The common
reference is exactly the reference used by the packing volume lower bound:
`p₀.time - Tminus * r² - Λ² * r² / 2`.

Only super-Ricci contraction is used. No scalar estimate, entropy comparison,
volume hypothesis or positive lower active gap is needed here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving.IsHnCenter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual center ball at a short time before a pole in a transport
neighborhood lies in the fixed enlarged neighborhood slice. The slice is
an actual slab time; the stronger lower reference admission follows from
the original buffer and scale bounds. No signs of the neighborhood
parameters are needed beyond what actual membership already supplies. -/
theorem ball_subset_transportNeighborhood_slice_of_membership
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun r => (g r).inner x v v) t)
    (p₀ p : SlabPoint M a b) (u : Icc a b) {r A Tminus Tplus Λ ℓ : ℝ}
    (hr : 0 < r) (hΛ : 0 < Λ)
    (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hp : p ∈ transportNeighborhood g K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2))
    (hℓ : 0 < ℓ) (hℓmax : ℓ ≤ Λ * r / 3)
    (hgap : p.2.1 - u.1 ≤ 2 * centerPackingTimeScale (Module.finrank ℝ E) * ℓ ^ 2)
    {z : M} (hz : IsHnCenter g K p.1 p.2.1 u.1 z) :
    riemannianBallOf (g u.1) z (ℓ / 4) ⊆
      {y : M | (y, u) ∈ transportNeighborhood g K hK p₀
        ((A + Λ) * r) ((Tminus + Λ ^ 2 / 2) * r ^ 2) (Tplus * r ^ 2)} := by
  let n := Module.finrank ℝ E
  let w := Λ ^ 2 * r ^ 2
  let b₀ := p₀.2.1 - Tminus * r ^ 2
  let σ := b₀ - w / 2
  have hw : 0 < w := by dsimp only [w]; positivity
  have hℓsq : ℓ ^ 2 ≤ (Λ * r / 3) ^ 2 := by gcongr
  have hgapHalf : p.2.1 - u.1 ≤ ℓ ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (centerPackingTimeScale_le_quarter n) (sq_nonneg ℓ)
    linarith only [hgap, h]
  have hgapSmall : p.2.1 - u.1 ≤ w / 18 := by
    dsimp only [w]
    nlinarith only [hgapHalf, hℓsq]
  obtain ⟨hab₀, hb₀p₀, hb₀p, hptop, hdist⟩ := hp
  change a ≤ b₀ at hab₀
  change b₀ ≤ p₀.2.1 at hb₀p₀
  change b₀ ≤ p.2.1 at hb₀p
  have hσb₀ : σ ≤ b₀ := by dsimp only [σ]; linarith only [hw]
  have haq : a ≤ b₀ - w := by
    dsimp only [b₀, w]
    nlinarith only [hpast]
  have haσ : a ≤ σ := by
    dsimp only [σ]
    linarith only [haq, hw]
  have hσu : σ ≤ u.1 := by
    dsimp only [σ]
    linarith only [hb₀p, hgapSmall, hw]
  have href : p₀.2.1 - (Tminus + Λ ^ 2 / 2) * r ^ 2 = σ := by
    dsimp only [σ, b₀, w]
    ring
  have hroot : Real.sqrt (Hn n * (p.2.1 - u.1)) ≤ ℓ / 4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hgap (Hn_pos n).le
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_centerPackingTimeScale_le_one n) (sq_nonneg ℓ)
    nlinarith [sq_nonneg ℓ]
  have hbase := distanceAt_mono g K hK hg hSR p₀ p haσ hσb₀ hb₀p₀ hb₀p
  have h₀p : distanceAt g K hK p₀ p haσ
      (hσb₀.trans hb₀p₀) (hσb₀.trans hb₀p) < A * r := hbase.trans_lt hdist
  intro y hy
  let : PseudoMetricSpace M := (g u.1).toPseudoMetricSpace
  have hzy : (riemannianEDistOf (g u.1) z y).toReal < ℓ / 4 := by
    change edist z y < ENNReal.ofReal (ℓ / 4) at hy
    change dist z y < ℓ / 4
    exact edist_lt_ofReal.mp hy
  have hcenter := distanceAt_le_center_dist_add hK p (y, u) u.2.1 hz.1 le_rfl
    hz (isHnCenter_self g K y u.1)
  simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero] at hcenter
  have hpy : distanceAt g K hK p (y, u) u.2.1 hz.1 le_rfl < ℓ / 2 := by
    linarith only [hcenter, hroot, hzy]
  have hcontract := distanceAt_mono g K hK hg hSR p (y, u) haσ hσu hz.1 le_rfl
  have hpyσ : distanceAt g K hK p (y, u) haσ
      (hσu.trans hz.1) hσu < ℓ / 2 := hcontract.trans_lt hpy
  have htri := distanceAt_triangle g K hK p₀ p (y, u) haσ
    (hσb₀.trans hb₀p₀) (hσu.trans hz.1) hσu
  change ∃ (has : a ≤ p₀.2.1 - (Tminus + Λ ^ 2 / 2) * r ^ 2)
    (hsp : p₀.2.1 - (Tminus + Λ ^ 2 / 2) * r ^ 2 ≤ p₀.2.1)
    (hsq : p₀.2.1 - (Tminus + Λ ^ 2 / 2) * r ^ 2 ≤ u.1),
    u.1 ≤ p₀.2.1 + Tplus * r ^ 2 ∧
      distanceAt g K hK p₀ (y, u) has hsp hsq < (A + Λ) * r
  rw [href]
  refine ⟨haσ, hσb₀.trans hb₀p₀, hσu, hz.1.trans hptop, ?_⟩
  calc
    _ ≤ distanceAt g K hK p₀ p haσ (hσb₀.trans hb₀p₀) (hσu.trans hz.1) +
        distanceAt g K hK p (y, u) haσ (hσu.trans hz.1) hσu := htri
    _ < A * r + ℓ / 2 := add_lt_add h₀p hpyσ
    _ ≤ (A + Λ) * r := by nlinarith only [hℓmax, mul_pos hΛ hr]

end RicciFlow.Analysis.Heat.Evolving.IsHnCenter
