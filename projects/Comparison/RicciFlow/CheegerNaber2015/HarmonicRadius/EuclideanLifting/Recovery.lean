/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.UniformInterior
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.BoundarySeparation

/-! # A single radius-two harmonic chart in an originally Euclidean-approaching sequence -/

noncomputable section
open Set Metric Manifold Filter
open scoped NNReal ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Tensor0SBundle

universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ s, TopologicalSpace (M s)]
    [∀ s, ChartedSpace (Coordinates n) (M s)] [∀ s, IsManifold (𝓡 n) ∞ (M s)]
    [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)] [∀ s, ConnectedSpace (M s)]
    [∀ s, T2Space (TangentBundle (𝓡 n) (M s))]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {p : ∀ s, M s}

theorem IsInteriorSplittingSequence.eventually_hasEllipticChart
    [NeZero (Module.finrank ℝ (Coordinates n))] {u : ∀ s, Fin n → M s → ℝ} {ε : ℕ → ℝ} {r : ℝ}
    (H : IsInteriorSplittingSequence g p u ε r)
    (hsep : ∀ s, ∀ x ∈ riemannianClosedBallOf (g s) (p s) 3, euclideanTuple (u s) x ∈ ball 0 2 →
      x ∈ riemannianBallOf (g s) (p s) 3) :
    ∀ᶠ s in atTop, HasEllipticChart (g s) (1 / 2) 2 (p s) 2 := by
  obtain ⟨η, hη, hchart⟩ := exists_tolerance_for_harmonic_inverse_chart.{u} n
    (by norm_num : (0 : ℝ) < 2)
  filter_upwards [H.eventually_uniform_jets hη] with s hj
  let K := riemannianClosedBallOf (g s) (p s) 3
  have hK : IsCompact K := (H.complete s).closedEBall_isCompact (p s) 3
  have hin : riemannianBallOf (g s) (p s) 3 ⊆ interior K :=
    interior_maximal (fun x hx =>
      le_of_lt (show riemannianEDistOf (g s) (p s) x < ENNReal.ofReal 3 from hx))
      (isOpen_lt (continuous_riemannianEDist (g s) (p s)) continuous_const)
  have hk : K ⊆ riemannianBallOf (g s) (p s) 4 := fun _ hx =>
    lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num))
  have h8 := hk.trans (riemannianBallOf_mono _ _ (by norm_num : (4 : ℝ) ≤ 8))
  have h8' := interior_subset.trans h8
  exact hchart (g s) (u s) hK (p s)
    (by change riemannianEDistOf (g s) (p s) (p s) ≤ _; rw [riemannianEDistOf_self]; exact zero_le)
    (H.based s)
    ((HorizontalLift.contMDiffOn_euclideanTuple (H.splitting s).smooth).continuousOn.mono h8)
    (fun x hx hf => hin (hsep s x hx hf)) (fun a => ((H.splitting s).smooth a).mono h8')
    (fun a x hx => (H.splitting s).harmonic a x (h8' hx))
    (fun x hx a => ((H.splitting s).gradient a x (h8' hx)).trans (by linarith [H.tolerance_le s]))
    (fun x hx => (hj x (hk (interior_subset hx))).1)
    (fun x hx => (hj x (hk (interior_subset hx))).2)

/-- Euclidean pointed convergence, an asymptotically nonnegative global lower Ricci bound,
a bounded Ricci tensor on B₆, and a fixed positive chart radius on B₄ recover a radius-two
harmonic chart. Neither the derivatives of splitting maps nor the size of a single limiting
chart are assumptions. -/
theorem eventually_hasEllipticChart_of_euclideanPointedLimit (hn : 2 ≤ n)
    (hcomp : ∀ s, RiemannianMetricComplete (g s)) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ s, RicciBoundedBelow (g s) (-((n - 1 : ℕ) : ℝ) * κ s))
    (hNorm : ∀ᶠ s in atTop, ∀ x ∈ riemannianBallOf (g s) (p s) 6,
      Real.sqrt (normSq0S (g s) x 2 (metricRicciAt (g s) x)) ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hchart : ∀ᶠ s in atTop, ∀ x ∈ riemannianBallOf (g s) (p s) 4,
      HasEllipticChart (g s) (1 / 2) 2 x r)
    (hGH : letI : ∀ s, TopologicalSpace.MetrizableSpace (M s) := fun _ =>
             Manifold.metrizableSpace (𝓡 n) _
           letI : ∀ s, PseudoMetricSpace (M s) := fun s => (g s).toPseudoMetricSpace
           TendstoPointedGromovHausdorff M p (0 : Coordinates n)) :
    ∀ᶠ s in atTop, HasEllipticChart (g s) (1 / 2) 2 (p s) 2 := by
  classical
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by simp [Coordinates]; omega⟩
  let ε (j : ℕ) : ℝ := 1 / (j + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε1 (j : ℕ) : ε j ≤ 1 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    simp
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hbad
  have hsel (j : ℕ) : ∃ s, (¬ HasEllipticChart (g s) (1 / 2) 2 (p s) 2) ∧
      RicciBoundedBelow (g s) (-((n - 1 : ℕ) : ℝ)) ∧
      (∀ y ∈ riemannianBallOf (g s) (p s) 6,
        Real.sqrt (normSq0S (g s) y 2 (metricRicciAt (g s) y)) ≤ 1) ∧
      (∀ y ∈ riemannianBallOf (g s) (p s) 4, HasEllipticChart (g s) (1 / 2) 2 y r) ∧
      ∃ u : Fin n → M s → ℝ, (∀ a, u a (p s) = 0) ∧
        IsComponentSplittingOnBall (g s) u (p s) 8 (ε j) ∧
        ∀ x ∈ riemannianClosedBallOf (g s) (p s) 3, euclideanTuple u x ∈ ball 0 2 →
          x ∈ riemannianBallOf (g s) (p s) 3 := by
    have hsp := eventually_exists_boundary_separating_splitting hn hcomp hκ hRic hGH (hε j)
    obtain ⟨s, hs, hk, hN, hC, hS⟩ := ((not_eventually.mp hbad).and_eventually
      ((hκ.eventually_lt_const zero_lt_one).and (hNorm.and (hchart.and hsp)))).exists
    exact ⟨s, hs, by simpa only [mul_one] using RicciBoundedBelow.mono_deficit hk.le (hRic s),
      hN, hC, hS⟩
  choose σ hfail hl hN hC u hu hsp hsep using hsel
  have H : IsInteriorSplittingSequence (fun j => g (σ j)) (fun j => p (σ j)) u ε r :=
    ⟨hr, hr1, fun j => hcomp (σ j), hl, hN, hC, hsp, hu, hε1, hεt⟩
  obtain ⟨j, hj⟩ := (H.eventually_hasEllipticChart hsep).exists
  exact hfail j hj

end DifferentialGeometry.HarmonicRadius
