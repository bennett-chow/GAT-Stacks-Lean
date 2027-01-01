/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PolynomialBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature

/-! # Maximum principle for Law's polynomially weighted stable tensors

This is the annular estimate in the proof of Law's Proposition 3.5.
A closed band of high potential values is compact on the smooth normal end
itself, even if its omitted lower end is incomplete.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

omit [T2Space M] in
/-- A limit on the named normal end is a limit along all high potential levels. -/
theorem NormalEndChart.tendsto_of_chart {Y : Type*} {l : Filter Y} (C : NormalEndChart g f)
    {u : M → Y} (hu : Tendsto (fun x => u (C.chart x)) (comap (norm : Euc 4 → ℝ) atTop) l) :
    Tendsto u (comap (f : M → ℝ) atTop) l := by
  intro S hS
  have h := hu hS
  obtain ⟨R, hR⟩ := C.tail_to_potential (P := fun p => u p ∈ S) h
  exact eventually_comap.mpr ((eventually_ge_atTop R).mono (fun _ hr p he => hR p (he ▸ hr)))

/-- The order-zero rescaled curvature estimate in the named normal chart
gives a pointwise curvature bound on all sufficiently high potential levels. -/
theorem NormalEndChart.ScaledCurvatureEstimates.potential_curvature_bound
    {C : NormalEndChart g f} (hc : C.ScaledCurvatureEstimates) :
    ∃ K S : ℝ, ∀ x, S ≤ f x → f x * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ K := by
  obtain ⟨L, hL, he⟩ := hc 0
  refine ⟨Real.sqrt L, C.tail_to_potential ?_⟩
  filter_upwards [he, tendsto_comap.eventually_gt_atTop C.start,
    tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hsrc hr
  change normSq0S g (C.chart x) 4 (metricRm04 g (C.chart x)) ≤ L / ‖x‖ ^ 2 at hx
  rw [metricRm04_apply] at hx
  rw [C.potential_eq x ((C.source_iff x).mpr hsrc)]
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hr)).mp hx
  apply Real.le_sqrt_of_sq_le
  rwa [mul_pow, Real.sq_sqrt (normSq0S_nonneg ..), mul_comm]


omit [T2Space M] in
/-- A closed annulus lying in normal coordinates is compact. -/
theorem NormalEndChart.isCompact_band (C : NormalEndChart g f) {a : ℝ} (ha : C.start < a)
    (b : ℝ) : IsCompact {x : M | a ≤ f x ∧ f x ≤ b} := by
  let S := {v : Euc 4 | a ≤ ‖v‖ ∧ ‖v‖ ≤ b}
  have hc : IsCompact S := (isCompact_closedBall (0 : Euc 4) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm
      continuous_const)) (fun _ hv => by simpa only [Metric.mem_closedBall, dist_zero_right]
        using hv.2)
  have hsrc : S ⊆ C.chart.source := fun v hv => (C.source_iff v).mpr (ha.trans_le hv.1)
  have he : C.chart '' S = {x : M | a ≤ f x ∧ f x ≤ b} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change a ≤ f (C.chart v) ∧ f (C.chart v) ≤ b
      rw [C.potential_eq v (hsrc hv)]
      exact hv
    · intro hx
      have htr : x ∈ C.chart.target := C.target_eq ▸ ha.trans_le hx.1
      refine ⟨C.chart.symm x, ?_, C.chart.right_inv htr⟩
      have h := C.potential_eq (C.chart.symm x) (C.chart.map_target htr)
      have hinv : C.chart (C.chart.symm x) = x := C.chart.right_inv htr
      rw [hinv] at h
      change a ≤ ‖C.chart.symm x‖ ∧ ‖C.chart.symm x‖ ≤ b
      rw [← h]
      exact hx
  rw [← he]
  exact hc.image_of_continuousOn (C.chart.contMDiffOn_toFun.continuousOn.mono hsrc)

variable [T3Space M]

/-- The scalar weak maximum principle on a compact potential band, using the strict
perturbation `u + ε f` and the soliton identity `Δ_f f = 1`. -/
theorem SteadySolitonEquations.le_on_band (hs : SteadySolitonEquations g f)
    (u : C^∞⟮I₄, M; ℝ⟯) {a b L : ℝ} (hc : IsCompact {y : M | a ≤ f y ∧ f y ≤ b})
    (hu : ∀ y, a < f y → f y < b → 0 ≤ weightedLaplacian g (-f) u y)
    (hb : ∀ y, f y = a ∨ f y = b → u y ≤ L) (x : M) (hx : a ≤ f x ∧ f x ≤ b) :
    u x ≤ L := by
  have hε (ε : ℝ) (hε : 0 < ε) : u x + ε * f x ≤ L + ε * b := by
    let G := u + ε • f
    obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨x, hx⟩ G.contMDiff.continuous.continuousOn
    have hybd : f y = a ∨ f y = b := by
      by_contra! hne
      have h₁ := lt_of_le_of_ne hy.1 hne.1.symm
      have h₂ := lt_of_le_of_ne hy.2 hne.2
      have hN : {z : M | a ≤ f z ∧ f z ≤ b} ∈ 𝓝 y := by
        filter_upwards [f.contMDiff.continuous.continuousAt.eventually_const_lt h₁,
          f.contMDiff.continuous.continuousAt.eventually_lt_const h₂] with z hz₁ hz₂
        exact ⟨hz₁.le, hz₂.le⟩
      have hle := weightedLaplacian_nonpos_of_localMax g (-f) G (hm.isLocalMax hN)
      dsimp only [G] at hle
      rw [weightedLaplacian_add, weightedLaplacian_const_smul, hs.weighted_potential] at hle
      linarith [hu y h₁ h₂]
    exact (hm hx).trans (add_le_add (hb y hybd) (mul_le_mul_of_nonneg_left hy.2 hε.le))
  by_contra! hbad
  let ε := (u x - L) / (b - f x + 1)
  have hd : 0 < b - f x + 1 := by linarith [hx.2]
  have hεpos : 0 < ε := div_pos (sub_pos.mpr hbad) hd
  have hid : ε * (b - f x + 1) = u x - L := div_mul_cancel₀ _ hd.ne'
  linarith [hε ε hεpos]

/-- For any fixed sufficiently large integral weight, the norm on each high
potential band is controlled by the two boundary values. The threshold is
independent of the stable tensor, in particular of a chosen Ricci coefficient. -/
theorem NormalEndChart.stable_tensor_annular_bound (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) :
    ∃ n₀ : ℕ, ∀ ℓ : ℕ, n₀ ≤ ℓ → ∃ ρ > C.start, ∀ a b L : ℝ, ρ ≤ a → 0 ≤ L →
    ∀ h : Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) (n := ∞) 2,
    SteadyStabilityEquation g (-f) h →
    (∀ x, f x = a ∨ f x = b → f x ^ ℓ * Real.sqrt (normSq0S g x 2 (h x)) ≤ L) →
    ∀ x, a ≤ f x → f x ≤ b → f x ^ ℓ * Real.sqrt (normSq0S g x 2 (h x)) ≤ L := by
  obtain ⟨K, S, hR⟩ := hc.potential_curvature_bound
  obtain ⟨m, hm⟩ := exists_nat_gt (1024 * K)
  refine ⟨m + 2, ?_⟩
  intro ℓ hℓ
  let n := 2 * ℓ - 2
  have hn : n + 2 = 2 * ℓ := by dsimp [n]; omega
  have hN : 1024 * K + 1 ≤ (n : ℝ) + 2 := by
    have he : m + 2 ≤ n + 2 := by omega
    have hd : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast he
    linarith
  let ρ := max (C.start + 1) (max S (2 * ((n : ℝ) + 2) ^ 2))
  have hρ : C.start < ρ := (lt_add_one _).trans_le (le_max_left ..)
  refine ⟨ρ, hρ, ?_⟩
  intro a b L ha hL h hh hbd x hx₁ hx₂
  let u := f ^ (n + 2) * tensorSquare g h
  have hu (y : M) : u y = (f y ^ ℓ * Real.sqrt (normSq0S g y 2 (h y))) ^ 2 := by
    change f y ^ (n + 2) * normSq0S g y 2 (h y) = _
    rw [hn, Nat.mul_comm, pow_mul, mul_pow, Real.sq_sqrt (normSq0S_nonneg ..)]
  have hb := hs.le_on_band u (C.isCompact_band (hρ.trans_le ha) b) (L := L ^ 2)
    (fun y hy _ => hs.weighted_tensorSquare_subharmonic hh n y
      (hR y ((le_max_left ..).trans ((le_max_right ..).trans (ha.trans hy.le)))) hN
      ((le_max_right ..).trans ((le_max_right ..).trans (ha.trans hy.le))))
    (fun y hy => (hu y).trans_le (pow_le_pow_left₀ (mul_nonneg (pow_nonneg
      (hs.potential_nonneg y) ℓ) (Real.sqrt_nonneg _)) (hbd y hy) 2)) x ⟨hx₁, hx₂⟩
  rw [hu] at hb
  exact le_of_sq_le_sq hb hL

end BryantBlueprint
