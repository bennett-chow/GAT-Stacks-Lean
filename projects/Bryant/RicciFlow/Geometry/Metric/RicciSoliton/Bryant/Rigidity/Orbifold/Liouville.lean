/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Maximum
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Energy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftLiouville

/-! # Bounded drift-harmonic functions on the orbifold

The global potential and chart-independent gradient energy define a single auxiliary
function on each compact sublevel. The Bochner estimate and interior maximum test
are applied on full chart lifts, also above an orbifold singularity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

theorem SolitonEquations.local_energy_le_one (hs : SolitonEquations g f) (p : X)
    (z : (A.chart p).Domain) : normGradSqFun (g.lift p) (f.lift p) z ≤ 1 := by
  have h := (hs p).hamilton z
  have hR := (hs p).scalar_pos z
  rw [normGradSqFun_def]
  linarith

theorem SolitonEquations.local_weightedLaplacian_potential (hs : SolitonEquations g f) (p : X)
    (z : (A.chart p).Domain) : weightedLaplacian (g.lift p) (-(f.lift p)) (f.lift p) z = 1 := by
  have h := (hs p).toSteadySolitonEquations.weightedLaplacian_profile (φ := id) contDiff_id z
  simp only [deriv_id', deriv_const', zero_mul, add_zero] at h
  exact h

/-- A bounded orbifold-smooth solution of the steady soliton drift equation is constant. -/
theorem bounded_drift_harmonic_eq_const [ConnectedSpace X] (hs : SolitonEquations g f)
    (hc : ∀ t : ℝ, IsCompact {x : X | f x ≤ t}) (u : SmoothFunction A)
    (hu : ∀ p z, weightedLaplacian (g.lift p) (-(f.lift p)) (u.lift p) z = 0)
    {B : ℝ} (hB : 0 ≤ B) (hub : ∀ p, |u p| ≤ B) : ∃ c, ∀ x, u x = c := by
  obtain ⟨D, hD, hd⟩ := exists_potentialCutoffBump_bounds
  let K := 4 * D + 8 * D ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (x : X) (T : ℝ) (hT : 1 ≤ T) (hx : f x ≤ T) :
      g.energy u x ≤ K / T * B ^ 2 := by
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hKT := div_nonneg hK.le hTpos.le
    let ψ (p : X) := potentialCutoff T (f.lift p)
    have hcut (p : X) := potentialCutoff_estimates (g.lift p) (-(f.lift p)) (f.lift p)
      (hs p).potential_nonneg (hs.local_energy_le_one p) (hs.local_weightedLaplacian_potential p)
      D hD hd T hT
    let F (p : X) := (ψ p * ψ p) * gradientEnergy (g.lift p) (u.lift p) +
      (K / T) • (u.lift p * u.lift p)
    let v (p : X) := potentialCutoffBump (T⁻¹ * f p) ^ 2 * g.energy u p + (K / T) * u p ^ 2
    have hF (p : X) (z : (A.chart p).Domain) : F p z = v ((A.chart p).project z) := by
      change potentialCutoffBump (T⁻¹ * f ((A.chart p).project z)) *
        potentialCutoffBump (T⁻¹ * f ((A.chart p).project z)) * _ + _ = _
      simp only [v, RiemannianMetric.energy_project, pow_two]
      rfl
    have hpos (p : X) (z : (A.chart p).Domain) :
        0 ≤ weightedLaplacian (g.lift p) (-(f.lift p)) (F p) z := by
      have h₁ := weightedLaplacian_cutoff_gradientEnergy_ge (g.lift p) (-(f.lift p))
        (u.lift p) (ψ p) (hs p).soliton (hu p) z ((hcut p).1 z)
      have he := normGradSqFun_nonneg (g.lift p) (u.lift p) z
      have h₂ := mul_le_mul_of_nonneg_right ((hcut p).2.2.2 z) he
      have h₃ : weightedLaplacian (g.lift p) (-(f.lift p)) (u.lift p * u.lift p) z =
          2 * normGradSqFun (g.lift p) (u.lift p) z := by
        rw [weightedLaplacian_mul, hu]
        simp only [mul_zero, zero_add, add_zero]
        rfl
      change 0 ≤ weightedLaplacian _ _ ((ψ p * ψ p) * _ + (K / T) • (u.lift p * u.lift p)) z
      rw [weightedLaplacian_add, weightedLaplacian_const_smul, h₃]
      change -(K / T) * _ ≤ _ at h₂
      change _ + (K / T) * (2 * _) ≥ 0
      nlinarith only [h₁, h₂, mul_nonneg hKT he]
    have hb (y : X) (hy : f y = 2 * T) : v y ≤ K / T * B ^ 2 := by
      have h0 := (hcut y).2.2.1 (A.chart y).origin (by simpa only [SmoothFunction.lift_apply,
        A.center] using hy)
      change potentialCutoffBump (T⁻¹ * f ((A.chart y).project (A.chart y).origin)) = 0 at h0
      rw [A.center] at h0
      change potentialCutoffBump (T⁻¹ * f y) ^ 2 * _ + _ ≤ _
      rw [h0, zero_pow (by decide), zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa only [abs_of_nonneg hB] using hub y))
        hKT
    have hm := le_of_weightedLaplacian_nonneg_on_sublevel g f v F hF (hc (2 * T))
      (fun y _ => by rw [hs.local_weightedLaplacian_potential]; norm_num)
      (fun y _ => hpos y _) hb x (by linarith)
    have h1 := (hcut x).2.1 (A.chart x).origin (by simpa only [SmoothFunction.lift_apply, A.center]
      using hx)
    change potentialCutoffBump (T⁻¹ * f ((A.chart x).project (A.chart x).origin)) = 1 at h1
    rw [A.center] at h1
    change potentialCutoffBump (T⁻¹ * f x) ^ 2 * _ + _ ≤ _ at hm
    rw [h1, one_pow, one_mul] at hm
    exact (le_add_of_nonneg_right (mul_nonneg hKT (sq_nonneg _))).trans hm
  have hzero (x : X) : g.energy u x = 0 := by
    apply le_antisymm _ (normGradSqFun_nonneg (g.lift x) (u.lift x) _)
    by_contra! h
    change 0 < g.energy u x at h
    let T := max (max 1 (f x)) (K * B ^ 2 / g.energy u x + 1)
    have ht₁ : 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have htx : f x ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    have ht : K * B ^ 2 / g.energy u x < T := (lt_add_one _).trans_le (le_max_right _ _)
    have ht' := (div_lt_iff₀ h).mp ht
    have hb := hbound x T ht₁ htx
    rw [div_mul_eq_mul_div, le_div_iff₀ (lt_of_lt_of_le zero_lt_one ht₁)] at hb
    linarith only [ht', hb]
  have hloc : IsLocallyConstant (u : X → ℝ) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    have hol := isLocallyConstant_of_mfderiv_eq_zero
      ((u.lift p).contMDiff.mdifferentiable (by simp)) (fun z =>
        normGradSqFun_eq_zero_iff.mp ((g.energy_project u p z).symm.trans (hzero _)))
    have h := ((A.chart p).eventually_project_iff (A.chart p).origin (fun y => u y = u p)).mpr
      (by simpa only [SmoothFunction.lift_apply, A.center] using
        hol.eventually_eq (A.chart p).origin)
    simpa only [A.center] using h
  obtain ⟨c, hh⟩ := hloc.exists_eq_const
  exact ⟨c, fun x => congrFun hh x⟩

end BryantOrbifold
