/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatKillingActionGrowthChildren
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-! # (β1a-2): the move bound of an action with Killing generators, over its growth child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow-out of the level set, lines 7140–7144). The frozen (β1a-2)
`FlatKillingActionGrowthStatement` is closed by `flatKillingActionGrowth_of_children` over the
single child `FlatKillingFieldGrowthStatement` (the growth of one Killing generator).

## Proved here

* `FlatKillingActionGrowthProof.move_add_le`: `w ↦ d(x, Φ(x, w))` is subadditive, since
  `Φ(·, a)` is distance-preserving and `Φ(x, a + b) = Φ(Φ(x, b), a)`.
* `FlatKillingActionGrowthProof.orbit_move_le`: `d(x, Φ(x, s • v)) ≤ |s| |K v(x)|`. A short step
  is bounded by the length of the orbit, whose speed is close to `|K v(x)|` near `t = 0`; a long
  step is `n` short ones, by subadditivity, and `n → ∞`. No derivative of `Φ(·, a)` is used.
* The assembly: `v = c₀ e₀ + c₁ e₁` with `|cᵢ| ≤ |v|`, and the child bounds `|K eᵢ|`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal
universe u
namespace RicciFlow.Bamler.Structure
namespace FlatKillingActionGrowthProof

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
  (g : SmoothRiemannianMetric (𝓡 d) M)

/-- The displacement `w ↦ d(x, Φ(x, w))` of an action by distance-preserving maps is
subadditive. -/
theorem move_add_le {V : Type*} [AddCommMonoid V] (Φ : M × V → M)
    (hadd : ∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w))
    (hiso : ∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x')
    (x : M) (a b : V) :
    riemannianEDistOf g x (Φ (x, a + b)) ≤
      riemannianEDistOf g x (Φ (x, a)) + riemannianEDistOf g x (Φ (x, b)) := by
  have h1 : Φ (x, a + b) = Φ (Φ (x, b), a) := by rw [hadd, add_comm]
  calc riemannianEDistOf g x (Φ (x, a + b))
      ≤ riemannianEDistOf g x (Φ (x, a)) + riemannianEDistOf g (Φ (x, a)) (Φ (x, a + b)) :=
        riemannianEDistOf_triangle g _ _ _
    _ = riemannianEDistOf g x (Φ (x, a)) + riemannianEDistOf g x (Φ (x, b)) := by
        rw [h1, hiso]

/-- The displacement of `n • w` is at most `n` times that of `w`. -/
theorem move_nsmul_le {V : Type*} [AddCommMonoid V] (Φ : M × V → M)
    (h0 : ∀ x, Φ (x, 0) = x)
    (hadd : ∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w))
    (hiso : ∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x')
    (x : M) (w : V) (n : ℕ) :
    riemannianEDistOf g x (Φ (x, n • w)) ≤ n * riemannianEDistOf g x (Φ (x, w)) := by
  induction n with
  | zero =>
    rw [zero_nsmul, h0, riemannianEDistOf_self]
    exact bot_le
  | succ n ih =>
    rw [succ_nsmul]
    calc riemannianEDistOf g x (Φ (x, n • w + w))
        ≤ riemannianEDistOf g x (Φ (x, n • w)) + riemannianEDistOf g x (Φ (x, w)) :=
          move_add_le g Φ hadd hiso x _ _
      _ ≤ n * riemannianEDistOf g x (Φ (x, w)) + riemannianEDistOf g x (Φ (x, w)) := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * riemannianEDistOf g x (Φ (x, w)) := by
          push_cast
          ring

/-- **The orbit-speed bound.** If the orbits `t ↦ Φ(x, t • v)` are integral curves of a smooth
field `K v`, then `d(x, Φ(x, s • v)) ≤ |s| |K v(x)|`. -/
theorem orbit_move_le {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : M × V → M)
    (h0 : ∀ x, Φ (x, 0) = x)
    (hadd : ∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w))
    (hiso : ∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x')
    (K : V → (x : M) → TangentSpace (𝓡 d) x)
    (hK : ∀ v, ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun x : M => (⟨x, K v x⟩ : TangentBundle (𝓡 d) M)))
    (hint : ∀ x v, IsMIntegralCurve (fun t : ℝ => Φ (x, t • v)) (K v))
    (x : M) (v : V) (s : ℝ) :
    riemannianEDistOf g x (Φ (x, s • v)) ≤
      ENNReal.ofReal (|s| * Real.sqrt (g.inner x (K v x) (K v x))) := by
  set N := Real.sqrt (g.inner x (K v x) (K v x)) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  let γ : ℝ → M := fun t => Φ (x, t • v)
  have hγ0 : γ 0 = x := by simp only [γ, zero_smul, h0]
  have hcurve : IsMIntegralCurve γ (K v) := hint x v
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ := hcurve.contMDiff (hK v)
  have hC1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) 1 γ := hsmooth.of_le (by exact_mod_cast le_top)
  have hderiv : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1 = K v (γ t) := by
    intro t
    rw [(hcurve t).mfderiv]
    change (1 : ℝ) • K v (γ t) = K v (γ t)
    exact one_smul ℝ _
  have hc : Continuous fun y : M => g.inner y (K v y) (K v y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (CovariantDerivative.metric_inner_contMDiffAt g (hK v).contMDiffAt
      (hK v).contMDiffAt le_rfl).continuousAt
  have hcont : Continuous fun t => Real.sqrt (g.inner (γ t) (K v (γ t)) (K v (γ t))) :=
    (hc.comp hsmooth.continuous).sqrt
  -- short steps
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      riemannianEDistOf g x (Φ (x, r • v)) ≤ ENNReal.ofReal ((N + ε) * |r|) := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have hspeed : ∀ t, |t| < δ →
        Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1)) ≤ N + ε := by
      intro t ht
      rw [hderiv]
      have h := hδε (show dist t 0 < δ by rwa [Real.dist_eq, sub_zero])
      simp only [Real.dist_eq] at h
      rw [hγ0] at h
      have := (abs_lt.mp h).2
      linarith
    have hNε : 0 ≤ N + ε := by linarith
    rcases le_or_gt 0 r with hr0 | hr0
    · have h := Geometry.riemannianEDistOf_le_of_curve_speed_bound g hr0 hC1.contMDiffOn
        (C := N + ε) fun t ht => hspeed t (by
          rw [abs_of_pos ht.1]
          exact (lt_of_lt_of_le ht.2 (le_abs_self r)).trans hr)
      rw [hγ0, ← ENNReal.ofReal_mul hNε, sub_zero] at h
      rw [abs_of_nonneg hr0]
      exact h
    · have h := Geometry.riemannianEDistOf_le_of_curve_speed_bound g hr0.le hC1.contMDiffOn
        (C := N + ε) fun t ht => hspeed t (by
          rw [abs_of_neg ht.2]
          have : r < t := ht.1
          rw [abs_of_neg hr0] at hr
          linarith)
      rw [hγ0, riemannianEDistOf_comm, ← ENNReal.ofReal_mul hNε, zero_sub] at h
      rw [abs_of_neg hr0]
      exact h
  -- long steps
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε / (|s| + 1) := div_pos (by exact_mod_cast hε) (by positivity)
  obtain ⟨δ, hδ, hstep⟩ := hsmall _ hε'
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / δ)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg s) hδ.le) hn
  have hsn : |s / n| < δ := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hsv : s • v = n • ((s / n) • v) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hnpos.ne']
  have hreal : (n : ℝ) * ((N + ε / (|s| + 1)) * |s / n|) ≤ |s| * N + ε := by
    rw [abs_div, Nat.abs_cast]
    have hs1 : 0 < |s| + 1 := by positivity
    have hfrac : ε / (|s| + 1) * |s| ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs1]
      nlinarith [NNReal.coe_nonneg ε, abs_nonneg s]
    calc (n : ℝ) * ((N + ε / (|s| + 1)) * (|s| / n))
        = (N + ε / (|s| + 1)) * ((n : ℝ) * (|s| / n)) := by ring
      _ = (N + ε / (|s| + 1)) * |s| := by rw [mul_div_cancel₀ _ hnpos.ne']
      _ ≤ |s| * N + ε := by nlinarith [hfrac]
  calc riemannianEDistOf g x (Φ (x, s • v))
      = riemannianEDistOf g x (Φ (x, n • ((s / n) • v))) := by rw [← hsv]
    _ ≤ n * riemannianEDistOf g x (Φ (x, (s / n) • v)) := move_nsmul_le g Φ h0 hadd hiso x _ n
    _ ≤ n * ENNReal.ofReal ((N + ε / (|s| + 1)) * |s / n|) := by
        gcongr
        exact hstep _ hsn
    _ = ENNReal.ofReal ((n : ℝ) * ((N + ε / (|s| + 1)) * |s / n|)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (|s| * N + ε) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (|s| * N) + ε := by
        rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

end FlatKillingActionGrowthProof

open FlatKillingActionGrowthProof in
/-- **(β1a-2) over its growth child.** On a flat manifold, an `ℝ²`-action by distance-preserving
maps with smooth generators moves points at most linearly in the distance to a base point. -/
theorem flatKillingActionGrowth_of_children (h : FlatKillingFieldGrowthStatement.{u}) :
    FlatKillingActionGrowthStatement.{u} := by
  intro d _ M _ _ _ _ g hflat Φ hΦ h0 hadd hiso K hK hint x₀
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hgrow : ∀ i, ∃ A B : ℝ, ∀ x, riemannianEDistOf g x₀ x ≠ ⊤ →
      Real.sqrt (g.inner x (K (b i) x) (K (b i) x)) ≤
        A + B * (riemannianEDistOf g x₀ x).toReal := fun i =>
    h d M g hflat (fun p => Φ (p.1, p.2 • b i)) (hΦ.comp (by fun_prop))
      (fun x => by simp only [zero_smul, h0])
      (fun x s t => by simp only [hadd, add_smul])
      (fun x x' t => hiso x x' _) (K (b i)) (hK (b i)) (fun x => hint x (b i)) x₀
  choose A B hAB using hgrow
  refine ⟨A 0 + A 1, B 0 + B 1, fun x v hx => ?_⟩
  set D := (riemannianEDistOf g x₀ x).toReal
  set c : Fin 2 → ℝ := fun i => inner ℝ (b i) v
  have hv : v = c 0 • b 0 + c 1 • b 1 := by
    have := b.sum_repr' v
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have hc : ∀ i, |c i| ≤ ‖v‖ := fun i => by
    have := abs_real_inner_le_norm (b i) v
    rwa [b.norm_eq_one, one_mul] at this
  set N : Fin 2 → ℝ := fun i => Real.sqrt (g.inner x (K (b i) x) (K (b i) x))
  have hN : ∀ i, 0 ≤ N i := fun i => Real.sqrt_nonneg _
  have hm : ∀ i, |c i| * N i ≤ ‖v‖ * (A i + B i * D) := fun i =>
    mul_le_mul (hc i) (hAB i x hx) (hN i) (norm_nonneg v)
  have hm0 := hm 0
  have hm1 := hm 1
  calc riemannianEDistOf g x (Φ (x, v))
      = riemannianEDistOf g x (Φ (x, c 0 • b 0 + c 1 • b 1)) := by rw [← hv]
    _ ≤ riemannianEDistOf g x (Φ (x, c 0 • b 0)) + riemannianEDistOf g x (Φ (x, c 1 • b 1)) :=
        move_add_le g Φ hadd hiso x _ _
    _ ≤ ENNReal.ofReal (|c 0| * N 0) + ENNReal.ofReal (|c 1| * N 1) :=
        add_le_add (orbit_move_le g Φ h0 hadd hiso K hK hint x (b 0) (c 0))
          (orbit_move_le g Φ h0 hadd hiso K hK hint x (b 1) (c 1))
    _ = ENNReal.ofReal (|c 0| * N 0 + |c 1| * N 1) :=
        (ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hN 0))
          (mul_nonneg (abs_nonneg _) (hN 1))).symm
    _ ≤ ENNReal.ofReal ((A 0 + A 1 + (B 0 + B 1) * D) * ‖v‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

end RicciFlow.Bamler.Structure
