/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEllipticity
import OriginalDiscWindowSources

/-! # Two-sided growth on the projected sheets -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The sheet can be chosen separately at every point. The
constants are fixed before that choice. J is the projection
differential at the point in the chosen reference frame. -/
def nativeDiscTwoSidedContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    let m := Module.finrank ℝ E
    1 ≤ m → ∀ (p : ℕ) (a b C L d κ c F H P ρ δ : ℝ),
    0 < a → 0 ≤ C → 0 ≤ L → 0 < κ → c ∈ Ioc (0 : ℝ) 1 →
    0 ≤ F → 0 ≤ H → 0 < P → 0 < ρ → 0 ≤ δ →
    ∃ C₁ D₁ c₀ q₀ : ℝ, 0 < C₁ ∧ 0 ≤ D₁ ∧ 0 < c₀ ∧ 0 ≤ q₀ ∧
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X]
      (q : X → ℝ) (u : ℝ → X → ℝ) (y : X → E) (I : X → E → X) (f : X → ℝ → E → ℝ),
      nativeDiscSheetData q u y I f p b C L d κ c F →
      ∀ t ∈ Icc a b, ∀ x ell, u t x ≤ H * ell →
      ∀ (J : E →L[ℝ] E) (e : Module.Basis (Fin m) ℝ E) (g h : E →L[ℝ] E →L[ℝ] ℝ),
        Matrix.of (fun i j => h (e i) (e j)) = 1 →
        (∀ v w, g v w = g w v) → (∀ w, w ≠ 0 → 0 < g w w) →
        (∀ w, g w w = nativeDiscLevi (f x t) (y x) (J w)) →
        (∀ w, ‖J w‖ ^ 2 ≤ P * h w w) →
        ρ * Real.exp (-δ * ell) ≤ (Matrix.of (fun i j => g (e i) (e j))).det →
        ∀ w, c₀ * Real.exp (-q₀ * ell) * h w w ≤ g w w ∧
          g w w ≤ C₁ * Real.exp (D₁ * ell) * h w w

private theorem weight_after_delay (m : ℕ) (K A a t H ell u : ℝ)
    (hk : 0 < K) (ha : 0 < a) (hA : 0 ≤ A) (ht : a ≤ t)
    (hu : 1 ≤ u) (h : u ≤ H * ell) :
    Real.exp (Real.log K - m * Real.log t + A * (u + Real.log u)) ≤
      K / a ^ m * Real.exp (2 * A * H * ell) := by
  have hpos := ha.trans_le ht
  rw [← Real.log_pow, Real.exp_add, Real.exp_sub, Real.exp_log hk,
    Real.exp_log (pow_pos hpos m)]
  refine mul_le_mul (div_le_div_of_nonneg_left hk.le (pow_pos ha m)
    (pow_le_pow_left₀ ha.le ht m)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  have hl := Real.log_le_sub_one_of_pos (show 0 < u by linarith only [hu])
  calc
    _ ≤ A * (2 * (H * ell)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl, h]) hA
    _ = _ := by ring

private theorem on_sheet {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (q : X → ℝ) (u : ℝ → X → ℝ) (y : X → E) (I : X → E → X) (f : X → ℝ → E → ℝ)
    (p : ℕ) (b C L d κ c F K A : ℝ)
    (hk : 0 < κ) (hc : c ∈ Ioc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hs : nativeDiscSheetData q u y I f p b C L d κ c F)
    (hpar : let m := Module.finrank ℝ E
            nativeDiscParameters m p K A b (C * (L * m) ^ (m - 1)) (2 * F) d κ c)
    (t : ℝ) (ht : t ∈ Ioc 0 b) (x : X) :
    1 ≤ u t x ∧ ∀ w, nativeDiscLevi (f x t) (y x) w ≤
      4 * Real.exp (nativeDiscLogWeight u K (Module.finrank ℝ E) A t x) * ‖w‖ ^ 2 := by
  obtain ⟨hq, hpos, hcomp, huc, hu, hi, hbr, hd⟩ := hs
  let R := fun x => c * q x ^ p
  let m := Module.finrank ℝ E
  let V := fun r a (v : E) => nativeDiscMean (fun z : ℂ => f a r (y a + z • v)) - f a r (y a)
  obtain ⟨hv, h0, hb, hover⟩ := native_disc_area R y f b F hbr
  have hf := native_disc_family q V u m p K A b (C * (L * m) ^ (m - 1)) (2 * F) d κ c
    hk hc hpar hq hpos hcomp huc hu hv (fun r _ => h0 r)
    (fun r hr => hb r ⟨hr.1.le, hr.2⟩)
  refine ⟨hf.2.2.2.2.2.2.1 t ht x, ?_⟩
  exact (native_disc_projected R u y I f K A b (2 * F) C L d hf hL hpar.1
    (fun a => ⟨(hi a).1, (hi a).2.1⟩) hd (hover I hi) t ht x).2

/-- Fix all constants first. The projected upper comparison uses
the differential only at the selected center. Recover the lower
comparison there in the same real frame. -/
theorem native_disc_two_sided : nativeDiscTwoSidedContract := by
  intro E _ _ _ m hm p a b C L d κ c F H P ρ δ ha hC hL hk hc hF hH hP hρ hδ
  obtain ⟨K, A, hpar⟩ := (native_disc_constants m p b (C * (L * m) ^ (m - 1))
    (2 * F) d κ c hm (by positivity) (by positivity) hk hc.1).1
  have hK := hpar.1.2.1
  have hA : 0 ≤ A := by linarith only [hpar.1.2.2.1]
  let C₁ := 4 * (K / a ^ m) * P
  let D₁ := 2 * A * H
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  have hD₁ : 0 ≤ D₁ := by unfold D₁; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨C₁, D₁, ρ / (m * C₁) ^ (m - 1), δ + ((m - 1 : ℕ) : ℝ) * D₁,
    hC₁, hD₁, by positivity, by positivity, ?_⟩
  intro X _ _ q u y I f hs t ht x ell hel J e g h he hsym hpos hj hJ hdet
  obtain ⟨hu, hg⟩ := on_sheet q u y I f p b C L d κ c F K A hk hc hL hs hpar t
    ⟨ha.trans_le ht.1, ht.2⟩ x
  have hw := weight_after_delay m K A a t H ell (u t x) hK ha hA ht.1 hu hel
  have hup (w : E) : g w w ≤ C₁ * Real.exp (D₁ * ell) * h w w := by
    rw [hj]
    refine (hg (J w)).trans ?_
    calc
      _ ≤ 4 * (K / a ^ m * Real.exp (2 * A * H * ell)) * (P * h w w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) (hJ w)
          (sq_nonneg _) (by positivity)
      _ = _ := by unfold C₁ D₁; ring
  exact fun w => ⟨native_disc_ellipticity e g h hm he hsym hpos C₁ D₁ ρ δ ell
    hC₁ hρ hup hdet w, hup w⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_two_sided))

end DifferentialGeometry.PDE.RicciFlow
end
