/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.ENNRealLipschitzGlobalization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Uniform squared-time control across zero regions

A continuous extended radius on an actual real interval inherits one global squared-time
constant from relative local comparisons on an open set, when it vanishes off that set.
The length-space globalization supplies the zero-boundary argument. Positive rescaling
and a closed-order limit preserve the exact constant, including zero. Infinity propagates
before conversion to finite real squares. The affine supports are temporal and oriented;
no derivative of the radius or spatial supporting function is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal ContDiff

private theorem interval_isLengthSpace {J : Set ℝ} (hJ : J.OrdConnected) :
    IsLengthSpace J := by
  refine isLengthSpace_iff.mpr fun x y R hR => ?_
  have hmem (t : unitInterval) : (x : ℝ) + (t : ℝ) * ((y : ℝ) - x) ∈ J := by
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
    · apply hJ.out x.2 y.2
      constructor
      · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hxy)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hxy)]
    · apply hJ.out y.2 x.2
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hyx)]
      · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hyx)]
  let γ : Path x y := {
    toFun := fun t => ⟨(x : ℝ) + (t : ℝ) * ((y : ℝ) - x), hmem t⟩
    continuous_toFun := by fun_prop
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  have hγ : LipschitzWith (nnnorm ((y : ℝ) - x)) γ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist ((x : ℝ) + (a : ℝ) * ((y : ℝ) - x))
      ((x : ℝ) + (b : ℝ) * ((y : ℝ) - x)) ≤ _
    rw [dist_add_left, Real.dist_eq, ← sub_mul, abs_mul, coe_nnnorm,
      Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq, mul_comm]
  refine ⟨γ, (γ.eLength_le_of_lipschitzWith hγ).trans_lt ?_⟩
  have hR' : edist (x : ℝ) (y : ℝ) < R := hR
  rwa [edist_comm, edist_nndist, nndist_eq_nnnorm] at hR'

private theorem ennreal_le_add_mul_edist_of_local
    {X : Type*} [PseudoMetricSpace X] (hX : IsLengthSpace X)
    {q : X → ℝ≥0∞} (hq : Continuous q) {C : ℝ≥0}
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, q x ≤ q y + (C : ℝ≥0∞) * edist x y)
    (x y : X) : q x ≤ q y + (C : ℝ≥0∞) * edist x y := by
  have hpos (D : ℝ) (hCD : (C : ℝ) < D) :
      q x ≤ q y + ENNReal.ofReal D * edist x y := by
    have hD : 0 < D := C.coe_nonneg.trans_lt hCD
    have hD0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD).ne'
    let f : X → ℝ≥0∞ := fun z => q z / ENNReal.ofReal D
    have hf : Continuous f := (ENNReal.continuous_div_const _ hD0).comp hq
    have hloc : ∀ a, 0 < f a → ∀ᶠ b in 𝓝 a, f a ≤ f b + edist a b := by
      intro a _
      filter_upwards [hl a] with b hab
      apply (ENNReal.div_le_iff hD0 ENNReal.ofReal_ne_top).mpr
      change q a ≤ (q b / ENNReal.ofReal D + edist a b) * ENNReal.ofReal D
      rw [add_mul, ENNReal.div_mul_cancel hD0 ENNReal.ofReal_ne_top, mul_comm (edist a b)]
      apply hab.trans
      gcongr
      exact (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hCD.le)
    have hh := (ENNReal.div_le_iff hD0 ENNReal.ofReal_ne_top).mp
      (hX.ennreal_le_add_edist_of_locally_le hf hloc x y)
    change q x ≤ (q y / ENNReal.ofReal D + edist x y) * ENNReal.ofReal D at hh
    simpa only [add_mul, ENNReal.div_mul_cancel hD0 ENNReal.ofReal_ne_top,
      mul_comm (edist x y)] using hh
  have hcont : Continuous (fun D : ℝ => q y + ENNReal.ofReal D * edist x y) :=
    continuous_const.add ((ENNReal.continuous_mul_const (edist_ne_top x y)).comp
      ENNReal.continuous_ofReal)
  have hev : ∀ᶠ D in 𝓝[>] (C : ℝ), q x ≤ q y + ENNReal.ofReal D * edist x y := by
    filter_upwards [self_mem_nhdsWithin] with D hD
    exact hpos D hD
  have hh := ge_of_tendsto (hcont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (C : ℝ) ≤ 𝓝 (C : ℝ))) hev
  simpa only [ENNReal.ofReal_coe_nnreal] using hh

namespace Set.OrdConnected

/-- A uniform local squared-time comparison patches across every zero region of an interval. -/
theorem ennreal_sq_le_add_of_locally_le
    {J : Set ℝ} (hJ : J.OrdConnected) {r : J → ℝ≥0∞} (hr : Continuous r)
    {O : Set J} (hO : IsOpen O) (hzero : ∀ t, t ∉ O → r t = 0) {C : ℝ≥0}
    (hlocal : ∀ t ∈ O, ∀ᶠ s in 𝓝[O] t,
      r t ^ (2 : ℕ) ≤ r s ^ (2 : ℕ) + (C : ℝ≥0∞) * edist t s)
    (s t : J) : r s ^ (2 : ℕ) ≤ r t ^ (2 : ℕ) + (C : ℝ≥0∞) * edist s t := by
  apply ennreal_le_add_mul_edist_of_local (q := fun t => r t ^ (2 : ℕ))
    (interval_isLengthSpace hJ) ((ENNReal.continuous_pow 2).comp hr)
  intro a
  by_cases ha : a ∈ O
  · simpa only [hO.nhdsWithin_eq ha] using hlocal a ha
  · exact Eventually.of_forall fun b => by
      simp only [hzero a ha, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact bot_le


/-- Infinity propagates before finite conversion; finite squares obey the same global constant
and have explicit oriented temporal supports at every admitted point, including endpoints. -/
theorem ennreal_sq_time_control_of_locally_le
    {J : Set ℝ} (hJ : J.OrdConnected) {r : J → ℝ≥0∞} (hr : Continuous r)
    {O : Set J} (hO : IsOpen O) (hzero : ∀ t, t ∉ O → r t = 0) {C : ℝ≥0}
    (hlocal : ∀ t ∈ O, ∀ᶠ s in 𝓝[O] t,
      r t ^ (2 : ℕ) ≤ r s ^ (2 : ℕ) + (C : ℝ≥0∞) * edist t s) :
    (∀ s t : J, r s = ⊤ ↔ r t = ⊤) ∧
    ∀ s : J, r s ≠ ⊤ →
      (∀ t : J, r t ≠ ⊤) ∧
      LipschitzWith C (fun t : J => (r t).toReal ^ (2 : ℕ)) ∧
      (∀ a b : J,
        |(r b).toReal ^ (2 : ℕ) - (r a).toReal ^ (2 : ℕ)| ≤
          (C : ℝ) * |(b : ℝ) - (a : ℝ)|) ∧
      ∀ a : J,
        let minus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) - (C : ℝ) * (t - a)
        let plus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) + (C : ℝ) * (t - a)
        ContDiff ℝ ∞ minus ∧ ContDiff ℝ ∞ plus ∧
        minus a = (r a).toReal ^ (2 : ℕ) ∧ plus a = (r a).toReal ^ (2 : ℕ) ∧
        HasDerivAt minus (-(C : ℝ)) a ∧ HasDerivAt plus (C : ℝ) a ∧
        (∀ t : J, t ≤ a → plus t ≤ (r t).toReal ^ (2 : ℕ) ∧
          (r t).toReal ^ (2 : ℕ) ≤ minus t) ∧
        (∀ t : J, a ≤ t → minus t ≤ (r t).toReal ^ (2 : ℕ) ∧
          (r t).toReal ^ (2 : ℕ) ≤ plus t)
 := by
  have hcmp := hJ.ennreal_sq_le_add_of_locally_le hr hO hzero hlocal
  have herr (a b : J) : (C : ℝ≥0∞) * edist a b ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top a b)
  have hprop (a b : J) (ha : r a = ⊤) : r b = ⊤ := by
    by_contra hb
    have hh := hcmp a b
    rw [ha, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hb, herr a b⟩) (top_le_iff.mp hh)
  have htop (a b : J) : r a = ⊤ ↔ r b = ⊤ := ⟨hprop a b, hprop b a⟩
  refine ⟨htop, ?_⟩
  intro s hs
  have hfinite (t : J) : r t ≠ ⊤ := fun ht => hs ((htop s t).mpr ht)
  have hreal (a b : J) : (r a).toReal ^ (2 : ℕ) ≤
      (r b).toReal ^ (2 : ℕ) + (C : ℝ) * |(a : ℝ) - b| := by
    have hh := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (hfinite b), herr a b⟩) (hcmp a b)
    simpa only [ENNReal.toReal_add (ENNReal.pow_ne_top (hfinite b)) (herr a b),
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist,
      Subtype.dist_eq, Real.dist_eq] using hh
  have hinc (a b : J) : |(r b).toReal ^ (2 : ℕ) - (r a).toReal ^ (2 : ℕ)| ≤
      (C : ℝ) * |(b : ℝ) - a| := by
    have hab := hreal a b
    have hba := hreal b a
    rw [abs_sub_comm (a : ℝ) (b : ℝ)] at hab
    exact abs_le.mpr ⟨by linarith only [hab], by linarith only [hba]⟩
  refine ⟨hfinite, ?_, hinc, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq, Subtype.dist_eq] using hinc b a
  · intro a minus plus
    refine ⟨by fun_prop, by fun_prop, by simp [minus], by simp [plus], ?_, ?_, ?_, ?_⟩
    · simpa only [minus, id_eq, mul_one] using
        ((((hasDerivAt_id (a : ℝ)).sub_const (a : ℝ)).const_mul (C : ℝ)).const_sub
          ((r a).toReal ^ (2 : ℕ)))
    · simpa only [plus, id_eq, mul_one] using
        ((((hasDerivAt_id (a : ℝ)).sub_const (a : ℝ)).const_mul (C : ℝ)).const_add
          ((r a).toReal ^ (2 : ℕ)))
    · intro t ht
      have hh := abs_le.mp (hinc a t)
      rw [abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ a from ht))] at hh
      dsimp only [minus, plus]
      constructor <;> linarith only [hh.1, hh.2]
    · intro t ht
      have hh := abs_le.mp (hinc a t)
      rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ t from ht))] at hh
      dsimp only [minus, plus]
      constructor <;> linarith only [hh.1, hh.2]

end Set.OrdConnected
