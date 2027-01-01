/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.PlaneJacobian
import RicciFlow.MeasureTheory.TangentialDivergence
import RicciFlow.MeasureTheory.AreaMultiplierRemainder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! # First variation of a varifold under a linear deformation field

Source: Differential Geometry Stacks Project, Geometric Measure Theory,
`plane-jacobian#theorem` (the first-variation formula `δV(X) = ∫ div_S DX dV`).

**Setting.** Let `E` be a finite-dimensional real inner product space. A varifold is described
through a finite measure space `(Ω, V)` with a measurable point map `x : Ω → E` and a field of
`m`-dimensional planes `P : Ω → Submodule ℝ E` whose orthogonal projections `ω ↦ π_{P ω}` are
measurable (for the varifold itself, `Ω` is the Grassmann bundle and `x`, `P` are the two
projections). Let `A : E → (E →L[ℝ] E)` be continuous with `‖A y‖ ≤ K` for all `y`; for a `C¹`
vector field `X` with compact support, `A = DX`. Push the varifold forward by
`φ_s(y) = y + s X(y)`: the mass changes by
`Δ(s) = ∫ (J_{P ω}(1 + s A(x ω)) - 1) dV(ω)`, where `J_P(L) = normDet(L ∘ ι_P)` is the
`m`-dimensional Jacobian of `L` along `P` (`PlaneJacobian.planeJacobian`).

**Theorem.** `Δ` is differentiable at `s = 0` and
`Δ'(0) = ∫ div_{P ω} A(x ω) dV(ω)`, where `div_P B = ∑ᵢ ⟨eᵢ, B eᵢ⟩` (any orthonormal basis `e`
of `P`) is the tangential divergence. It is the trace over `P`, not over `E`.

*Proof.* (1) Pointwise, uniformly in the plane: by `AreaMultiplier.normDet_remainder` there are
`s₀ > 0` and `C`, depending only on `m` and `K`, with `|J_P(1 + sB) - 1| ≤ C|s|` and
`|J_P(1 + sB) - 1 - s div_P B| ≤ C s²` for all `|s| ≤ s₀`, all `m`-planes `P` and all `‖B‖ ≤ K`
(`planeJacobian_remainder`). (2) Measurability: `J_P(L) = √det(π_P L*L π_P + 1 - π_P)` is jointly
continuous in `(π_P, L)` and `div_P B = tr(π_P B)` is continuous in `(π_P, B)`. Integrability
follows from the bounds `|J - 1| ≤ C|s|` and `|div_P B| ≤ C s₀ + C` on a finite measure.
(3) Integrating (1), `|Δ(s) - s ∫ div| ≤ C s² V(Ω)` for `|s| ≤ s₀`, so the difference quotient
tends to `∫ div`. Finiteness of `V` is used in (2) and (3): for `m ≥ 1`, `A = 1` and
`0 < s < 1` the integrand is the positive constant `(1 + s)^m - 1`, hence is not integrable if
`V(Ω) = ∞`. (For unrestricted real `s` the Jacobian is `|1 + s|^m`; for `m = 0` the integrand
vanishes identically, even for infinite mass.) The locally finite geometric version also needs
the measure localized to where `DX` can be nonzero for a compactly supported variation.
-/

namespace RicciFlow.MeasureTheory.VarifoldFirstVariation

open _root_.MeasureTheory PlaneJacobian TangentialDivergence Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The map `(Q, B) ↦ tr(Q ∘ B)` on pairs of operators of `E` is continuous: composition is
continuous and the trace is a linear functional on a finite-dimensional space. -/
theorem continuous_trace_comp :
    Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      LinearMap.trace ℝ E ((p.1 ∘L p.2 : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
  (LinearMap.continuous_of_finiteDimensional
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)).comp
    (continuous_fst.clm_comp continuous_snd)

/-- The tangential divergence of an operator `B` along `S` is `tr(π_S ∘ B)`, the trace over all
of `E` of `B` followed by the orthogonal projection `π_S : E → E` onto `S`. -/
theorem tangentialDivergence_eq_trace_comp (S : Submodule ℝ E) (B : E →L[ℝ] E) :
    tangentialDivergence S (B : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E ((S.starProjection ∘L B : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
  tangentialDivergence_eq_trace_starProjection S B

/-- **Uniform remainder for the plane Jacobian.** For each dimension `m` and bound `K` there are
`s₀ > 0` and `C` such that for every `m`-dimensional subspace `S` of `E`, every operator `B` with
`‖B‖ ≤ K` and every `|s| ≤ s₀`,
`|J_S(1 + sB) - 1| ≤ C|s|` and `|J_S(1 + sB) - 1 - s div_S B| ≤ C s²`.
The constants are chosen before `S` and `B`. This is `AreaMultiplier.normDet_remainder` with the
basis sum `∑ᵢ ⟨eᵢ, B eᵢ⟩` identified with `div_S B` through an orthonormal basis of `S` indexed
by `Fin m` (this uses `dim S = m`); `‖B‖ ≤ K` gives `‖B v‖ ≤ K‖v‖`. -/
theorem planeJacobian_remainder (m : ℕ) (K : ℝ) : ∃ s₀ > (0 : ℝ), ∃ C : ℝ,
    ∀ (S : Submodule ℝ E) (B : E →L[ℝ] E), Module.finrank ℝ S = m → ‖B‖ ≤ K →
      ∀ s : ℝ, |s| ≤ s₀ →
        |planeJacobian S (1 + s • B) - 1| ≤ C * |s| ∧
        |planeJacobian S (1 + s • B) - 1 - s * tangentialDivergence S (B : E →ₗ[ℝ] E)|
          ≤ C * s ^ 2 := by
  obtain ⟨s₀, hs₀, C, hC⟩ := AreaMultiplier.normDet_remainder m K
  refine ⟨s₀, hs₀, C, fun S B hS hB s hs => ?_⟩
  let e : OrthonormalBasis (Fin m) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hS)
  have hBv : ∀ v : E, ‖(B : E →ₗ[ℝ] E) v‖ ≤ K * ‖v‖ := fun v => B.le_of_opNorm_le hB v
  have h := hC S e (B : E →ₗ[ℝ] E) hBv s hs
  rw [tangentialDivergence_eq_sum_inner S _ e]
  exact h

/-- **First variation of a varifold** (`plane-jacobian#theorem`). Let `V` be a finite measure on
`Ω`, `x : Ω → E` measurable, `P ω` an `m`-dimensional subspace for each `ω` with
`ω ↦ π_{P ω}` measurable, and `A : E → (E →L[ℝ] E)` continuous with `‖A y‖ ≤ K`. Then the mass
change `Δ(s) = ∫ (J_{P ω}(1 + s A(x ω)) - 1) dV` has derivative
`Δ'(0) = ∫ div_{P ω} A(x ω) dV` at `s = 0`.

`dim P ω = m` and `‖A‖ ≤ K` make the second-order remainder uniform (`planeJacobian_remainder`);
measurability of `x`, of `π_P` and continuity of `A` make both integrands measurable; finiteness
of `V` makes them integrable and turns the pointwise `C s²` bound into `C s² V(Ω)`. -/
theorem hasDerivAt_integral_planeJacobian [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (V : Measure Ω) [IsFiniteMeasure V] (m : ℕ) (x : Ω → E)
    (P : Ω → Submodule ℝ E) (A : E → E →L[ℝ] E) (K : ℝ) (hx : Measurable x)
    (hPm : ∀ ω, Module.finrank ℝ (P ω) = m)
    (hP : Measurable fun ω => (P ω).starProjection) (hA : Continuous A)
    (hK : ∀ y, ‖A y‖ ≤ K) :
    HasDerivAt (fun s : ℝ => ∫ ω, (planeJacobian (P ω) (1 + s • A (x ω)) - 1) ∂V)
      (∫ ω, tangentialDivergence (P ω) (A (x ω) : E →ₗ[ℝ] E) ∂V) 0 := by
  obtain ⟨s₀, hs₀, C, hC⟩ := planeJacobian_remainder (E := E) m K
  have hrem := fun ω s (hs : |s| ≤ s₀) => hC (P ω) (A (x ω)) (hPm ω) (hK _) s hs
  -- measurability of the two integrands
  have hf : ∀ s : ℝ, Measurable fun ω => planeJacobian (P ω) (1 + s • A (x ω)) - 1 := by
    intro s
    have hB : Measurable fun ω => (1 : E →L[ℝ] E) + s • A (x ω) :=
      (Continuous.measurable (f := fun y => (1 : E →L[ℝ] E) + s • A y) (by fun_prop)).comp hx
    have h := continuous_projJacobian.measurable.comp (hP.prodMk hB)
    simp only [planeJacobian_eq_projJacobian]
    exact h.sub_const 1
  have hg : Measurable fun ω => tangentialDivergence (P ω) (A (x ω) : E →ₗ[ℝ] E) := by
    simp only [tangentialDivergence_eq_trace_comp]
    exact continuous_trace_comp.measurable.comp (hP.prodMk (hA.measurable.comp hx))
  -- integrability: `|div| ≤ C s₀ + C` from the two bounds at `s = s₀`
  have hgb : ∀ ω, ‖tangentialDivergence (P ω) (A (x ω) : E →ₗ[ℝ] E)‖ ≤ C * s₀ + C := by
    intro ω
    obtain ⟨h1, h2⟩ := hrem ω s₀ (abs_of_pos hs₀).le
    set d := tangentialDivergence (P ω) (A (x ω) : E →ₗ[ℝ] E)
    set J := planeJacobian (P ω) (1 + s₀ • A (x ω))
    rw [abs_of_pos hs₀] at h1
    have h3 : |s₀ * d| ≤ C * s₀ ^ 2 + C * s₀ := by
      have := abs_sub (J - 1) (J - 1 - s₀ * d)
      rw [show J - 1 - (J - 1 - s₀ * d) = s₀ * d by ring] at this
      linarith
    rw [abs_mul, abs_of_pos hs₀] at h3
    rw [Real.norm_eq_abs]
    have : s₀ * |d| ≤ s₀ * (C * s₀ + C) := by nlinarith
    exact le_of_mul_le_mul_left this hs₀
  have hgi : Integrable (fun ω => tangentialDivergence (P ω) (A (x ω) : E →ₗ[ℝ] E)) V :=
    Integrable.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall hgb)
  have hfi : ∀ s, |s| ≤ s₀ →
      Integrable (fun ω => planeJacobian (P ω) (1 + s • A (x ω)) - 1) V := fun s hs =>
    Integrable.of_bound (hf s).aestronglyMeasurable (C * |s|)
      (Eventually.of_forall fun ω => (hrem ω s hs).1)
  -- the estimate `|Δ(s) - s ∫ div| ≤ C s² V(Ω)`
  rw [hasDerivAt_iff_isLittleO]
  have h0 : (∫ ω, (planeJacobian (P ω) (1 + (0 : ℝ) • A (x ω)) - 1) ∂V) = 0 := by
    simp [planeJacobian_one]
  simp only [h0, sub_zero, smul_eq_mul]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (C * V.real Set.univ) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hs₀] with s hs
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
  rw [← integral_const_mul, ← integral_sub (hfi s hs) (hgi.const_mul s)]
  have := norm_integral_le_of_norm_le_const (μ := V) (f := fun ω =>
    planeJacobian (P ω) (1 + s • A (x ω)) - 1 - s * tangentialDivergence (P ω) (A (x ω)))
    (Eventually.of_forall fun ω => (hrem ω s hs).2)
  rw [Real.norm_eq_abs (s ^ 2), abs_of_nonneg (sq_nonneg s)]
  calc _ ≤ _ := this
    _ = _ := by ring

end RicciFlow.MeasureTheory.VarifoldFirstVariation
