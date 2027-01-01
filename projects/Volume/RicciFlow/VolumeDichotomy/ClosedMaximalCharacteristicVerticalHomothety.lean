/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMaximalCharacteristicTangentFlow

/-! # Propagation of the spatial metric scaling over the entire surviving characteristic -/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A local age-scaled metric identity on vertical vectors propagates along every
maximal characteristic for its entire interval of existence. The local time range
may depend on the point and on both tangent vectors. -/
theorem maximal_characteristic_vertical_metric_scaling_of_local
    (Z : (p : M) → TangentSpace I p)
    (sm : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (τ : M → ℝ) (sτ : ContMDiff I 𝓘(ℝ) ∞ τ) (unit : ∀ p, mvfderiv I τ p (Z p) = 1)
    (past : ∀ p, τ p < 0) (G : SmoothRiemannianMetric I M) :
    let Φ (t : ℝ) (p : M) := maximalIntegralCurve Z p t
    let J (t : ℝ) (p : M) := mfderiv I I (Φ t) p
    let B (p : M) (v w : TangentSpace I p) := G.inner p v w / (-τ p)
    (∀ (p : M) (v w : TangentSpace I p), mvfderiv I τ p v = 0 → mvfderiv I τ p w = 0 →
      ∀ᶠ t in 𝓝 (0 : ℝ), B (Φ t p) (J t p v) (J t p w) = B p v w) →
    ∀ (p : M) (v w : TangentSpace I p), mvfderiv I τ p v = 0 → mvfderiv I τ p w = 0 →
      ∀ r ∈ maximalIntegralCurveInterval Z p,
        G.inner (Φ r p) (J r p v) (J r p w) = (-τ (Φ r p))/(-τ p) * G.inner p v w := by
  intro Φ J B short p v w hv hw r hr
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have one := sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  let T := maximalIntegralCurveInterval Z p
  let H (t : ℝ) := B (Φ t p) (J t p v) (J t p w)
  have samePair {x y : M} (eqxy : x = y) (u z : TangentSpace I x) (v w : TangentSpace I y)
      (uv : u = v) (zw : z = w) : B x u z = B y v w := by
    subst y
    rw [uv,zw]
  have restart (a : ℝ) (ha : a ∈ T) : H =ᶠ[𝓝 a] fun _ => H a := by
    let x := Φ a p
    let V := J a p v
    let W := J a p w
    have vv : mvfderiv I τ x V = 0 :=
      (maximal_characteristic_preserves_clock_differential Z sm τ sτ unit p ha v).trans hv
    have vw : mvfderiv I τ x W = 0 :=
      (maximal_characteristic_preserves_clock_differential Z sm τ sτ unit p ha w).trans hw
    have shift : Tendsto (fun t : ℝ => t-a) (𝓝 a) (𝓝 0) := by
      have cont : ContinuousAt (fun t : ℝ => t-a) a := continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using cont.tendsto
    filter_upwards [shift.eventually (short x V W vv vw),
      isOpen_maximalIntegralCurveInterval.mem_nhds ha] with t eq ht
    have total : a+(t-a) = t := by ring
    have flow := TauCeti.maximalIntegralCurve_add (s := t-a) one ha (total.symm ▸ ht)
    rw [total] at flow
    change Φ t p = Φ (t-a) x at flow
    have tv := maximal_characteristic_tangent_restart Z sm p ha ht v
    have tw := maximal_characteristic_tangent_restart Z sm p ha ht w
    change J t p v = J (t-a) x V at tv
    change J t p w = J (t-a) x W at tw
    change B (Φ t p) (J t p v) (J t p w) = B x V W
    calc
      _ = B (Φ (t-a) x) (J (t-a) x V) (J (t-a) x W) :=
        samePair flow _ _ _ _ tv tw
      _ = _ := eq
  have zero := zero_mem_maximalIntegralCurveInterval (one p)
  have dh (q : ℝ) (hq : q ∈ T) : HasDerivAt H 0 q :=
    (hasDerivAt_const q (H q)).congr_of_eventuallyEq (restart q hq)
  have same := isOpen_maximalIntegralCurveInterval.is_const_of_deriv_eq_zero
    isPreconnected_maximalIntegralCurveInterval
    (fun q hq => (dh q hq).differentiableAt.differentiableWithinAt) (fun q hq => (dh q hq).deriv)
    hr zero
  have identity : Φ 0 = id := funext fun y =>
    maximalIntegralCurve_zero (zero_mem_maximalIntegralCurveInterval (one y))
  have atZero : H 0 = B p v w := by
    dsimp only [H,J]
    rw [identity,mfderiv_id]
    rfl
  have eq := same.trans atZero
  change G.inner (Φ r p) (J r p v) (J r p w) / (-τ (Φ r p)) = G.inner p v w / (-τ p) at eq
  rw [div_eq_iff (neg_ne_zero.mpr (past _).ne)] at eq
  rw [eq]
  ring

end RicciFlow.VolumeDichotomy
