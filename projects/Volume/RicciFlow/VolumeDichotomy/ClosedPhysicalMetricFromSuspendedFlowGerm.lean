/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricOnEmbeddedChartGerm
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalClock

/-! # Physical metric scaling from the actual suspended endpoint germ -/
noncomputable section
open Function Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M F K X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  {C : ModelWithCorners ℝ F K} [TopologicalSpace X] [ChartedSpace K X]
  [IsManifold C ∞ X] [T2Space X] [BoundarylessManifold C X]

/-- A metric scaling for the actual spatial coordinate endpoint transfers to the
actual global maximal map, using only the same physical flow on a germ of initial
points. Both fixed-time coordinate inclusions are evaluated at the original times. -/
theorem physical_metric_scaling_of_suspended_flow_germ
    (G : SmoothRiemannianMetric C X) (g h : SmoothRiemannianMetric I M)
    (Z : (p : X) → TangentSpace C p)
    (sZ : ContMDiff C C.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle C X)))
    (Y : (p : ℝ × M) → TangentSpace ((𝓘(ℝ)).prod I) p)
    (sY : ContMDiff ((𝓘(ℝ)).prod I) ((𝓘(ℝ)).prod I).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle ((𝓘(ℝ)).prod I) (ℝ × M))))
    (clock : ∀ p, (Y p).1 = 1) (e : ℝ × M → X) (se : ContMDiff ((𝓘(ℝ)).prod I) C ∞ e)
    (s δ : ℝ) (x : M) {c : ℝ} :
    let i (q : ℝ) (y : M) := e (q,y)
    let Ψ (z : X) := maximalIntegralCurve Z z δ
    let ψ (y : M) := (maximalIntegralCurve Y (s,y) δ).2
    (∀ᶠ y in 𝓝 x, δ ∈ maximalIntegralCurveInterval Y (s,y) ∧
      δ ∈ maximalIntegralCurveInterval Z (i s y) ∧ Ψ (i s y) = e (maximalIntegralCurve Y (s,y) δ)) →
    (∀ v w, G.inner (i s x) (mfderiv I C (i s) x v) (mfderiv I C (i s) x w) = g.inner x v w) →
    (∀ v w, G.inner (i (s+δ) (ψ x)) (mfderiv I C (i (s+δ)) (ψ x) v)
      (mfderiv I C (i (s+δ)) (ψ x) w) = h.inner (ψ x) v w) →
    (∀ v w, h.inner (ψ x) (mfderiv I I ψ x v) (mfderiv I I ψ x w) = c * g.inner x v w) →
    ∀ v w, G.inner (Ψ (i s x)) (mfderiv C C Ψ (i s x) (mfderiv I C (i s) x v))
      (mfderiv C C Ψ (i s x) (mfderiv I C (i s) x w)) =
        c * G.inner (i s x) (mfderiv I C (i s) x v) (mfderiv I C (i s) x w) := by
  intro i Ψ ψ germ source target scale v w
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have oneY := sY.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have oneZ := sZ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have now := germ.self_of_nhds
  have ismooth (q : ℝ) : ContMDiff I C ∞ (i q) := se.comp (contMDiff_const.prodMk contMDiff_id)
  have needY := (TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) sY).contMDiffAt
    ((TauCeti.isOpen_maximalIntegralCurveFlowDomain oneY).mem_nhds
      (show ((s,x),δ) ∈ TauCeti.maximalIntegralCurveFlowDomain Y from now.1))
  have needZ := (TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) sZ).contMDiffAt
    ((TauCeti.isOpen_maximalIntegralCurveFlowDomain oneZ).mem_nhds
      (show (i s x,δ) ∈ TauCeti.maximalIntegralCurveFlowDomain Z from now.2.1))
  have globalSmooth : ContMDiffAt C C ∞ Ψ (i s x) :=
    needZ.comp (i s x) (contMDiffAt_id.prodMk contMDiffAt_const)
  have localSmooth : ContMDiffAt I I ∞ ψ x := contMDiffAt_snd.comp x
    (needY.comp x ((contMDiffAt_const.prodMk contMDiffAt_id).prodMk contMDiffAt_const))
  apply characteristic_metric_on_embedded_chart_germ G g h (i s) (i (s+δ)) Ψ ψ x
    ((ismooth s).mdifferentiableAt (by simp)) ((ismooth _).mdifferentiableAt (by simp))
    (globalSmooth.mdifferentiableAt (by simp)) (localSmooth.mdifferentiableAt (by simp))
    ?_ source target scale v w
  filter_upwards [germ] with y hy
  have atTime := maximal_suspended_characteristic_time Y oneY clock (s,y) hy.1
  exact hy.2.2.trans (congrArg e (Prod.ext atTime rfl))

end RicciFlow.VolumeDichotomy
