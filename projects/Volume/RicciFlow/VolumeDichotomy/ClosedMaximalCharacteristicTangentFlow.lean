/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalClock

/-! # Restarting tangent vectors and preserving the physical clock on maximal flow domains -/
noncomputable section
open Function Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

private theorem fixed_time_characteristic_regular
    (Z : (p : M) → TangentSpace I p)
    (sm : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (p : M) {r : ℝ} (alive : r ∈ maximalIntegralCurveInterval Z p) :
    (∀ᶠ y in 𝓝 p, r ∈ maximalIntegralCurveInterval Z y) ∧
      ContMDiffAt I I ∞ (fun y => maximalIntegralCurve Z y r) p := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain (sm.of_le (by simp))
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) sm
  have onFlow : (p,r) ∈ TauCeti.maximalIntegralCurveFlowDomain Z := alive
  have ins : ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun y : M => (y,r)) :=
    contMDiff_id.prodMk contMDiff_const
  exact ⟨ins.continuous.continuousAt (op.mem_nhds onFlow),
    (joint.contMDiffAt (op.mem_nhds onFlow)).comp p (ins p)⟩

/-- Restarting a surviving maximal trajectory also restarts the spatial differential
of its endpoint map. Both derivatives are taken on open neighborhoods of the initial
point even when other trajectories disappear before the same endpoint. -/
theorem maximal_characteristic_tangent_restart
    (Z : (p : M) → TangentSpace I p)
    (sm : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (x : M) {r s : ℝ} (hr : r ∈ maximalIntegralCurveInterval Z x)
    (hs : s ∈ maximalIntegralCurveInterval Z x) (v : TangentSpace I x) :
    let Φ (q : ℝ) (y : M) := maximalIntegralCurve Z y q
    mfderiv I I (Φ s) x v =
      mfderiv I I (Φ (s-r)) (Φ r x) (mfderiv I I (Φ r) x v) := by
  intro Φ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have one := sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have ar := fixed_time_characteristic_regular Z sm x hr
  have atS := fixed_time_characteristic_regular Z sm x hs
  have eqn (y : M) (h : r ∈ maximalIntegralCurveInterval Z y)
      (k : s ∈ maximalIntegralCurveInterval Z y) : Φ s y = Φ (s-r) (Φ r y) := by
    have total : r+(s-r) = s := by ring
    have law := TauCeti.maximalIntegralCurve_add (s := s-r) one h (total.symm ▸ k)
    simpa only [total] using law
  have localEq : Φ s =ᶠ[𝓝 x] Φ (s-r) ∘ Φ r := by
    filter_upwards [ar.1,atS.1] with y hy ky using eqn y hy ky
  have restarted : s-r ∈ maximalIntegralCurveInterval Z (Φ r x) :=
    (TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff one hr).mpr
      (by rw [show r+(s-r)=s by ring]; exact hs)
  have endMap := fixed_time_characteristic_regular Z sm (Φ r x) restarted
  rw [localEq.mfderiv_eq,mfderiv_comp x (endMap.2.mdifferentiableAt (by simp))
    (ar.2.mdifferentiableAt (by simp))]
  rfl

/-- The tangent flow preserves the differential of a unit-speed physical clock, so
vertical vectors stay tangent to their evolving original clock fibers. -/
theorem maximal_characteristic_preserves_clock_differential
    (Z : (p : M) → TangentSpace I p)
    (sm : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I M)))
    (τ : M → ℝ) (sτ : ContMDiff I 𝓘(ℝ) ∞ τ) (unit : ∀ p, mvfderiv I τ p (Z p) = 1)
    (x : M) {r : ℝ} (alive : r ∈ maximalIntegralCurveInterval Z x) (v : TangentSpace I x) :
    let f (y : M) := maximalIntegralCurve Z y r
    mvfderiv I τ (f x) (mfderiv I I f x v) = mvfderiv I τ x v := by
  intro f
  have regular := fixed_time_characteristic_regular Z sm x alive
  have near : τ ∘ f =ᶠ[𝓝 x] fun y => τ y + r := by
    filter_upwards [regular.1] with y hy
    exact maximal_characteristic_physical_clock Z sm τ sτ unit y hy
  rw [← mvfderiv_comp_apply x (sτ.mdifferentiableAt (by simp))
    (regular.2.mdifferentiableAt (by simp))]
  have same : mvfderiv I (τ ∘ f) x v = mvfderiv I (fun y => τ y + r) x v := by
    change mfderiv I 𝓘(ℝ) (τ ∘ f) x v = mfderiv I 𝓘(ℝ) (fun y => τ y + r) x v
    rw [near.mfderiv_eq]
    rfl
  rw [same,mvfderiv_fun_add (sτ.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,add_zero]

end RicciFlow.VolumeDichotomy
