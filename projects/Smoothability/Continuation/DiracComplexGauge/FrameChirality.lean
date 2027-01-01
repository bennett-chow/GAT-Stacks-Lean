import Continuation.DiracComplexGauge.ChartChirality

/-! Chirality of the same actual transport frame, in both directions. -/
noncomputable section
open Bundle Filter TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem projection_difference (w : S) :
    (positiveChiralProjection w : S) - (negativeChiralProjection w : S) = chirality *ᵥ w := by
  rw [positiveChiralProjection_coe, negativeChiralProjection_coe, chirality_mulVec]
  ext i
  fin_cases i <;> simp

/-- The actual frame of a transport preserving the original two chiral projections
intertwines chirality, as does its inverse. Only continuity of the base parametrization
is needed. -/
theorem spinor_transport_frame_chirality {V : Type*} [TopologicalSpace V]
    (p : M) {f : V → M} {x : V} (hf : ContinuousAt f x)
    (he : f x ∈ s.smoothFrameLiftCover.cover p)
    (R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (P : V → S ≃L[ℝ] S)
    (hcoord : (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 x]
      (fun v => ((s.spinorConnectionChart p).continuousLinearMapAt ℝ (f v)).comp
        (((R (f v)).restrictScalars ℝ).comp ((s.spinorConnectionChart p).symmL ℝ p))))
    (hplus : ∀ᶠ v in 𝓝 x, ∀ u : s.spinorCore.Fiber p,
      R (f v) (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨p, u⟩)).2 =
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨f v, R (f v) u⟩)).2)
    (hminus : ∀ᶠ v in 𝓝 x, ∀ u : s.spinorCore.Fiber p,
      R (f v) (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨p, u⟩)).2 =
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨f v, R (f v) u⟩)).2) :
    ∀ᶠ v in 𝓝 x, ∀ u : S,
      P v (chirality *ᵥ u) = chirality *ᵥ P v u ∧
      (P v).symm (chirality *ᵥ u) = chirality *ᵥ (P v).symm u := by
  let e := s.spinorConnectionChart p
  have hevent : ∀ᶠ v in 𝓝 x, f v ∈ e.baseSet :=
    hf.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  filter_upwards [hcoord, hplus, hminus, hevent] with v hv hp hn hev
  have hR (u : S) : R (f v) (chirality *ᵥ u) = chirality *ᵥ R (f v) u := by
    let T : S →L[ℂ] S := R (f v)
    have hP : T (positiveChiralProjection u : S) = (positiveChiralProjection (T u) : S) := hp u
    have hN : T (negativeChiralProjection u : S) = (negativeChiralProjection (T u) : S) := hn u
    change T (chirality *ᵥ u) = chirality *ᵥ T u
    rw [← projection_difference u, map_sub, hP, hN, projection_difference]
  have hval (u : S) : P v u = e.continuousLinearMapAt ℝ (f v) (R (f v) (e.symmL ℝ p u)) :=
    congrArg (fun T : S →L[ℝ] S => T u) hv
  have hcomm (u : S) : P v (chirality *ᵥ u) = chirality *ᵥ P v u := by
    exact (hval (chirality *ᵥ u)).trans
      ((congrArg (fun w : S => e.continuousLinearMapAt ℝ (f v) (R (f v) w))
        (s.spinorConnectionChart_symm_chirality p p
          (s.smoothFrameLiftCover.mem_cover p) u)).trans
        ((congrArg (fun w : S => e.continuousLinearMapAt ℝ (f v) w)
          (hR (e.symmL ℝ p u))).trans
          ((s.spinorConnectionChart_chirality p (f v) hev
            (R (f v) (e.symmL ℝ p u))).trans
            (congrArg (fun w : S => chirality *ᵥ w) (hval u).symm))))
  intro u
  refine ⟨hcomm u, ?_⟩
  apply (P v).injective
  rw [(P v).apply_symm_apply, hcomm, (P v).apply_symm_apply]

end Smoothability.TangentSpinLift
