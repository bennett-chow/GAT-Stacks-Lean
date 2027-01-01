import IndexTheory.Index.SplitSubmersionLevelSet
import IndexTheory.Index.CirclePhaseSlice
import Mathlib.Tactic.Linter

/-! Actual local equivariant level graphs, constructed by the ordinary inverse
function theorem. Invariant norm balls and inverse-chart uniqueness produce
equivariance; neither a graph nor an invariant chart is supplied as input. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.EquivariantImplicitGraph
open Set Filter Topology Metric
open SplitSubmersionLevelSet
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the actual equivariance identity at the fixed origin. -/
theorem fderiv_equivariant_at_zero {f : E → F}
    (hf : DifferentiableAt ℝ f 0)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x)) (z : Circle) (x : E) :
    fderiv ℝ f 0 (U z x) = V z (fderiv ℝ f 0 x) := by
  have hfz : HasFDerivAt f (fderiv ℝ f 0) (U z 0) := by
    simpa only [map_zero] using hf.hasFDerivAt
  have hleft := hfz.comp 0 (U z).toContinuousLinearEquiv.hasFDerivAt
  have hright := (V z).toContinuousLinearEquiv.hasFDerivAt.comp 0 hf.hasFDerivAt
  have hh : f ∘ (U z) = (V z) ∘ f := funext (heq z)
  rw [hh] at hleft
  exact congrArg (fun L : E →L[ℝ] F => L x) (hleft.unique hright)

/-- The actual derivative kernel inherits the isometric linear circle action. -/
def kernelAction (D : E →L[ℝ] F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hD : ∀ z x, D (U z x) = V z (D x)) (z : Circle) : D.ker →ₗᵢ[ℝ] D.ker where
  toFun x := ⟨U z x, by
    have hx : D (x : E) = 0 := x.property
    change D (U z x) = 0
    rw [hD, hx, map_zero]⟩
  map_add' x y := Subtype.ext ((U z).map_add x y)
  map_smul' r x := Subtype.ext ((U z).map_smul r x)
  norm_map' x := (U z).norm_map x

@[simp] theorem kernelAction_coe (D : E →L[ℝ] F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hD : ∀ z x, D (U z x) = V z (D x)) (z : Circle) (v : D.ker) :
    (kernelAction D U V hD z v : E) = U z v := rfl

/-- Compatibility of the right inverse makes the actual kernel projection equivariant. -/
theorem kernelProjection_equivariant (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hD : ∀ z x, D (U z x) = V z (D x))
    (hReq : ∀ z y, R (V z y) = U z (R y)) (z : Circle) (x : E) :
    kernelProjection D R hR (U z x) =
      kernelAction D U V hD z (kernelProjection D R hR x) := by
  apply Subtype.ext
  change U z x - R (D (U z x)) = U z (x - R (D x))
  rw [hD, hReq, map_sub]

/-- The ordinary IFT constructs an actual smooth local parametrization of the
zero locus. Equivariance is proved on an invariant parameter ball by uniqueness
inside an invariant ambient ball, not supplied as a chart hypothesis. -/
theorem exists_equivariant_parametrization [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ φ : (fderiv ℝ f 0).ker → E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      fderiv ℝ φ 0 = (fderiv ℝ f 0).ker.subtypeL ∧
      (∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v) = 0 ∧
        kernelProjection (fderiv ℝ f 0) R hR (φ v) = v) ∧
      (∀ x ∈ ball 0 δ, f x = 0 →
        φ (kernelProjection (fderiv ℝ f 0) R hR x) = x) ∧
      (∀ z (v : (fderiv ℝ f 0).ker), v ∈ ball 0 ε →
        φ (kernelProjection (fderiv ℝ f 0) R hR (U z v)) = U z (φ v)) := by
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  have hd : DifferentiableAt ℝ f 0 :=
    (hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)
  have hD : ∀ z x, D (U z x) = V z (D x) := fderiv_equivariant_at_zero hd U V heq
  obtain ⟨e,he,he0,hes,hei⟩ := exists_smooth_coordinateChart hs hf h0 R hR
  let φ := parametrization e (0 : F)
  have hv0 : (0 : D.ker) ∈ parameterDomain e (0 : F) := by
    simpa only [hf0, map_zero] using basePoint_mem_parameterDomain e he he0
  have hφ0 : φ 0 = 0 := by
    simpa only [map_zero] using parametrization_kernelProjection e he he0 hf0
  have hφsmooth : ContDiffOn ℝ ∞ φ (parameterDomain e (0 : F)) :=
    contDiffOn_parametrization e hei 0
  have hφcont : ContinuousAt φ 0 :=
    (hφsmooth.contDiffAt ((isOpen_parameterDomain e 0).mem_nhds hv0)).continuousAt
  obtain ⟨δ,hδ,hδe⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  have hsmall : φ ⁻¹' ball 0 δ ∈ 𝓝 (0 : D.ker) := by
    apply hφcont.preimage_mem_nhds
    rw [hφ0]
    exact ball_mem_nhds 0 hδ
  obtain ⟨ε,hε,hεsmall⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_parameterDomain e 0).mem_nhds hv0) hsmall)
  have hvtarget {v : D.ker} (hv : v ∈ ball 0 ε) : v ∈ parameterDomain e (0 : F) :=
    (hεsmall hv).1
  have hφbound {v : D.ker} (hv : v ∈ ball 0 ε) : φ v ∈ ball 0 δ :=
    (hεsmall hv).2
  have hproj {v : D.ker} (hv : v ∈ ball 0 ε) : P (φ v) = v :=
    kernelProjection_parametrization e he 0 (hvtarget hv)
  have hlevel {v : D.ker} (hv : v ∈ ball 0 ε) : f (φ v) = 0 :=
    parametrization_equation e he 0 (hvtarget hv)
  refine ⟨ε,hε,δ,hδ,φ,hφsmooth.mono (fun _ hv => hvtarget hv),hφ0,?_,
    (fun _ hv => ⟨hφbound hv,hlevel hv,hproj hv⟩),?_,?_⟩
  · have h := fderiv_parametrization_basePoint e he (hf.mono hes) hei he0
    simpa only [hf0, map_zero] using h
  · intro x hx hfx
    exact parametrization_kernelProjection e he (hδe hx) hfx
  · intro z v hv
    have hux : U z (φ v) ∈ e.source := by
      apply hδe
      simpa only [mem_ball_zero_iff, (U z).norm_map] using hφbound hv
    have huf : f (U z (φ v)) = 0 := by rw [heq, hlevel hv, map_zero]
    have hrecover := parametrization_kernelProjection e he hux huf
    have hprojU : P (U z (φ v)) = P (U z v) := by
      rw [kernelProjection_equivariant D R hR U V hD hReq, hproj hv]
      have hk : D (v : E) = 0 := v.property
      apply Subtype.ext
      change U z v = U z v - R (D (U z v))
      rw [hD, hk, map_zero, map_zero, sub_zero]
    rw [hprojU] at hrecover
    exact hrecover

/-- The actual induced kernel coordinate preserves norms, hence every kernel
ball centered at zero is invariant. No invariant chart source is assumed. -/
theorem kernelProjection_action_norm (D : E →L[ℝ] F) (R : F →L[ℝ] E)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hD : ∀ z x, D (U z x) = V z (D x)) (z : Circle) (v : D.ker) :
    ‖kernelProjection D R hR (U z v)‖ = ‖v‖ := by
  have hv : D (v : E) = 0 := v.property
  change ‖U z v - R (D (U z v))‖ = ‖v‖
  rw [hD, hv, map_zero, map_zero, sub_zero]
  exact (U z).norm_map v

/-- A genuine correction graph is an output of ordinary IFT. Its correction
has zero value and derivative at zero, solves the actual equation, and
intertwines the target action. The source neighborhood recovery is exact. -/
theorem exists_equivariant_graph [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ h : (fderiv ℝ f 0).ker → F,
      ContDiffOn ℝ ∞ h (ball 0 ε) ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      (∀ (v : (fderiv ℝ f 0).ker), v ∈ ball 0 ε → (v : E) + R (h v) ∈ ball 0 δ ∧
        f ((v : E) + R (h v)) = 0) ∧
      (∀ x ∈ ball 0 δ, f x = 0 → x =
        (kernelProjection (fderiv ℝ f 0) R hR x : E) +
          R (h (kernelProjection (fderiv ℝ f 0) R hR x))) ∧
      (∀ z (v : (fderiv ℝ f 0).ker), v ∈ ball 0 ε →
        kernelProjection (fderiv ℝ f 0) R hR (U z v) ∈ ball 0 ε ∧
        h (kernelProjection (fderiv ℝ f 0) R hR (U z v)) = V z (h v)) := by
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  obtain ⟨ε,hε,δ,hδ,φ,hsm,hφ0,hdφ,hval,hrec,hequiv⟩ :=
    exists_equivariant_parametrization hs hf h0 hf0 R hR U V heq hReq
  let h : D.ker → F := D ∘ φ
  have hgraph {v : D.ker} (hv : v ∈ ball 0 ε) : φ v = (v : E) + R (h v) := by
    have hh := congrArg Subtype.val (hval v hv).2.2
    change φ v - R (D (φ v)) = (v : E) at hh
    exact sub_eq_iff_eq_add.mp hh
  have hφdiff : HasFDerivAt φ D.ker.subtypeL 0 := by
    rw [← hdφ]
    exact ((hsm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε))).differentiableAt
      (by simp)).hasFDerivAt
  have hDker : D.comp D.ker.subtypeL = 0 := by
    ext v
    exact v.property
  have hdiff : fderiv ℝ h 0 = 0 := by
    have hh := (D.hasFDerivAt.comp 0 hφdiff).fderiv
    simpa only [hDker] using hh
  have hD : ∀ z x, D (U z x) = V z (D x) :=
    fderiv_equivariant_at_zero
      ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq
  refine ⟨ε,hε,δ,hδ,h,D.contDiff.comp_contDiffOn hsm,?_,hdiff,?_,?_,?_⟩
  · change D (φ 0) = 0
    rw [hφ0, map_zero]
  · intro v hv
    rw [← hgraph hv]
    exact ⟨(hval v hv).1,(hval v hv).2.1⟩
  · intro x hx hfx
    change x = (x - R (D x)) + R (D (φ (P x)))
    rw [hrec x hx hfx, sub_add_cancel]
  · intro z v hv
    refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff, kernelProjection_action_norm (fderiv ℝ f 0) R hR U V hD]
      exact mem_ball_zero_iff.mp hv
    · change D (φ (P (U z v))) = V z (D (φ v))
      rw [hequiv z v hv, hD]

end IndexTheory.Index.EquivariantImplicitGraph
