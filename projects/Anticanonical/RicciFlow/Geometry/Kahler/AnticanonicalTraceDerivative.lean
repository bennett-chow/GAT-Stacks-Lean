import RicciFlow.Geometry.Kahler.LeviCivitaComplexForm
import RicciFlow.Geometry.Kahler.AnticanonicalFrames
import RicciFlow.Geometry.Connection.TangentFrameCurvature

/-! # The trace of intrinsic tangent curvature is the derivative of its determinant form. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler

private theorem mvfderiv_clm {E F G H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := mfderiv_comp x L.mdifferentiableAt hf
  rw [ContinuousLinearMap.mfderiv_eq] at h
  change mfderiv I 𝓘(ℝ, G) (fun y => L (f y)) x X = L (mfderiv I 𝓘(ℝ, F) f x X)
  exact congrArg (fun A => A X) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M]
attribute [local instance] IsManifold.complexToReal

private abbrev tangentChart (p : M) := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p

private theorem mdifferentiable_connectionForm_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {W : ∀ y, TangentSpace 𝓘(ℝ, E) y} {x : M} (hx : x ∈ (chartAt E p).source)
    (hW : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% W)) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E)
      (fun y => (LeviCivita g).connectionForm (tangentChart (E := E) p) y (W y)) x := by
  let e := tangentChart (E := E) p
  have hb : x ∈ e.baseSet := by simpa [e, tangentChart] using hx
  have h : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => (LeviCivita g).connectionForm e y (W y)) e.baseSet :=
    ((LeviCivita g).contMDiffOn_connectionForm inferInstance e).comp hW.contMDiffOn
      (fun _ hy => hy)
  exact (h.contMDiffAt (e.open_baseSet.mem_nhds hb)).mdifferentiableAt (by simp)

/-- Scalar determinant coefficients evaluated on a smooth tangent field are differentiable. -/
theorem leviCivitaDeterminantForm_mdifferentiableAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {W : ∀ y, TangentSpace 𝓘(ℝ, E) y} {x : M} (hx : x ∈ (chartAt E p).source)
    (hW : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% W)) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
      (fun y => leviCivitaDeterminantForm g p y (W y)) x := by
  exact (complexDiagonal (Module.finBasis ℂ E)).mdifferentiableAt.comp x
    (mdifferentiable_connectionForm_apply g p hx hW)

/-- Complex trace of the actual Levi–Civita curvature is the exterior derivative
of the determinant connection coefficient in a holomorphic tangent chart. -/
theorem complexCurvatureTrace_eq_derivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hJ : IsComplexParallel g) (p : M)
    {X Y : ∀ y, TangentSpace 𝓘(ℝ, E) y} {x : M} (hx : x ∈ (chartAt E p).source)
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x (X x) (Y x)) =
      mvfderiv 𝓘(ℝ, E) (fun y => leviCivitaDeterminantForm g p y (Y y)) x (X x) -
      mvfderiv 𝓘(ℝ, E) (fun y => leviCivitaDeterminantForm g p y (X y)) x (Y x) -
      leviCivitaDeterminantForm g p x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x) := by
  let e := tangentChart (E := E) p
  have hb : x ∈ e.baseSet := by simpa [e, tangentChart] using hx
  let B (W : ∀ y, TangentSpace 𝓘(ℝ, E) y) (y : M) :=
    (LeviCivita g).connectionForm e y (W y)
  have hBX := mdifferentiable_connectionForm_apply g p hx hX
  have hBY := mdifferentiable_connectionForm_apply g p hx hY
  let R : E →L[ℝ] E := (e.continuousLinearMapAt ℝ x).comp
    ((riemannOp (LeviCivita g) x (X x) (Y x)).comp (e.symmL ℝ x))
  have hR : R = mvfderiv 𝓘(ℝ, E) (B Y) x (X x) -
      mvfderiv 𝓘(ℝ, E) (B X) x (Y x) +
      (B X x).comp (B Y x) - (B Y x).comp (B X x) -
      (LeviCivita g).connectionForm e x (VectorField.mlieBracket 𝓘(ℝ, E) X Y x) := by
    ext v
    have h := RicciFlow.Geometry.Connection.riemannOp_frame (LeviCivita g) e hb hX hY v
    have hdY := mvfderiv_clm (ContinuousLinearMap.apply ℝ E v)
      (show MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (B Y) x from hBY) (X x)
    have hdX := mvfderiv_clm (ContinuousLinearMap.apply ℝ E v)
      (show MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) (B X) x from hBX) (Y x)
    change mvfderiv 𝓘(ℝ, E) (fun y => B Y y v) x (X x) = _ at hdY
    change mvfderiv 𝓘(ℝ, E) (fun y => B X y v) x (Y x) = _ at hdX
    rw [hdY, hdX] at h
    exact h
  let b := Module.finBasis ℂ E
  have hcomm : complexDiagonal b ((B X x).comp (B Y x)) =
      complexDiagonal b ((B Y x).comp (B X x)) := by
    change complexDiagonal b
      (((leviCivitaComplexForm hJ p hx (X x)).comp
        (leviCivitaComplexForm hJ p hx (Y x))).toContinuousLinearMap.restrictScalars ℝ) =
      complexDiagonal b
      (((leviCivitaComplexForm hJ p hx (Y x)).comp
        (leviCivitaComplexForm hJ p hx (X x))).toContinuousLinearMap.restrictScalars ℝ)
    rw [complexDiagonal_restrict, complexDiagonal_restrict]
    exact LinearMap.trace_mul_comm ℂ _ _
  let c : E ≃L[ℂ] E := (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p).continuousLinearEquivAt ℂ x
    (by simpa using hx)
  have hc : x ∈ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p).baseSet := by
    simpa using hx
  have hmaps (u : E) : e.continuousLinearMapAt ℝ x u = c u := by
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hb u).trans
      ((tangentChart_real_eq_complex p hx u).trans
        (((trivializationAt E (TangentSpace 𝓘(ℂ, E)) p).continuousLinearMapAt_apply_of_mem
          ℂ hc u).symm.trans
          (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
            (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p) hc) u).symm))
  have hinv (v : E) : e.symmL ℝ x v = c.symm v := by
    apply c.injective
    exact (hmaps (e.symmL ℝ x v)).symm.trans
      ((e.continuousLinearMapAt_symmL hb v).trans (c.apply_symm_apply v).symm)
  let RC : E →ₗ[ℂ] E := c.toLinearEquiv.conj
    (complexCurvatureEndomorphism g hJ x (X x) (Y x))
  have hreal : R = RC.toContinuousLinearMap.restrictScalars ℝ := by
    ext v
    change e.continuousLinearMapAt ℝ x
      (riemannOp (LeviCivita g) x (X x) (Y x) (e.symmL ℝ x v)) =
      c (complexCurvatureEndomorphism g hJ x (X x) (Y x) (c.symm v))
    exact (hmaps _).trans (congrArg
      (fun z : E => c (complexCurvatureEndomorphism g hJ x (X x) (Y x) z)) (hinv v))
  have htrace : complexDiagonal b R =
      LinearMap.trace ℂ E (complexCurvatureEndomorphism g hJ x (X x) (Y x)) := by
    rw [hreal, complexDiagonal_restrict]
    exact LinearMap.trace_conj' _ _
  rw [← htrace]
  change complexDiagonal b R =
    mvfderiv 𝓘(ℝ, E) (fun y => complexDiagonal b (B Y y)) x (X x) -
    mvfderiv 𝓘(ℝ, E) (fun y => complexDiagonal b (B X y)) x (Y x) - _
  rw [mvfderiv_clm (complexDiagonal b) hBY, mvfderiv_clm (complexDiagonal b) hBX, hR]
  simp only [map_sub, map_add, hcomm]
  abel

end RicciFlow.Geometry.Kahler
