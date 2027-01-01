/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.JointCoefficient
import RicciFlow.Analysis.Parabolic.MovingMass.DifferentiabilityStatement

/-! Time derivatives of the actual coefficient in the original cotangent bundle. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance dualNorm (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance dualSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance homNorm (x : M) :
    NormedAddCommGroup ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))
private local instance homSpace (x : M) :
    NormedSpace ℝ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))

omit [FiniteDimensional ℝ E] in
/-- Differentiation in the real parameter preserves joint smoothness with a manifold parameter. -/
theorem contMDiffAt_time_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × M → F} {p : ℝ × M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ f p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞
      (fun q : ℝ × M => deriv (fun r => f (r, q.2)) q.1) p := by
  have hs : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞
      (fun q : M × ℝ => f (q.2, q.1)) (p.2, p.1) :=
    hf.comp (p.2, p.1) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hd := hs.partial_mfderiv_apply (Φ := fun x r => f (r, x))
    (w := fun _ => (1 : ℝ)) (m := ∞)
    (Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_snd, by
      simpa using (contMDiffAt_const (I := I.prod 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, ℝ)) (c := (1 : ℝ)))⟩) (by simp)
  have hc := (Bundle.contMDiffAt_totalSpace.mp hd).2
  have hh := hc.comp p (contMDiffAt_snd.prodMk contMDiffAt_fst)
  simp only [mfld_simps] at hh
  convert hh using 1
  funext q
  simp only [mfderiv_eq_fderiv]
  rfl

/-- The ordinary derivative of an actual fiber map is transported by every linear trivialization. -/
theorem fiber_deriv_coordinates
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : ℝ → F) (t : ℝ) :
    e (deriv f t) = deriv (fun r => e (f r)) t := by
  simpa only [deriv, ContinuousLinearMap.comp_apply, Function.comp_def,
    ContinuousLinearEquiv.coe_coe] using
    (congrArg (fun L : ℝ →L[ℝ] G => L 1) (e.comp_fderiv (f := f) (x := t))).symm

omit [FiniteDimensional ℝ E] in
/-- Joint smoothness of the fiberwise time derivative uses the actual bundle charts. -/
theorem cotangent_hom_time_deriv_smoothAt
    (B : ℝ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ)) {p : ℝ × M}
    (hB : ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun q : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) q.2 (B q.1 q.2)) p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun q : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) q.2 (deriv (fun r => B r q.2) q.1)) p := by
  let e := trivializationAt ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) p.2
  have hc := contMDiffAt_time_deriv (Bundle.contMDiffAt_totalSpace.mp hB).2
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, hc.congr_of_eventuallyEq ?_⟩
  have he : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p.2
  filter_upwards [(e.open_baseSet.preimage continuous_snd).mem_nhds he] with q hq
  change (e ⟨q.2, deriv (fun r => B r q.2) q.1⟩).2 =
    deriv (fun r => (e ⟨q.2, B r q.2⟩).2) q.1
  simpa only [Trivialization.continuousLinearEquivAt_apply] using
    fiber_deriv_coordinates (e.continuousLinearEquivAt ℝ q.2 hq) (fun r => B r q.2) q.1

omit [FiniteDimensional ℝ E] in
/-- A jointly smooth cotangent homomorphism has a smooth curve in every original fiber. -/
theorem cotangent_hom_time_contDiffAt
    (B : ℝ → (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ)) {p : ℝ × M}
    (hB : ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun q : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) q.2 (B q.1 q.2)) p) :
    ContDiffAt ℝ ∞ (fun r => B r p.2) p.1 := by
  let e := trivializationAt ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) p.2
  have he : p.2 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ p.2
  have hc := ((Bundle.contMDiffAt_totalSpace.mp hB).2.comp p.1
    (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2)))).contDiffAt
  apply (e.continuousLinearEquivAt ℝ p.2 he).comp_contDiffAt_iff.mp
  simpa only [Function.comp_def, Trivialization.continuousLinearEquivAt_apply, id_eq, e] using hc

/-- Time differentiation of the full geometric coefficient is jointly smooth on regular time. -/
theorem covCoefficientDotCLM_smooth [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2
        (deriv (fun r => covCoefficientCLM h (S.base.metric r) p.2) p.1))
      (D.regular ×ˢ (univ : Set M)) := by
  intro p hp
  exact (cotangent_hom_time_deriv_smoothAt (fun r => covCoefficientCLM h (S.base.metric r))
    ((covCoefficient_family_smooth S hS h).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds hp))).contMDiffWithinAt

/-- The derivative of the actual linear map acts by the original pointwise derivative. -/
theorem covCoefficientDotCLM_apply [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ D.regular)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    deriv (fun r => covCoefficientCLM h (S.base.metric r) x) t α =
      covCoefficientDot S h t x α := by
  have hc := cotangent_hom_time_contDiffAt (fun r => covCoefficientCLM h (S.base.metric r))
    ((covCoefficient_family_smooth S hS h).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds (show (t, x) ∈
        D.regular ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩)))
  have hd := ((hc.differentiableAt (by norm_num)).hasDerivAt.clm_apply
    (hasDerivAt_const t α)).deriv
  simpa only [covCoefficientDot, map_zero, add_zero, covCoefficientCLM_apply] using hd.symm

end Pro.MovingMass
