import IndexTheory.Analysis.JointRadialHeatCoefficientCutoff
import IndexTheory.Geometry.MetricFormPairingParameter

/-! # Uniform comparison of the model norm with the fibre metric on two-forms

Over a compact subset of the base set of a trivialization `f` of the bundle of
alternating forms, the model norm of a model covector `a` and the metric
exterior norm of the form `f.symmL ℝ p a` are uniformly comparable: each
square is bounded by a constant multiple of the other.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance modelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Over a compact subset of the base set of a trivialization of the bundle of
alternating `k`-forms, the squared model norm and the metric exterior inner
product of the trivialized form bound each other, with constants uniform in
the base point. -/
theorem exists_norm_sq_le_metricExteriorInnerAt_symmL {k : ℕ}
    (g : SmoothRiemannianMetric I M)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {Kc : Set M} (hKc : IsCompact Kc) (hKf : Kc ⊆ f.baseSet) :
    ∃ κ κ' : ℝ, 0 ≤ κ ∧ 0 ≤ κ' ∧ ∀ p ∈ Kc, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      ‖a‖ ^ 2 ≤ κ * metricExteriorInnerAt g p (f.symmL ℝ p a) (f.symmL ℝ p a) ∧
      metricExteriorInnerAt g p (f.symmL ℝ p a) (f.symmL ℝ p a) ≤ κ' * ‖a‖ ^ 2 := by
  have hsec : ContMDiffOn ((𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : (E [⋀^Fin k]→L[ℝ] ℝ) × M => (⟨z.2, f.symmL ℝ z.2 z.1⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)))
      (univ ×ˢ f.baseSet) := by
    have hswap : ContMDiffOn ((𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun z : (E [⋀^Fin k]→L[ℝ] ℝ) × M => (z.2, z.1)) (univ ×ˢ f.baseSet) :=
      (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
    have h := f.contMDiffOn_symm (IB := I) (n := ∞) |>.comp hswap
      (fun z hz => f.mem_target.mpr hz.2)
    refine h.congr fun z hz => ?_
    change _ = f.toOpenPartialHomeomorph.symm (z.2, z.1)
    rw [← f.mk_symm hz.2, ← f.symmL_apply (R := ℝ) hz.2]
  have hG := (contMDiffOn_metricExteriorInnerAt_partial
    (IP := 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) g
    (α := fun a x => f.symmL ℝ x a) (β := fun a x => f.symmL ℝ x a) hsec hsec).continuousOn
  have hS : IsCompact (Metric.sphere (0 : E [⋀^Fin k]→L[ℝ] ℝ) 1 ×ˢ Kc) :=
    (isCompact_sphere 0 1).prod hKc
  have hSsub : Metric.sphere (0 : E [⋀^Fin k]→L[ℝ] ℝ) 1 ×ˢ Kc ⊆ univ ×ˢ f.baseSet :=
    fun z hz => ⟨mem_univ _, hKf hz.2⟩
  have hpos : ∀ z ∈ Metric.sphere (0 : E [⋀^Fin k]→L[ℝ] ℝ) 1 ×ˢ Kc,
      0 < metricExteriorInnerAt g z.2 (f.symmL ℝ z.2 z.1) (f.symmL ℝ z.2 z.1) := by
    intro z hz
    apply lt_of_le_of_ne (metricExteriorInnerAt_self_nonneg g z.2 _)
    intro h0
    have hzero : f.symmL ℝ z.2 z.1 = 0 :=
      (metricExteriorInnerAt_self_eq_zero g z.2 _).mp h0.symm
    have hz1 : z.1 = 0 := by
      have h := (congrFun (f.symm_continuousLinearEquivAt_eq (R := ℝ) (hKf hz.2)) z.1)
      rw [hzero] at h
      exact (ContinuousLinearEquiv.map_eq_zero_iff _).mp h
    have hn : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
    rw [hz1, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨m, hm, hmle⟩ := hS.exists_forall_le' (hG.mono hSsub) (a := 0) hpos
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hG.mono hSsub)
  refine ⟨m⁻¹, max C 0, inv_nonneg.mpr hm.le, le_max_right _ _, fun p hp a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, metricExteriorInnerAt_zero_left, norm_zero]
    constructor <;> simp
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hu : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : E [⋀^Fin k]→L[ℝ] ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hau : f.symmL ℝ p a = ‖a‖ • f.symmL ℝ p (‖a‖⁻¹ • a) := by
      rw [← map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hhom : metricExteriorInnerAt g p (f.symmL ℝ p a) (f.symmL ℝ p a) =
        ‖a‖ ^ 2 * metricExteriorInnerAt g p (f.symmL ℝ p (‖a‖⁻¹ • a))
          (f.symmL ℝ p (‖a‖⁻¹ • a)) := by
      rw [hau, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
        metricExteriorInnerAt_smul_left]
      ring
    have h1 := hmle (‖a‖⁻¹ • a, p) ⟨hu, hp⟩
    have h2 := hC (‖a‖⁻¹ • a, p) ⟨hu, hp⟩
    rw [Real.norm_eq_abs] at h2
    have h3 := (le_abs_self _).trans (h2.trans (le_max_left C 0))
    rw [hhom]
    constructor
    · have h4 : 1 ≤ m⁻¹ * metricExteriorInnerAt g p (f.symmL ℝ p (‖a‖⁻¹ • a))
          (f.symmL ℝ p (‖a‖⁻¹ • a)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
        exact h1
      nlinarith [sq_nonneg ‖a‖]
    · nlinarith [sq_nonneg ‖a‖]

end IndexTheory
