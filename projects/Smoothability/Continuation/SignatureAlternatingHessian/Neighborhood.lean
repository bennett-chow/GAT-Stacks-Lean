import Continuation.SignatureRadialAlternating.All

/-! A common smooth neighborhood for all original radial alternating forms. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
/-- On one open neighborhood of the center, all canonical radial alternating
sections are smooth, independently of the degree and initial form. -/
theorem radialTransportAlternatingSection_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialTransportAlternatingSection g p a y⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) U := by
  let e := trivializationAt E (TangentSpace I) p
  obtain ⟨V, hV, hpV, hVD, hVs⟩ := exists_radialTransportSection_contMDiffOn_neighborhood g p
  let U := V ∩ e.baseSet
  have hUopen : IsOpen U := hV.inter e.open_baseSet
  have hpU : p ∈ U := ⟨hpV, mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  have hUD : U ⊆ radialTransportSectionDomain g p := fun _ hy => hVD hy.1
  have hUe : U ⊆ e.baseSet := inter_subset_right
  let A : M → TangentSpace I p →L[ℝ] E := fun y =>
    (e.continuousLinearMapAt ℝ y).comp (radialTransportLinearMapAt g p y).toContinuousLinearMap
  have hA (q : M) (hq : q ∈ U) : ContMDiffAt I 𝓘(ℝ, TangentSpace I p →L[ℝ] E) ∞ A q := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    have hs := (hVs v).contMDiffAt (hV.mem_nhds hq.1)
    have hc := (e.contMDiffAt_section_iff (hUe hq)).mp hs
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds (hUe hq)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (radialTransportSection g p v y)
  refine ⟨U, hUopen, hpU, hUD, ?_⟩
  intro k a q hq
  let ea := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) p
  have hqea : q ∈ ea.baseSet := by
    change q ∈ e.baseSet ∩ Set.univ
    exact ⟨hUe hq, Set.mem_univ q⟩
  have hAi : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] TangentSpace I p) ∞
      (fun y => (A y).inverse) q := by
    let T : TangentSpace I p ≃L[ℝ] TangentSpace I q :=
      (LinearEquiv.ofBijective (radialTransportLinearMapAt g p q)
        ⟨radialTransportSection_injective g p q (hUD hq),
          radialTransportLinearMapAt_surjective g p q (hUD hq)⟩).toContinuousLinearEquiv
    let C := T.trans (e.continuousLinearEquivAt ℝ q (hUe hq))
    have hAq : A q = C.toContinuousLinearMap :=
      (congrArg (fun L : TangentSpace I q →L[ℝ] E => L.comp T.toContinuousLinearMap)
        (e.coe_continuousLinearEquivAt_eq' (R := ℝ) (hUe hq))).symm
    have hi := contDiffAt_map_inverse (n := (∞ : WithTop ℕ∞)) C
    rw [← hAq] at hi
    exact hi.comp_contMDiffAt (hA q hq)
  have hcomp : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => a.compContinuousLinearMap (A y).inverse) q :=
    (hAi.compContinuousLinearMapCLM (F₃ := ℝ) (ι := Fin k)).clm_apply
      (contMDiffAt_const (c := a))
  apply ContMDiffAt.contMDiffWithinAt
  apply (ea.contMDiffAt_section_iff hqea).mpr
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hUopen.mem_nhds hq] with y hy
  let T : TangentSpace I p ≃L[ℝ] TangentSpace I y :=
    (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
      ⟨radialTransportSection_injective g p y (hUD hy),
        radialTransportLinearMapAt_surjective g p y (hUD hy)⟩).toContinuousLinearEquiv
  let C := T.trans (e.continuousLinearEquivAt ℝ y (hUe hy))
  have hAy : A y = C.toContinuousLinearMap :=
    (congrArg (fun L : TangentSpace I y →L[ℝ] E => L.comp T.toContinuousLinearMap)
      (e.coe_continuousLinearEquivAt_eq' (R := ℝ) (hUe hy))).symm
  rw [hAy, ContinuousLinearMap.inverse_equiv C]
  simp only [radialTransportAlternatingSection, dite_eq_left (hUD hy), ea,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  have hcoord : ContinuousAlternatingMap.inCoordinates E ℝ
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) p y p y
      (a.compContinuousLinearMap (radialTransportInverseAt g p y (hUD hy))) =
        (a.compContinuousLinearMap
          (radialTransportInverseAt g p y (hUD hy))).compContinuousLinearMap (e.symmL ℝ y) := by
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, e]
  rw [hcoord]
  ext v
  change a (fun i => radialTransportInverseAt g p y (hUD hy) (e.symmL ℝ y (v i))) =
    a (fun i => C.symm (v i))
  congr 1
  funext i
  change T.symm (e.symmL ℝ y (v i)) =
    T.symm ((e.continuousLinearEquivAt ℝ y (hUe hy)).symm (v i))
  rw [e.symm_continuousLinearEquivAt_eq (hUe hy)]

end DifferentialGeometry.Geometry.Riemannian.Variation
