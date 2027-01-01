import IndexTheory.Connection.RadialAlternatingJet

/-! # One smooth neighborhood for canonical radial forms

A finite basis of tangent transport gives a common open neighborhood for every
initial alternating form and every degree. Smoothness is asserted only there,
not across the boundary of the canonical zero extension.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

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
  classical
  let b := Module.finBasis ℝ (TangentSpace I p)
  choose V hV hVD hVs using fun i => radialTransportSection_contMDiffOn g p (b i)
  let e := trivializationAt E (TangentSpace I) p
  let U := interior (radialTransportSectionDomain g p ∩ e.baseSet ∩ ⋂ i, V i)
  have hUopen : IsOpen U := isOpen_interior
  have hpU : p ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (inter_mem
      ((radialTransportSectionDomain_isOpen g p).mem_nhds
        (mem_radialTransportSectionDomain_self g p))
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) p)))
      (iInter_mem.mpr hV)
  have hUD : U ⊆ radialTransportSectionDomain g p := fun y hy => (interior_subset hy).1.1
  have hUe : U ⊆ e.baseSet := fun y hy => (interior_subset hy).1.2
  have hUV (i) : U ⊆ V i := fun y hy => mem_iInter.mp (interior_subset hy).2 i
  let A : M → TangentSpace I p →L[ℝ] E := fun y =>
    (e.continuousLinearMapAt ℝ y).comp (radialTransportLinearMapAt g p y).toContinuousLinearMap
  have hA (q : M) (hq : q ∈ U) : ContMDiffAt I 𝓘(ℝ, TangentSpace I p →L[ℝ] E) ∞ A q := by
    have hb (i) : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => A y (b i)) q := by
      have hs := (hVs i).contMDiffAt (mem_of_superset (hUopen.mem_nhds hq) (hUV i))
      have hc := (e.contMDiffAt_section_iff (hUe hq)).mp hs
      apply hc.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds (hUe hq)] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (radialTransportSection g p (b i) y)
    apply contMDiffAt_clm_of_pointwise
    intro v
    have hv : (fun y => A y v) = fun y => ∑ i, b.repr v i • A y (b i) := by
      funext y
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul]
    rw [hv]
    exact ContMDiffAt.sum fun i _ =>
      (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun _ : M => b.repr v i) q).smul (hb i)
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
    (((ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
      (F₁ := E) (F₁' := TangentSpace I p) (F₂ := ℝ) (ι := Fin k)).of_le le_top).contMDiffAt.comp q hAi).clm_apply
        contMDiffAt_const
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
  ext v
  simp [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    C, T, radialTransportInverseAt, e]
  congr 1
  funext i
  congr 1
  exact e.symmL_apply (hUe hy) (v i)

end DifferentialGeometry.Geometry.Riemannian.Variation
