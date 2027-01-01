import DifferentialGeometry.Tensor.Exterior.Pullback

/-!
# Pullback of a contraction with a vector field along a map

The local-coordinate proof extends the existing smooth pullback calculation in
`DifferentialGeometry.Tensor.Exterior.Pullback` to forms along the base map.
This lets the actual boundary normal be inserted without extending it off the
boundary merely to define the boundary form.
-/

open Bundle Set ContinuousAlternatingMap Function Filter
open scoped Topology Manifold ContDiff Bundle

noncomputable section

namespace DifferentialGeometry.DifferentialForm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] {k : ℕ}

private lemma pullbackAlong_localRep_eq {f : M → N} (η : (x : M) → TangentSpace IN (f x) [⋀^Fin k]→L[ℝ] ℝ) {x₀ x : M}
    (hx₀ : x ∈ (extChartAt IM x₀).source) (hfx : f x ∈ (extChartAt IN (f x₀)).source) :
    (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀
        ⟨x, (η x).compContinuousLinearMap (mfderiv IM IN f x)⟩).2 =
      ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η x⟩).2).compContinuousLinearMap
          (inTangentCoordinates IM IN id f
            (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x) := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IM) (M := M) (x₀ := x₀)
    (x := x)
      (L := (η x).compContinuousLinearMap (mfderiv IM IN f x)),
    continuousAlternatingMap_trivializationAt_apply (m := k) (IM := IN) (M := N) (x₀ := f x₀)
      (x := f x)
      (L := η x)]
  rw [inTangentCoordinates_eq (I := IM) (I' := IN) (f := (id : M → M)) (g := f)
    (ϕ := fun x : M => tangentLinearMapToModel (mfderiv IM IN f x))
    (by simpa [extChartAt_source] using hx₀)
    (by simpa [extChartAt_source] using hfx)]
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ) (I := IN) (M := N)
    (by simpa [extChartAt_source] using hfx)]
  rw [← TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := IM) (M := M)
    (by simpa [extChartAt_source] using hx₀)]
  apply ContinuousAlternatingMap.ext
  intro v
  change η x (fun i =>
      (mfderiv IM IN f x) ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i))) =
    η x (fun i =>
      (trivializationAt EN (TangentSpace IN) (f x₀)).symmL ℝ (f x)
        ((trivializationAt EN (TangentSpace IN) (f x₀)).continuousLinearMapAt ℝ (f x)
          (tangentLinearMapToModel (mfderiv IM IN f x)
            ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i)))))
  congr 1
  funext i
  exact (Trivialization.symmL_continuousLinearMapAt (R := ℝ)
    (trivializationAt EN (TangentSpace IN) (f x₀))
    (by simpa [extChartAt_source] using hfx)
    ((mfderiv IM IN f x) ((trivializationAt EM (TangentSpace IM) x₀).symmL ℝ x (v i)))).symm

private theorem contMDiff_pullbackAlong (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (η : (x : M) → TangentSpace IN (f x) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : ContMDiff IM (IN.prod 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (EN [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN)
          ℝ (Bundle.Trivial N ℝ)) (f x) (η x))) :
    ContMDiff IM (IM.prod 𝓘(ℝ, EM [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (EM [⋀^Fin k]→L[ℝ] ℝ) x
        ((η x).compContinuousLinearMap (mfderiv IM IN f x))) := by
    intro x₀
    let e := trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff e
      (mem_baseSet_trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀)]
    have hsec : ContMDiffAt IM 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => (trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η x⟩).2) x₀ := by
      let t := trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀)
      exact ((t.contMDiffAt_iff (t.mem_source.mpr
        (mem_baseSet_trivializationAt _ _ (f x₀)))).mp (hη x₀)).2
    have htc : ContMDiffAt IM 𝓘(ℝ, EM →L[ℝ] EN) ∞
        (fun x : M => inTangentCoordinates IM IN id f
          (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x) x₀ := by
      have hmap (x : M) : tangentLinearMapToModel (mfderiv IM IN f x) =
          (mfderiv IM IN f x : EM →L[ℝ] EN) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [tangentLinearMapToModel_apply,
          tangentSpaceModelContinuousLinearEquiv_apply,
          tangentSpaceModelContinuousLinearEquiv_symm_apply]
        rfl
      simpa only [inTangentCoordinates, hmap] using!
        (ContMDiffAt.mfderiv_const (I := IM) (I' := IN) (f := f) (hf := hf.contMDiffAt)
          (m := ∞) (by simp))
    let g : M → (EN [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (EM [⋀^Fin k]→L[ℝ] ℝ) := fun x =>
      ContinuousAlternatingMap.compContinuousLinearMapCLM
        (inTangentCoordinates IM IN id f
          (fun x : M => tangentLinearMapToModel (mfderiv IM IN f x)) x₀ x)
    have hg : ContMDiffAt IM 𝓘(ℝ, (EN [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (EM [⋀^Fin k]→L[ℝ] ℝ)) ∞ g x₀ := by
      exact (ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
        (F₁ := EM) (F₁' := EN) (F₂ := ℝ) (ι := Fin k)).of_le (by simp) |>.contMDiffAt.comp x₀ htc
    have hgf : ContMDiffAt IM 𝓘(ℝ, EM [⋀^Fin k]→L[ℝ] ℝ) ∞
        (fun x : M => g x ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
            (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η x⟩).2)) x₀ :=
      hg.clm_apply hsec
    refine hgf.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
        (Bundle.Trivial M ℝ)) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀),
      (isOpen_extChartAt_source (I := IM) x₀).mem_nhds (mem_extChartAt_source x₀),
      hf.contMDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := IN) (f x₀)).mem_nhds (mem_extChartAt_source (f x₀)))]
      with x hx₁ hx₂ hx₃
    change (trivializationAt (EM [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ
          (Bundle.Trivial M ℝ)) x₀
        ⟨x, (η x).compContinuousLinearMap (mfderiv IM IN f x)⟩).2 =
      g x ((trivializationAt (EN [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN) ℝ
          (Bundle.Trivial N ℝ)) (f x₀) ⟨f x, η x⟩).2)
    rw [pullbackAlong_localRep_eq (IM := IM) (M := M) (IN := IN) (N := N) (f := f) η
      (by simpa [extChartAt_source] using hx₂) (by simpa [extChartAt_source] using hx₃)]
    simp [g, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]

/-- Insert a smooth vector field along a smooth map, then pull back the
remaining arguments along the map's actual differential. -/
def pullbackContraction (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (X : (x : M) → TangentSpace IN (f x))
    (hX : ContMDiff IM (IN.prod 𝓘(ℝ, EN)) ∞
      (fun x => TotalSpace.mk' EN (E := TangentSpace IN) (f x) (X x)))
    (α : DifferentialForm IN N (k + 1)) : DifferentialForm IM M k :=
  ⟨fun x => ((α (f x)).curryLeft (X x)).compContinuousLinearMap (mfderiv IM IN f x), by
    apply contMDiff_pullbackAlong f hf
    have hcur := contMDiffOn_univ.mp
      (ContinuousAlternatingMap.contMDiffOn_curryLeft (I := IN)
        (F := EN) (V := TangentSpace IN) (fun y => α y) α.contMDiff.contMDiffOn)
    exact (hcur.comp hf).clm_bundle_apply hX⟩

@[simp]
theorem pullbackContraction_apply (f : M → N) (hf : ContMDiff IM IN ∞ f)
    (X : (x : M) → TangentSpace IN (f x))
    (hX : ContMDiff IM (IN.prod 𝓘(ℝ, EN)) ∞
      (fun x => TotalSpace.mk' EN (E := TangentSpace IN) (f x) (X x)))
    (α : DifferentialForm IN N (k + 1)) (x : M) :
    pullbackContraction f hf X hX α x =
      ((α (f x)).curryLeft (X x)).compContinuousLinearMap (mfderiv IM IN f x) := rfl

end DifferentialGeometry.DifferentialForm
