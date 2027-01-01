/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Complex.ManifoldDc

/-!
# Linearity, locality and chart formulas for `dᶜ` and `ddᶜ` on a manifold

The operators `manifoldDc` and `manifoldDdc` are real-linear in the potential and depend
only on the germs of the potential and of the endomorphism field. In a smooth chart in
which the field is the transport of multiplication by `i`, they are the pullbacks of the
flat `dC` and `ddC`, and `ddᶜ` is invariant under the field.

The chart statements rest on a chart identity for the exterior derivative of a
differential form, valid in any degree.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

namespace DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- At its base point, the trivialisation of the bundle of alternating forms is the
identity on the fibre. -/
theorem trivializationAt_continuousAlternatingMap_self (m : ℕ) (x : M)
    (L : Bundle.continuousAlternatingMap ℝ (Fin m) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ) x) :
    (trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin m) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x ⟨x, L⟩).2 = L := by
  rw [continuousAlternatingMap_trivializationAt_apply (m := m) (IM := I) (M := M) (x₀ := x)
    (x := x) (L := L)]
  have hid : (trivializationAt E (TangentSpace I) x).symmL ℝ x =
      ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    rw [TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := I) (M := M) (by simp)]
    exact tangentCoordChange_self (I := I) (x := x) (z := x) (by simp)
  rw [hid]
  ext v
  rfl

/-- The exterior derivative at a point is the flat exterior derivative, at the image of
the point, of the coefficient function of the form in the chart at that point. -/
theorem exteriorDerivative_eq_extDeriv_chartAt [BoundarylessManifold I M]
    (α : DifferentialForm I M k) (x : M) :
    (exteriorDerivative α x : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) =
      _root_.extDeriv (fun z : E =>
        (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
            (Bundle.Trivial M ℝ)) x
          ⟨(extChartAt I x).symm z, α ((extChartAt I x).symm z)⟩).2)
        ((extChartAt I x) x) := by
  have h := exteriorDerivative_localRepresentation α (x₀ := x) (x := x)
    (mem_extChartAt_source x) BoundarylessManifold.isInteriorPoint
  rw [trivializationAt_continuousAlternatingMap_self] at h
  exact h

/-- The exterior derivative at a point depends only on the germ of the form there. -/
theorem exteriorDerivative_congr_of_eventuallyEq [BoundarylessManifold I M]
    {α α' : DifferentialForm I M k} {x : M} (h : ∀ᶠ p in 𝓝 x, α p = α' p) :
    exteriorDerivative α x = exteriorDerivative α' x := by
  have hc : (extChartAt I x) x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint
  have hcont : ContinuousAt (extChartAt I x).symm ((extChartAt I x) x) :=
    (continuousOn_extChartAt_symm x).continuousAt (mem_interior_iff_mem_nhds.mp hc)
  have h' : ∀ᶠ p in 𝓝 ((extChartAt I x).symm ((extChartAt I x) x)), α p = α' p := by
    rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hev := hcont.eventually h'
  refine (exteriorDerivative_eq_extDeriv_chartAt α x).trans
    (Eq.trans ?_ (exteriorDerivative_eq_extDeriv_chartAt α' x).symm)
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [hev] with z hz
  rw [hz]

/-- The chart identity for the exterior derivative. If a form `α` is, on an open set `s`,
the pullback of a coefficient function `β` on a normed space under a map `f` smooth on
`s`, then at every point of `s` where `β` is differentiable, `dα` is the pullback under
`f` of the flat exterior derivative of `β`. -/
theorem exteriorDerivative_eq_of_eqOn_pullback [BoundarylessManifold I M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn I 𝓘(ℝ, V) ∞ f s)
    (α : DifferentialForm I M k) (β : V → V [⋀^Fin k]→L[ℝ] ℝ)
    (hαβ : ∀ p ∈ s, α p = (β (f p)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, V) f p))
    {y : M} (hy : y ∈ s) (hβ : DifferentiableAt ℝ β (f y)) :
    exteriorDerivative α y =
      (_root_.extDeriv β (f y)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, V) f y) := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by norm_num)
  have hyc : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hcy : (extChartAt I y).symm ((extChartAt I y) y) = y := (extChartAt I y).left_inv hyc
  have hci : (extChartAt I y) y ∈ interior (extChartAt I y).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).1 BoundarylessManifold.isInteriorPoint
  let U : Set E := interior (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' s
  have hUopen : IsOpen U :=
    ((continuousOn_extChartAt_symm y).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hs
  have hyU : (extChartAt I y) y ∈ U := ⟨hci, by simpa only [mem_preimage, hcy] using hy⟩
  let F : E → V := f ∘ (extChartAt I y).symm
  have hsymm : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I y).symm z := fun z hz =>
    (contMDiffOn_extChartAt_symm y).contMDiffAt (mem_interior_iff_mem_nhds.mp hz.1)
  have hfat : ∀ p ∈ s, MDifferentiableAt I 𝓘(ℝ, V) f p := fun p hp =>
    (hf.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp)
  have hF : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F z := fun z hz =>
    (hf.contMDiffAt (hs.mem_nhds hz.2)).comp z (hsymm z hz)
  -- the derivative of `F` in terms of the derivatives of `f` and of the inverse chart
  have hfd : ∀ z ∈ U, (fderiv ℝ F z : E →L[ℝ] V) =
      (mfderiv I 𝓘(ℝ, V) f ((extChartAt I y).symm z)).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I y).symm z) := by
    intro z hz
    rw [← mfderiv_comp z (hfat _ hz.2) ((hsymm z hz).mdifferentiableAt (by simp))]
    exact (mfderiv_eq_fderiv (𝕜 := ℝ) (f := F) (x := z)).symm
  -- the chart coefficient function of `α` is the flat pullback of `β` under `F`
  have hrep : ∀ z ∈ U,
      (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) y
        ⟨(extChartAt I y).symm z, α ((extChartAt I y).symm z)⟩).2 =
      (β (F z)).compContinuousLinearMap (fderiv ℝ F z) := by
    intro z hz
    have hzt : z ∈ (extChartAt I y).target := interior_subset hz.1
    have hsrc : (extChartAt I y).symm z ∈ (extChartAt I y).source :=
      (extChartAt I y).map_target hzt
    have hsymmL : (trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) =
        mfderiv 𝓘(ℝ, E) I (extChartAt I y).symm z := by
      rw [TangentBundle.symmL_trivializationAt (by simpa [extChartAt_source] using hsrc),
        (extChartAt I y).right_inv hzt]
      exact mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hz.1)
        (extChartAt_target_subset_range y))
    rw [continuousAlternatingMap_trivializationAt_apply, hαβ _ hz.2, hsymmL, hfd z hz]
    ext v
    rfl
  have hev : (fun z : E =>
      (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) y
        ⟨(extChartAt I y).symm z, α ((extChartAt I y).symm z)⟩).2) =ᶠ[𝓝 ((extChartAt I y) y)]
      fun z => (β (F z)).compContinuousLinearMap (fderiv ℝ F z) :=
    Filter.eventuallyEq_of_mem (hUopen.mem_nhds hyU) hrep
  have hFy : F ((extChartAt I y) y) = f y := congrArg f hcy
  have hβ' : DifferentiableAt ℝ β (F ((extChartAt I y) y)) := by rwa [hFy]
  have hpull := _root_.extDeriv_pullback (f := F) (x := (extChartAt I y) y) hβ'
    (contMDiffAt_iff_contDiffAt.mp (hF _ hyU)) (by simp)
  have h1 := (exteriorDerivative_eq_extDeriv_chartAt α y).trans (hev.extDeriv_eq.trans hpull)
  -- identify the base-point data
  have hS : (mfderiv 𝓘(ℝ, E) I (extChartAt I y).symm ((extChartAt I y) y) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hci)
      (extChartAt_target_subset_range y))]
    exact mfderivWithin_range_extChartAt_symm
  let G : M → (E →L[ℝ] V) := fun p => mfderiv I 𝓘(ℝ, V) f p
  have hG : G ((extChartAt I y).symm ((extChartAt I y) y)) = G y := by rw [hcy]
  have hD : (fderiv ℝ F ((extChartAt I y) y) : E →L[ℝ] V) = G y := by
    rw [← hG, hfd _ hyU]
    ext v
    have h2 : (mfderiv 𝓘(ℝ, E) I (extChartAt I y).symm ((extChartAt I y) y) : E →L[ℝ] E) v
        = v := congrArg (fun L : E →L[ℝ] E => L v) hS
    exact congrArg (G ((extChartAt I y).symm ((extChartAt I y) y))) h2
  rw [h1, hFy]
  exact congrArg (fun L : E →L[ℝ] V => (_root_.extDeriv β (f y)).compContinuousLinearMap L) hD

end DifferentialForm

namespace ComplexDifferential

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a constant multiple of a real function on a manifold. -/
theorem mvfderiv_const_smul_apply (c : ℝ) {φ : M → ℝ} {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x) (w : TangentSpace I x) :
    mvfderiv I (c • φ) x w = c * mvfderiv I φ x w := by
  have h := (hφ.hasMFDerivAt.const_smul c).mfderiv
  have e1 : mvfderiv I (c • φ) x w = mfderiv I 𝓘(ℝ, ℝ) (c • φ) x w := rfl
  rw [e1, h]
  rfl

/-- The derivative of a real function on a manifold depends only on its germ. -/
theorem mvfderiv_congr_of_eventuallyEq {φ ψ : M → ℝ} {x : M} (h : φ =ᶠ[𝓝 x] ψ)
    (w : TangentSpace I x) : mvfderiv I φ x w = mvfderiv I ψ x w := by
  have e1 : mvfderiv I φ x w = mfderiv I 𝓘(ℝ, ℝ) φ x w := rfl
  have e2 : mvfderiv I ψ x w = mfderiv I 𝓘(ℝ, ℝ) ψ x w := rfl
  rw [e1, e2, h.mfderiv_eq]
  rfl

end Derivative

section Linearity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Additivity of `dᶜ` in the potential. -/
theorem manifoldDc_add
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hadd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ + ψ)) :
    manifoldDc J (φ + ψ) hadd = manifoldDc J φ hφ + manifoldDc J ψ hψ := by
  symm
  apply eq_manifoldDc_of_apply
  intro x v
  have h1 : (manifoldDc J φ hφ + manifoldDc J ψ hψ) x ![v] =
      manifoldDc J φ hφ x ![v] + manifoldDc J ψ hψ x ![v] := rfl
  have h2 : mvfderiv I (φ + ψ) x (J x v) =
      mvfderiv I φ x (J x v) + mvfderiv I ψ x (J x v) := by
    rw [mvfderiv_add (hφ.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))]
    rfl
  rw [h1, manifoldDc_apply_vec, manifoldDc_apply_vec, h2]
  ring

/-- Real homogeneity of `dᶜ` in the potential. -/
theorem manifoldDc_smul
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (c : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hsmul : ContMDiff I 𝓘(ℝ, ℝ) ∞ (c • φ)) :
    manifoldDc J (c • φ) hsmul = c • manifoldDc J φ hφ := by
  symm
  apply eq_manifoldDc_of_apply
  intro x v
  have h1 : (c • manifoldDc J φ hφ) x ![v] = c * manifoldDc J φ hφ x ![v] := rfl
  rw [h1, manifoldDc_apply_vec, mvfderiv_const_smul_apply c (hφ.mdifferentiableAt (by simp))]
  ring

/-- `dᶜ` of a constant vanishes. -/
theorem manifoldDc_const
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (c : ℝ) (hconst : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => c)) :
    manifoldDc J (fun _ : M => c) hconst = 0 := by
  symm
  apply eq_manifoldDc_of_apply
  intro x v
  have h1 : (0 : DifferentialForm I M 1) x ![v] = 0 := rfl
  rw [h1, mvfderiv_const]
  simp

/-- Additivity of `ddᶜ` in the potential. -/
theorem manifoldDdc_add [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hadd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ + ψ)) :
    manifoldDdc J (φ + ψ) hadd = manifoldDdc J φ hφ + manifoldDdc J ψ hψ := by
  unfold manifoldDdc
  rw [manifoldDc_add J hφ hψ hadd, DifferentialForm.exteriorDerivative_add]

/-- Real homogeneity of `ddᶜ` in the potential. -/
theorem manifoldDdc_smul [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (c : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hsmul : ContMDiff I 𝓘(ℝ, ℝ) ∞ (c • φ)) :
    manifoldDdc J (c • φ) hsmul = c • manifoldDdc J φ hφ := by
  unfold manifoldDdc
  rw [manifoldDc_smul J c hφ hsmul, DifferentialForm.exteriorDerivative_smul]

/-- `ddᶜ` of a constant vanishes. -/
theorem manifoldDdc_const [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (c : ℝ) (hconst : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => c)) :
    manifoldDdc J (fun _ : M => c) hconst = 0 := by
  unfold manifoldDdc
  rw [manifoldDc_const J c hconst]
  exact (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 1).map_zero

end Linearity

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The value of `dᶜφ` at a point depends only on the germs there of the potential and of
the endomorphism field. -/
theorem manifoldDc_congr_of_eventuallyEq
    (J J' : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {x : M}
    (hJ : ∀ᶠ y in 𝓝 x, J y = J' y) (hφψ : φ =ᶠ[𝓝 x] ψ) :
    manifoldDc J φ hφ x = manifoldDc J' ψ hψ x := by
  apply ContinuousAlternatingMap.ext
  intro m
  rw [manifoldDc_apply, manifoldDc_apply, hJ.self_of_nhds,
    mvfderiv_congr_of_eventuallyEq hφψ]

/-- The value of `ddᶜφ` at a point depends only on the germs there of the potential and of
the endomorphism field. -/
theorem manifoldDdc_congr_of_eventuallyEq [BoundarylessManifold I M]
    (J J' : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {x : M}
    (hJ : ∀ᶠ y in 𝓝 x, J y = J' y) (hφψ : φ =ᶠ[𝓝 x] ψ) :
    manifoldDdc J φ hφ x = manifoldDdc J' ψ hψ x := by
  unfold manifoldDdc
  apply DifferentialForm.exteriorDerivative_congr_of_eventuallyEq
  filter_upwards [hJ.eventually_nhds, hφψ.eventually_nhds] with p hp1 hp2
  exact manifoldDc_congr_of_eventuallyEq J J' hφ hψ hp1 hp2

end Locality

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth chart of `M` into the complex Euclidean model in which the endomorphism field
`J` is the transport of multiplication by `i`: `De ∘ J = complexJ n ∘ De` on the source.
The chart is an open partial homeomorphism of `M`, smooth in both directions. -/
def IsStandardChartFor
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (n : ℕ) (e : OpenPartialHomeomorph M (Model n)) : Prop :=
  ContMDiffOn I 𝓘(ℝ, Model n) ∞ e e.source ∧
  ContMDiffOn 𝓘(ℝ, Model n) I ∞ e.symm e.target ∧
  ∀ y ∈ e.source, ∀ v : TangentSpace I y,
    mfderiv I 𝓘(ℝ, Model n) e y (J y v) = complexJ n (mfderiv I 𝓘(ℝ, Model n) e y v)

omit [FiniteDimensional ℝ E] in
/-- A smooth potential read in a standard chart is smooth on the target of the chart. -/
theorem IsStandardChartFor.contDiffOn_comp_symm
    {J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)}
    {n : ℕ} {e : OpenPartialHomeomorph M (Model n)} (he : IsStandardChartFor J n e)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn he.2.1)

/-- In a standard chart, `dᶜφ` is the pullback of the flat `dC` of the potential read in
the chart. -/
theorem manifoldDc_apply_of_isStandardChartFor
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} {e : OpenPartialHomeomorph M (Model n)} (he : IsStandardChartFor J n e)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {y : M} (hy : y ∈ e.source)
    (v : TangentSpace I y) :
    manifoldDc J φ hφ y ![v] =
      dC (φ ∘ e.symm) (e y) ![mfderiv I 𝓘(ℝ, Model n) e y v] := by
  have hev : φ =ᶠ[𝓝 y] (φ ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with p hp
    simp only [Function.comp_apply, e.left_inv hp]
  have hψd : DifferentiableAt ℝ (φ ∘ e.symm) (e y) :=
    ((he.contDiffOn_comp_symm hφ).contDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).differentiableAt (by simp)
  have hed : MDifferentiableAt I 𝓘(ℝ, Model n) e y :=
    (he.1.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hchain : mvfderiv I φ y (J y v) =
      fderiv ℝ (φ ∘ e.symm) (e y) (mfderiv I 𝓘(ℝ, Model n) e y (J y v)) := by
    rw [mvfderiv_congr_of_eventuallyEq hev,
      mvfderiv_comp_apply y hψd.mdifferentiableAt hed, mvfderiv_eq_fderiv]
    rfl
  refine (manifoldDc_apply_vec J hφ y v).trans ?_
  refine Eq.trans ?_ (dC_apply (φ ∘ e.symm) (e y) (mfderiv I 𝓘(ℝ, Model n) e y v)).symm
  rw [hchain, he.2.2 y hy v]

/-- In a standard chart, `ddᶜφ` is the pullback of the flat `ddC` of the potential read in
the chart. -/
theorem manifoldDdc_apply_of_isStandardChartFor [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} {e : OpenPartialHomeomorph M (Model n)} (he : IsStandardChartFor J n e)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {y : M} (hy : y ∈ e.source)
    (v w : TangentSpace I y) :
    manifoldDdc J φ hφ y ![v, w] =
      ddC (φ ∘ e.symm) (e y)
        ![mfderiv I 𝓘(ℝ, Model n) e y v, mfderiv I 𝓘(ℝ, Model n) e y w] := by
  have hψ := he.contDiffOn_comp_symm hφ
  have hψy : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e y) :=
    hψ.contDiffAt (e.open_target.mem_nhds (e.map_source hy))
  have hβ : DifferentiableAt ℝ (dC (φ ∘ e.symm)) (e y) :=
    ((contDiffOn_dC e.open_target hψ).contDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).differentiableAt (by simp)
  have hαβ : ∀ p ∈ e.source, manifoldDc J φ hφ p =
      (dC (φ ∘ e.symm) (e p)).compContinuousLinearMap (mfderiv I 𝓘(ℝ, Model n) e p) := by
    intro p hp
    apply ContinuousAlternatingMap.ext
    intro m
    have hm : m = ![m 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hvec : (⇑(mfderiv I 𝓘(ℝ, Model n) e p) ∘ ![m 0]) =
        ![mfderiv I 𝓘(ℝ, Model n) e p (m 0)] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hm]
    refine (manifoldDc_apply_of_isStandardChartFor J he hφ hp (m 0)).trans ?_
    exact (congrArg (fun m' : Fin 1 → Model n => dC (φ ∘ e.symm) (e p) m') hvec).symm
  have h := DifferentialForm.exteriorDerivative_eq_of_eqOn_pullback e.open_source he.1
    (manifoldDc J φ hφ) (dC (φ ∘ e.symm)) hαβ hy hβ
  rw [← ddC_eq_extDeriv hψy] at h
  have hvec : (⇑(mfderiv I 𝓘(ℝ, Model n) e y) ∘ ![v, w]) =
      ![mfderiv I 𝓘(ℝ, Model n) e y v, mfderiv I 𝓘(ℝ, Model n) e y w] := by
    funext i
    fin_cases i <;> rfl
  unfold manifoldDdc
  rw [h]
  exact congrArg (fun m' : Fin 2 → Model n => ddC (φ ∘ e.symm) (e y) m') hvec

/-- On the source of a standard chart, `ddᶜφ` is invariant under the endomorphism field. -/
theorem manifoldDdc_complexJ_of_isStandardChartFor [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ} {e : OpenPartialHomeomorph M (Model n)} (he : IsStandardChartFor J n e)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {y : M} (hy : y ∈ e.source)
    (v w : TangentSpace I y) :
    manifoldDdc J φ hφ y ![J y v, J y w] = manifoldDdc J φ hφ y ![v, w] := by
  rw [manifoldDdc_apply_of_isStandardChartFor J he hφ hy,
    manifoldDdc_apply_of_isStandardChartFor J he hφ hy, he.2.2 y hy v, he.2.2 y hy w]
  exact ddC_complexJ ((he.contDiffOn_comp_symm hφ).contDiffAt
    (e.open_target.mem_nhds (e.map_source hy))) _ _

/-- If standard charts cover the manifold, `ddᶜφ` is invariant under the endomorphism
field at every point. -/
theorem manifoldDdc_complexJ [BoundarylessManifold I M]
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    {n : ℕ}
    (hJ : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Model n), x ∈ e.source ∧
      IsStandardChartFor J n e)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v w : TangentSpace I x) :
    manifoldDdc J φ hφ x ![J x v, J x w] = manifoldDdc J φ hφ x ![v, w] := by
  obtain ⟨e, hx, he⟩ := hJ x
  exact manifoldDdc_complexJ_of_isStandardChartFor J he hφ hx v w

end Chart

section Atlas

/-- On a manifold modelled on the complex Euclidean model, if the endomorphism field is the
transport of multiplication by `i` through charts of the maximal atlas covering the
manifold, then `ddᶜφ` is invariant under the field at every point. -/
theorem manifoldDdc_complexJ_of_maximalAtlas {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M]
    (J : ContMDiffSection 𝓘(ℝ, Model n) (Model n →L[ℝ] Model n) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] TangentSpace 𝓘(ℝ, Model n) x))
    (hJ : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Model n) ∞ M, x ∈ e.source ∧
      ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, Model n) y,
        mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) e y (J y v) =
          complexJ n (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) e y v))
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (v w : TangentSpace 𝓘(ℝ, Model n) x) :
    manifoldDdc J φ hφ x ![J x v, J x w] = manifoldDdc J φ hφ x ![v, w] := by
  refine manifoldDdc_complexJ J (n := n) (fun x => ?_) hφ x v w
  obtain ⟨e, he, hx, hT⟩ := hJ x
  exact ⟨e, hx, contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he,
    hT⟩

end Atlas

end ComplexDifferential
end DifferentialGeometry
