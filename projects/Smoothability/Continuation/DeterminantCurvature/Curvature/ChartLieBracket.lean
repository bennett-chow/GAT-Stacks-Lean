import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Continuation.DeterminantCurvature.Curvature.ChartScalar

/-! Selected original DG curvature declarations.
Fixed source: 7db0890ae8b8a4803caf7d81b52bf70c072591c5.
Exact original ranges and adaptations are recorded in Evidence/donor-provenance.json. -/


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma mpullbackWithin_extChartAt_symm_eq_chartE_repr_symm
    {x : M} (V : Π y : M, TangentSpace I y) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I) y =
      (chartESectionRepr (I := I) x V ∘ (extChartAt I x).symm) y := by
  classical
  set φ := extChartAt I x with hφ
  have hsymm_source : φ.symm y ∈ φ.source := φ.map_target hy
  have hsymm_chart : φ.symm y ∈ (chartAt H x).source := by
    rw [← extChartAt_source (I := I) (x := x)]; exact hsymm_source
  have hAB :
      (mfderiv I 𝓘(ℝ, E) φ (φ.symm y)).comp
          (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y) = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := x) hy
  have hBA :
      (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y).comp
          (mfderiv I 𝓘(ℝ, E) φ (φ.symm y)) = ContinuousLinearMap.id ℝ _ :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := x) hy
  have hinv_eq :
      (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y).inverse =
        mfderiv I 𝓘(ℝ, E) φ (φ.symm y) :=
    ContinuousLinearMap.inverse_eq hBA hAB
  change (mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y).inverse (V (φ.symm y)) =
       chartESectionRepr (I := I) x V (φ.symm y)
  rw [hinv_eq]
  rw [show (chartESectionRepr (I := I) x V (φ.symm y)) =
        (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (φ.symm y) (V (φ.symm y))
      from rfl,
      ← TangentBundle.continuousLinearMapAt_trivializationAt
        (𝕜 := ℝ) (I := I) (x₀ := x) (x := φ.symm y) hsymm_chart]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma mpullbackWithin_extChartAt_symm_eventuallyEq_chartE_repr_symm
    {x : M} (V : Π y : M, TangentSpace I y)
    (hxint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E)) :
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I) =ᶠ[𝓝 (extChartAt I x x)]
      chartESectionRepr (I := I) x V ∘ (extChartAt I x).symm := by
  classical
  have htgt_nhds : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hxint) interior_subset
  filter_upwards [htgt_nhds] with y hy
  exact mpullbackWithin_extChartAt_symm_eq_chartE_repr_symm V hy

omit [FiniteDimensional ℝ E] in
private lemma mlieBracket_eq_chart_fderiv_diff_tangent_at_center
    (x : M) (X Y : Π y : M, TangentSpace I y)
    (hxint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    :
    VectorField.mlieBracket I X Y x =
      fderiv ℝ (chartESectionRepr (I := I) x Y ∘ (extChartAt I x).symm)
          (extChartAt I x x) (X x)
        - fderiv ℝ (chartESectionRepr (I := I) x X ∘ (extChartAt I x).symm)
            (extChartAt I x x) (Y x) := by
  classical
  set φ := extChartAt I x with hφ
  have hrange_nhds : range I ∈ 𝓝 (extChartAt I x x) := by
    have hsubset : (extChartAt I x).target ⊆ range I := extChartAt_target_subset_range x
    exact Filter.mem_of_superset
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hxint) interior_subset)
      hsubset
  have hmfderiv_self :
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) x = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self (𝕜 := ℝ) (I := I) (x := x)
  have hVE_at :
      VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I) (extChartAt I x x) = X x := by
    rw [VectorField.mpullbackWithin_apply]
    rw [show φ.symm (φ x) = x from extChartAt_to_inv (I := I) (x := x)]
    exact mfderivWithin_extChartAt_symm_inverse_apply (𝕜 := ℝ) (I := I) (x := x) (X x)
  have hWE_at :
      VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm Y (range I) (extChartAt I x x) = Y x := by
    rw [VectorField.mpullbackWithin_apply]
    rw [show φ.symm (φ x) = x from extChartAt_to_inv (I := I) (x := x)]
    exact mfderivWithin_extChartAt_symm_inverse_apply (𝕜 := ℝ) (I := I) (x := x) (Y x)
  have hVE_eq :
      fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X (range I)) (extChartAt I x x) =
        fderiv ℝ (chartESectionRepr (I := I) x X ∘ (extChartAt I x).symm)
          (extChartAt I x x) :=
    Filter.EventuallyEq.fderiv_eq
      (mpullbackWithin_extChartAt_symm_eventuallyEq_chartE_repr_symm (x := x) X hxint)
  have hWE_eq :
      fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm Y (range I)) (extChartAt I x x) =
        fderiv ℝ (chartESectionRepr (I := I) x Y ∘ (extChartAt I x).symm)
          (extChartAt I x x) :=
    Filter.EventuallyEq.fderiv_eq
      (mpullbackWithin_extChartAt_symm_eventuallyEq_chartE_repr_symm (x := x) Y hxint)
  change VectorField.mlieBracketWithin I X Y univ x =
        fderiv ℝ (chartESectionRepr (I := I) x Y ∘ (extChartAt I x).symm)
            (extChartAt I x x) (X x)
          - fderiv ℝ (chartESectionRepr (I := I) x X ∘ (extChartAt I x).symm)
              (extChartAt I x x) (Y x)
  rw [VectorField.mlieBracketWithin_apply]
  rw [Set.preimage_univ, Set.univ_inter]
  erw [VectorField.lieBracketWithin_of_mem_nhds (𝕜 := ℝ) hrange_nhds]
  rw [hmfderiv_self]
  erw [ContinuousLinearMap.inverse_id]
  unfold VectorField.lieBracket
  rw [hVE_at, hWE_at, hVE_eq, hWE_eq]
  rfl

omit [FiniteDimensional ℝ E] in
theorem mlieBracket_eq_chart_fderiv_diff_at_center
    (x : M) (X Y : Π y : M, TangentSpace I y)
    (hxint : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E)) :
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        (VectorField.mlieBracket I X Y x) =
      fderiv ℝ (chartESectionRepr (I := I) x Y ∘ (extChartAt I x).symm)
          (extChartAt I x x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
        - fderiv ℝ (chartESectionRepr (I := I) x X ∘ (extChartAt I x).symm)
            (extChartAt I x x)
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x)) := by
  have h := congrArg
    (fun v : TangentSpace I x => tangentSpaceModelContinuousLinearEquiv (I := I) x v)
    (mlieBracket_eq_chart_fderiv_diff_tangent_at_center (I := I) x X Y hxint)
  exact h

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_scalar_along_eventuallyEq_chart_fderiv
    (x : M) (f : M → ℝ) (Y : Π b : M, TangentSpace I b)
    (hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (fun b : M => mvfderiv (I := I) f b (Y b)) =ᶠ[𝓝 x]
      (fun y : E => fderiv ℝ (f ∘ (extChartAt I x).symm) y
        (chartESectionRepr (I := I) x Y ((extChartAt I x).symm y))) ∘ (extChartAt I x) := by
  classical
  set φ := extChartAt I x with hφ
  have hint_open : IsOpen (interior ((extChartAt I x).target : Set E)) := isOpen_interior
  have hsrc_extChart : x ∈ φ.source := mem_extChartAt_source x
  have hsrc_chart : x ∈ (chartAt H x).source := mem_chart_source H x
  have hφsource_nhds : φ.source ∈ 𝓝 x :=
    extChartAt_source_mem_nhds' (I := I) hsrc_extChart
  have hφ_cont : ContinuousAt φ x := by
    apply (continuousAt_extChartAt' (I := I) (x := x) hsrc_extChart)
  have hφ_pre_nhds : φ ⁻¹' (interior φ.target) ∈ 𝓝 x :=
    hφ_cont.preimage_mem_nhds (hint_open.mem_nhds hx_int)
  have hf_eventually_cmd : ∀ᶠ b in 𝓝 x, ContMDiffAt I 𝓘(ℝ) 2 f b :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := (2 : WithTop ℕ∞))
      (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hf
  have hf_eventually_mdiff : ∀ᶠ b in 𝓝 x, MDiffAt f b := by
    filter_upwards [hf_eventually_cmd] with b hb
    exact hb.mdifferentiableAt (by simp)
  filter_upwards [hφsource_nhds, hφ_pre_nhds, hf_eventually_mdiff] with b hb_source hb_int hb_mdiff
  have hb_source_chart : b ∈ (chartAt H x).source := by
    rwa [extChartAt_source] at hb_source
  change mvfderiv (I := I) f b (Y b) =
    fderiv ℝ (f ∘ φ.symm) (φ b) (chartESectionRepr (I := I) x Y (φ.symm (φ b)))
  rw [show φ.symm (φ b) = b from φ.left_inv hb_source]
  rw [mfderiv_scalar_eq_chart_fderiv (I := I) (α := x) (f := f) (x := b)
      hb_source_chart hb_int hb_mdiff (Y b)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem mfderiv_scalar_along_eq_chart_fderiv
    {x : M} {X Y : Π b : M, TangentSpace I b}
    (hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E))
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hY : MDiffAt (T% Y) x) :
    mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (Y b)) x (X x) =
      fderiv ℝ
        (fun y : E => fderiv ℝ (f ∘ (extChartAt I x).symm) y
          (chartESectionRepr (I := I) x Y ((extChartAt I x).symm y)))
        (extChartAt I x x)
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)) := by
  classical
  set φ := extChartAt I x with hφ
  set ftilde : E → ℝ := f ∘ φ.symm with hftilde
  set Ychart : E → E := chartESectionRepr (I := I) x Y ∘ φ.symm with hYchart
  set Gtilde : E → ℝ := fun y => fderiv ℝ ftilde y (Ychart y) with hGtilde
  set scalarAlong : M → ℝ := fun b => mvfderiv (I := I) f b (Y b)
  have hsrc_extChart : x ∈ φ.source := mem_extChartAt_source x
  have hsrc_chart : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hint_open : IsOpen (interior ((extChartAt I x).target : Set E)) := isOpen_interior
  have htgt_nhds : (extChartAt I x).target ∈ 𝓝 (φ x) :=
    Filter.mem_of_superset (hint_open.mem_nhds hx_int) interior_subset
  have hrange_nhds : range I ∈ 𝓝 (φ x) :=
    Filter.mem_of_superset htgt_nhds (extChartAt_target_subset_range x)
  have hLHS_eventually : scalarAlong =ᶠ[𝓝 x] Gtilde ∘ φ := by
    simpa [scalarAlong, Gtilde, ftilde, Ychart, φ] using
      mfderiv_scalar_along_eventuallyEq_chart_fderiv x f Y hx_int hf
  have hLHS_eq :
      mvfderiv (I := I) scalarAlong x =
        mvfderiv (I := I) (Gtilde ∘ φ) x := by
    unfold mvfderiv
    rw [hLHS_eventually.self_of_nhds]
    rw [Filter.EventuallyEq.mfderiv_eq hLHS_eventually]
    rfl
  have hφ_mdiff : MDiffAt φ x := mdifferentiableAt_extChartAt (I := I) (x := x) hsrc_chart
  have hftilde_cmd : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ftilde (range I) (φ x) :=
    (contMDiffAt_iff_source_of_mem_source (n := (2 : WithTop ℕ∞))
      (x := x) (x' := x) (f := f) hsrc_chart).mp hf
  have hftilde_cmdAt : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ftilde (φ x) :=
    hftilde_cmd.contMDiffAt hrange_nhds
  have hftilde_cda : ContDiffAt ℝ 2 ftilde (φ x) :=
    contMDiffAt_iff_contDiffAt.mp hftilde_cmdAt
  have h_one_le_two : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞) := by norm_num
  have hfderiv_ftilde_cda : ContDiffAt ℝ 1 (fderiv ℝ ftilde) (φ x) :=
    hftilde_cda.fderiv_right (m := 1) h_one_le_two
  have hfderiv_ftilde_diff : DifferentiableAt ℝ (fderiv ℝ ftilde) (φ x) :=
    hfderiv_ftilde_cda.differentiableAt one_ne_zero
  have hYchart_diff : DifferentiableAt ℝ Ychart (φ x) :=
    (mdifferentiableAt_section_iff_chartE_fderiv (I := I) x Y hsrc_chart hxbase hx_int).mp hY
  have hGtilde_diff : DifferentiableAt ℝ Gtilde (φ x) :=
    hfderiv_ftilde_diff.clm_apply hYchart_diff
  have hGtilde_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) Gtilde (φ x) :=
    hGtilde_diff.mdifferentiableAt
  have hchain :
      mfderiv I 𝓘(ℝ) (Gtilde ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) Gtilde (φ x)).comp (mfderiv I 𝓘(ℝ, E) φ x) :=
    mfderiv_comp x hGtilde_mdiff hφ_mdiff
  have hmf_to_fderiv :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) Gtilde (φ x) = fderiv ℝ Gtilde (φ x) :=
    mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := ℝ) (f := Gtilde) (x := φ x)
  have hφ_id : mfderiv I 𝓘(ℝ, E) (extChartAt I x) x = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self (𝕜 := ℝ) (I := I) (x := x)
  change mvfderiv (I := I) scalarAlong x (X x) = _
  rw [hLHS_eq]
  unfold mvfderiv
  rw [ContinuousLinearMap.comp_apply, hchain, hmf_to_fderiv]
  change (NormedSpace.fromTangentSpace _)
      ((fderiv ℝ Gtilde (φ x))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) (X x))) =
    fderiv ℝ Gtilde (φ x)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
  rw [hφ_id]
  rfl


omit [FiniteDimensional ℝ E] in
theorem mvfderiv_apply_mlieBracket
    {x : M} {X Y : Π b : M, TangentSpace I b}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E)) :
    mvfderiv (I := I) f x (VectorField.mlieBracket I X Y x) =
      mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (Y b)) x (X x) -
        mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (X b)) x (Y x) := by
  classical
  set φ := extChartAt I x with hφ
  set ftilde : E → ℝ := f ∘ φ.symm with hftilde
  set Xchart : E → E := chartESectionRepr (I := I) x X ∘ φ.symm with hXchart
  set Ychart : E → E := chartESectionRepr (I := I) x Y ∘ φ.symm with hYchart
  have hsrc_chart : x ∈ (chartAt H x).source := mem_chart_source H x
  have hsrc_extChart : x ∈ φ.source := mem_extChartAt_source x
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hint_open : IsOpen (interior ((extChartAt I x).target : Set E)) := isOpen_interior
  have htgt_nhds : (extChartAt I x).target ∈ 𝓝 (φ x) :=
    Filter.mem_of_superset (hint_open.mem_nhds hx_int) interior_subset
  have hrange_nhds : range I ∈ 𝓝 (φ x) :=
    Filter.mem_of_superset htgt_nhds (extChartAt_target_subset_range x)
  have hftilde_cmd : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ftilde (range I) (φ x) :=
    (contMDiffAt_iff_source_of_mem_source (n := (2 : WithTop ℕ∞))
      (x := x) (x' := x) (f := f) hsrc_chart).mp hf
  have hftilde_cmdAt : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ftilde (φ x) :=
    hftilde_cmd.contMDiffAt hrange_nhds
  have hftilde_cda : ContDiffAt ℝ 2 ftilde (φ x) :=
    contMDiffAt_iff_contDiffAt.mp hftilde_cmdAt
  have hXchart_diff : DifferentiableAt ℝ Xchart (φ x) :=
    (mdifferentiableAt_section_iff_chartE_fderiv (I := I) x X hsrc_chart hxbase hx_int).mp hX
  have hYchart_diff : DifferentiableAt ℝ Ychart (φ x) :=
    (mdifferentiableAt_section_iff_chartE_fderiv (I := I) x Y hsrc_chart hxbase hx_int).mp hY
  have hxsymm : φ.symm (φ x) = x := φ.left_inv hsrc_extChart
  have htriv_eq :
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) x =
        (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt
      (𝕜 := ℝ) (I := I) (x₀ := x) (x := x) hsrc_chart).symm
  have hid : mfderiv I 𝓘(ℝ, E) (extChartAt I x) x = ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self (𝕜 := ℝ) (I := I) (x := x)
  have htriv_id : trivToE (I := I) x x = ContinuousLinearMap.id ℝ _ := by
    change (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ _
    rw [← htriv_eq, hid]
  have htriv_model (v : TangentSpace I x) :
      trivToE (I := I) x x v =
        tangentSpaceModelContinuousLinearEquiv (I := I) x v := by
    rw [htriv_id]
    rfl
  have hXchart_at :
      Xchart (φ x) = tangentSpaceModelContinuousLinearEquiv (I := I) x (X x) := by
    change chartESectionRepr (I := I) x X (φ.symm (φ x)) = _
    rw [hxsymm]
    change trivToE (I := I) x x (X x) = _
    exact htriv_model (X x)
  have hYchart_at :
      Ychart (φ x) = tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x) := by
    change chartESectionRepr (I := I) x Y (φ.symm (φ x)) = _
    rw [hxsymm]
    change trivToE (I := I) x x (Y x) = _
    exact htriv_model (Y x)
  have hbracket_chart :
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (VectorField.mlieBracket I X Y x) =
        fderiv ℝ Ychart (φ x)
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
          - fderiv ℝ Xchart (φ x)
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x)) :=
    mlieBracket_eq_chart_fderiv_diff_at_center x X Y hx_int
  have hsymm : IsSymmSndFDerivAt ℝ ftilde (φ x) :=
    hftilde_cda.isSymmSndFDerivAt (by simp)
  have hftilde_lieBracket :
      fderiv ℝ ftilde (φ x) (VectorField.lieBracket ℝ Xchart Ychart (φ x)) =
        fderiv ℝ (fun y => fderiv ℝ ftilde y (Ychart y)) (φ x) (Xchart (φ x)) -
          fderiv ℝ (fun y => fderiv ℝ ftilde y (Xchart y)) (φ x) (Ychart (φ x)) :=
    VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt hftilde_cda hsymm
      hYchart_diff hXchart_diff
  have hf_mdiff : MDiffAt f x := hf.mdifferentiableAt (by simp)
  have hsub_X :
      tangentSpaceModelContinuousLinearEquiv (I := I) x (X x) = Xchart (φ x) :=
    hXchart_at.symm
  have hsub_Y :
      tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x) = Ychart (φ x) :=
    hYchart_at.symm
  have hLHS_chart :
      mvfderiv (I := I) f x (VectorField.mlieBracket I X Y x) =
        fderiv ℝ ftilde (φ x)
          (trivToE (I := I) x x (VectorField.mlieBracket I X Y x)) := by
    rw [mfderiv_scalar_eq_chart_fderiv (I := I) x f hsrc_chart hx_int hf_mdiff
        (VectorField.mlieBracket I X Y x), htriv_id]
  have hRHS_chart_Y :
      mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (Y b)) x (X x) =
        fderiv ℝ (fun y => fderiv ℝ ftilde y (Ychart y)) (φ x) (Xchart (φ x)) := by
    rw [hXchart_at]
    simpa [ftilde, Ychart, φ] using
      mfderiv_scalar_along_eq_chart_fderiv (X := X) (Y := Y) hx_int hf hY
  have hRHS_chart_X :
      mvfderiv (I := I) (fun b => mvfderiv (I := I) f b (X b)) x (Y x) =
        fderiv ℝ (fun y => fderiv ℝ ftilde y (Xchart y)) (φ x) (Ychart (φ x)) := by
    rw [hYchart_at]
    simpa [ftilde, Xchart, φ] using
      mfderiv_scalar_along_eq_chart_fderiv (X := Y) (Y := X) hx_int hf hX
  rw [hLHS_chart, htriv_model, hbracket_chart, hRHS_chart_Y, hRHS_chart_X]
  have hlie_unfold :
      VectorField.lieBracket ℝ Xchart Ychart (φ x) =
        fderiv ℝ Ychart (φ x) (Xchart (φ x)) - fderiv ℝ Xchart (φ x) (Ychart (φ x)) := rfl
  rw [show fderiv ℝ Ychart (φ x)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
          - fderiv ℝ Xchart (φ x)
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x)) =
        VectorField.lieBracket ℝ Xchart Ychart (φ x) by
        rw [hsub_X, hsub_Y]; exact hlie_unfold.symm]
  exact hftilde_lieBracket

end Connection
end Geometry
end DifferentialGeometry
