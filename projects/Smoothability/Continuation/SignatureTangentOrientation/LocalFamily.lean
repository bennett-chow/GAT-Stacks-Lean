import Continuation.SignatureOrientationDerivative.Transition
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.LinearAlgebra.Orientation

/-! A tangent orientation prescribes compatible signed integral local homology coordinates. -/
namespace DifferentialGeometry

theorem orientation_map_trans
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {E F G : Type*} [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F] [AddCommMonoid G] [Module R G]
    {ι : Type*} (A : E ≃ₗ[R] F) (B : F ≃ₗ[R] G) (o : Orientation R E ι) :
    Orientation.map ι (A.trans B) o = Orientation.map ι B (Orientation.map ι A o) := by
  induction o using Module.Ray.ind with
  | h f hf => rfl

end DifferentialGeometry

noncomputable section
open CategoryTheory Set Bundle Module
open scoped Manifold Topology
universe u v w
namespace DifferentialGeometry.Topology
private theorem tangent_trivialization_transition_eq_fderiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (x y p : M) (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source) :
    (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm.trans
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)) : E →L[ℝ] E) =
      fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x p) := by
  have hcomp :
      (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm.trans
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)) : E →L[ℝ] E) =
        tangentCoordChange 𝓘(ℝ, E) x y p := by
    change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy) :
        TangentSpace 𝓘(ℝ, E) p →L[ℝ] E).comp
        (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm :
          E →L[ℝ] TangentSpace 𝓘(ℝ, E) p) = _
    rw [Trivialization.coe_continuousLinearEquivAt_eq',
      Trivialization.symm_continuousLinearEquivAt_eq',
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
      TangentBundle.symmL_trivializationAt_eq_core hx]
    apply ContinuousLinearMap.ext
    intro z
    exact tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := x) (x := p) (y := y) (z := p)
      ⟨⟨by simpa only [extChartAt_source] using hx, mem_extChartAt_source p⟩,
        by simpa only [extChartAt_source] using hy⟩
  simpa only [tangentCoordChange_def, mfld_simps, fderivWithin_univ] using hcomp

theorem integralLocalHomology_chart_maps_eq_det_sign
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (x y p : M) (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x p)).toLinearMap) : ℤ) •
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (ContinuousMap.ofClass (Homeomorph.subRight (chartAt E x p)))
        (show MapsTo (Homeomorph.subRight (chartAt E x p))
          ({chartAt E x p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E x) p hx).hom.hom =
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (ContinuousMap.ofClass (Homeomorph.subRight (chartAt E y p)))
        (show MapsTo (Homeomorph.subRight (chartAt E y p))
          ({chartAt E y p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E y) p hy).hom.hom := by
  let e := chartAt E x
  let f := chartAt E y
  let g := e.symm.trans f
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hd : HasFDerivAt g (tangentCoordChange 𝓘(ℝ, E) x y p) (e p) := by
    change HasFDerivAt ((chartAt E y) ∘ (chartAt E x).symm)
      (tangentCoordChange 𝓘(ℝ, E) x y p) (chartAt E x p)
    simpa only [mfld_simps, hasFDerivWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := x) (y := y) (z := p)
        ⟨by simpa only [extChartAt_source] using hx,
          by simpa only [extChartAt_source] using hy⟩)
  have hd' : HasFDerivAt g.symm (tangentCoordChange 𝓘(ℝ, E) y x p) (g (e p)) := by
    rw [hgp]
    change HasFDerivAt ((chartAt E x) ∘ (chartAt E y).symm)
      (tangentCoordChange 𝓘(ℝ, E) y x p) (chartAt E y p)
    simpa only [mfld_simps, hasFDerivWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := y) (y := x) (z := p)
        ⟨by simpa only [extChartAt_source] using hy,
          by simpa only [extChartAt_source] using hx⟩)
  exact IndexTheory.SpinCIndex.LocalHomologyTransition.normalizedLocalMaps_transition_sign
    e f p hx hy hd.differentiableAt hd'.differentiableAt

open scoped Classical in
private theorem orientation_coordinate_class_transition
    {E : Type u} {F : Type v} {H : Type w}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup H]
    (A B : F ≃ₗ[ℝ] E) (o : Orientation ℝ F (Fin (finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) (c : H) :
    (SignType.sign (LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E)) : ℤ) •
        (if Orientation.map _ A o = ω then c else -c) =
      if Orientation.map _ B o = ω then c else -c := by
  let a := Orientation.map (Fin (finrank ℝ E)) A o
  let b := Orientation.map (Fin (finrank ℝ E)) B o
  have hmap : Orientation.map _ (A.symm.trans B) a = b := by
    rw [DifferentialGeometry.orientation_map_trans]
    change Orientation.map _ B ((Orientation.map _ A).symm (Orientation.map _ A o)) = b
    rw [Equiv.symm_apply_apply]
  have hpos (h : b = a) : 0 < LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) :=
    (Orientation.map_eq_iff_det_pos a (A.symm.trans B) (by simp)).mp (hmap.trans h)
  have hneg (h : b = -a) : LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) < 0 :=
    (Orientation.map_eq_neg_iff_det_neg a (A.symm.trans B) (by simp)).mp (hmap.trans h)
  change (SignType.sign (LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E)) : ℤ) •
    (if a = ω then c else -c) = if b = ω then c else -c
  by_cases ha : a = ω
  · by_cases hb : b = ω
    · rw [ite_eq_left ha, ite_eq_left hb, sign_pos (hpos (hb.trans ha.symm))]
      simp
    · have hb' : b = -ω := (Orientation.ne_iff_eq_neg b ω (by simp)).mp hb
      have hba : b = -a := hb'.trans (congrArg Neg.neg ha).symm
      rw [ite_eq_left ha, ite_eq_right hb, sign_neg (hneg hba)]
      simp
  · have ha' : a = -ω := (Orientation.ne_iff_eq_neg a ω (by simp)).mp ha
    by_cases hb : b = ω
    · have hba : b = -a := (Orientation.ne_iff_eq_neg b a (by simp)).mp
        (fun h => ha (h.symm.trans hb))
      rw [ite_eq_right ha, ite_eq_left hb, sign_neg (hneg hba)]
      simp
    · have hb' : b = -ω := (Orientation.ne_iff_eq_neg b ω (by simp)).mp hb
      rw [ite_eq_right ha, ite_eq_right hb, sign_pos (hpos (hb'.trans ha'.symm))]
      simp

private def normalizedChartLocalIso
    {E M : Type u} [NormedAddCommGroup E] [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (n : ℕ) (p x : M) (hx : x ∈ (chartAt E p).source) :
    integralLocalHomology n x ≅ integralLocalHomology n (0 : E) :=
  integralLocalHomologyOpenPartialHomeomorphIso n (chartAt E p) x hx ≪≫
    integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (chartAt E p x))
      ({chartAt E p x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + chartAt E p x = chartAt E p x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))

private def tangentChartOrientation
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p x : M) (hx : x ∈ (chartAt E p).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))) :
    Orientation ℝ E (Fin (Module.finrank ℝ E)) :=
  Orientation.map _
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv o

open scoped Classical in
private theorem normalized_chart_local_class_coordinate_change
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p q x : M) (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E)) :
    (normalizedChartLocalIso (Module.finrank ℝ E) q x hq).hom.hom
        ((normalizedChartLocalIso (Module.finrank ℝ E) p x hp).inv.hom
          (if tangentChartOrientation p x hp o = ω then c else -c)) =
      if tangentChartOrientation q x hq o = ω then c else -c := by
  let A := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hp)).toLinearEquiv
  let B := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hq)).toLinearEquiv
  let I := normalizedChartLocalIso (Module.finrank ℝ E) p x hp
  let J := normalizedChartLocalIso (Module.finrank ℝ E) q x hq
  let b := if tangentChartOrientation p x hp o = ω then c else -c
  have hI : I.hom.hom (I.inv.hom b) = b :=
    congrArg (fun f => f.hom b) I.inv_hom_id
  have h := LinearMap.congr_fun (integralLocalHomology_chart_maps_eq_det_sign p q x hp hq)
    (I.inv.hom b)
  change (SignType.sign (LinearMap.det
      (fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p x)).toLinearMap) : ℤ) •
    I.hom.hom (I.inv.hom b) = J.hom.hom (I.inv.hom b) at h
  rw [hI] at h
  have hderiv := tangent_trivialization_transition_eq_fderiv p q x hp hq
  have hdet : LinearMap.det
      (fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p x)).toLinearMap =
      LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) :=
    congrArg (fun f : E →L[ℝ] E => LinearMap.det f.toLinearMap) hderiv.symm
  rw [hdet] at h
  exact h.symm.trans (orientation_coordinate_class_transition A B o ω c)

open Classical in
theorem exists_locally_realized_family_of_tangent_orientation_locality
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hlocal : ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
        (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (hUs hx))).toLinearEquiv
          (o x)) =
          (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (mem_chart_source E p))).toLinearEquiv
          (o p))) :
    ∃! μ : ∀ x : M, integralLocalHomology (Module.finrank ℝ E) x,
      (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (ContinuousMap.ofClass (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom) (μ x) =
          if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) ∧
      ∀ p : M, ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
        ∃ a : integralRelativeHomology (Module.finrank ℝ E) Lᶜ,
          ∀ (x : M) (hx : x ∈ L),
            integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
              (show Lᶜ ⊆ ({x}ᶜ : Set M) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let μ (x : M) : integralLocalHomology (Module.finrank ℝ E) x :=
    (normalizedChartLocalIso (Module.finrank ℝ E) x x (mem_chart_source E x)).inv.hom
      (if tangentChartOrientation x x (mem_chart_source E x) (o x) = ω then c else -c)
  have hmaps (p x : M) (hx : x ∈ (chartAt E p).source) :
      (normalizedChartLocalIso (Module.finrank ℝ E) p x hx).hom.hom (μ x) =
        if tangentChartOrientation p x hx (o x) = ω then c else -c :=
    normalized_chart_local_class_coordinate_change x p x (mem_chart_source E x) hx (o x) ω c
  refine ⟨μ, ⟨hmaps, ?_⟩, ?_⟩
  · intro p
    obtain ⟨U, hUs, hU, hpU, hori⟩ := hlocal p
    let d := if tangentChartOrientation p p (mem_chart_source E p) (o p) = ω then c else -c
    obtain ⟨K, hKs, _, hpK, a, ha, _⟩ := exists_compact_chart_neighborhood_class
      (Module.finrank ℝ E) (chartAt E p) p (mem_chart_source E p) d
    obtain ⟨L, hL, hpL, hLU⟩ := exists_compact_between isCompact_singleton
      (isOpen_interior.inter hU) (singleton_subset_iff.mpr ⟨hpK, hpU⟩)
    have hLK : L ⊆ K := hLU.trans (inter_subset_left.trans interior_subset)
    let hKL : MapsTo (ContinuousMap.id M) Kᶜ Lᶜ := compl_subset_compl.mpr hLK
    let b := integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M) hKL a
    refine ⟨L, hL, hpL (mem_singleton p), b, ?_⟩
    intro x hx
    let I := normalizedChartLocalIso (Module.finrank ℝ E) p x (hKs (hLK hx))
    apply I.toLinearEquiv.injective
    change I.hom.hom _ = I.hom.hom (μ x)
    have hpoint := hmaps p x (hKs (hLK hx))
    have hconst : tangentChartOrientation p x (hKs (hLK hx)) (o x) =
        tangentChartOrientation p p (mem_chart_source E p) (o p) :=
      hori x (hLU hx).2
    rw [hconst] at hpoint
    change I.hom.hom (μ x) = d at hpoint
    rw [hpoint]
    let hLx : MapsTo (ContinuousMap.id M) Lᶜ ({x}ᶜ : Set M) :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
    have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp (Module.finrank ℝ E)
      (ContinuousMap.id M) (ContinuousMap.id M) hKL hLx) a
    exact (congrArg I.hom.hom hcomp.symm).trans (ha x (hLK hx))
  · intro ν hν
    funext x
    apply (normalizedChartLocalIso (Module.finrank ℝ E) x x
      (mem_chart_source E x)).toLinearEquiv.injective
    exact (hν.1 x x (mem_chart_source E x)).trans
      (hmaps x x (mem_chart_source E x)).symm


end DifferentialGeometry.Topology
