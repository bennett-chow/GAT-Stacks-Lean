import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve

/-!
# Actual coordinate tangent fields and geodesic correction

Use the native inverse-chart pullback of a constant model field. On the actual
chart image it equals the forward chart differential, is smooth, has vanishing
Lie brackets, and equals the velocity along each coordinate axis. An actual
geodesic equation then gives the diagonal Levi-Civita correction required by
the original connection-Laplacian comparison. No geodesic or correction is
assumed for arbitrary charts. Outside-chart totalization has no smoothness claim.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex
variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The native inverse-chart pullback of a constant model tangent field. -/
def coordinateVectorField (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (v : D) : ∀ y : M, TangentSpace I y :=
  VectorField.mpullback I 𝓘(ℝ, D) Φ.symm (constantModelVectorField v)

private theorem partialDiffeomorph_mdifferentiable
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) :
    Φ.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, D) I :=
  ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩

/-- On the actual source, the constructed field equals the forward differential. -/
theorem coordinateVectorField_apply
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    {z : D} (hz : z ∈ Φ.source) :
    coordinateVectorField Φ v (Φ z) = mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v) := by
  have hinv : (mfderiv I 𝓘(ℝ, D) Φ.symm (Φ z)).inverse =
      mfderiv 𝓘(ℝ, D) I Φ z := by
    apply ContinuousLinearMap.inverse_eq
    · have h := (partialDiffeomorph_mdifferentiable Φ).symm_comp_deriv hz
      change @Eq (D →L[ℝ] D) _ _ at h ⊢
      exact h
    · have h := (partialDiffeomorph_mdifferentiable Φ).comp_symm_deriv (Φ.map_source hz)
      change (mfderiv 𝓘(ℝ, D) I Φ (Φ.toPartialEquiv.symm (Φ z))).comp
        (mfderiv I 𝓘(ℝ, D) Φ.symm (Φ z)) = _ at h
      rw [Φ.left_inv hz] at h
      exact h
  simp only [coordinateVectorField, VectorField.mpullback_apply, hinv,
    constantModelVectorField, tangentSpaceModelContinuousLinearEquiv_symm_apply]
  rfl

variable [IsManifold I ∞ M] [CompleteSpace E]

private theorem constantModelVectorField_smooth (v : D) :
    ContMDiff 𝓘(ℝ, D) (𝓘(ℝ, D).prod 𝓘(ℝ, D)) ∞
      (T% (constantModelVectorField (𝕜 := ℝ) v)) := by
  exact (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const

/-- The actual coordinate field is smooth on the chart target. -/
theorem coordinateVectorField_contMDiffOn
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% (coordinateVectorField Φ v)) Φ.target := by
  intro y hy
  have hinv : (mfderiv I 𝓘(ℝ, D) Φ.symm y).IsInvertible :=
    ⟨(partialDiffeomorph_mdifferentiable Φ).symm.mfderiv hy, rfl⟩
  have hΦ : ContMDiffAt I 𝓘(ℝ, D) ∞ Φ.symm y :=
    (Φ.symm.contMDiffOn y hy).contMDiffAt (Φ.open_target.mem_nhds hy)
  exact ((constantModelVectorField_smooth v).contMDiffAt.mpullback_vectorField_preimage
    hΦ hinv (by simp)).contMDiffWithinAt

/-- Coordinate fields commute on the actual chart target. -/
theorem coordinateVectorField_lieBracket_eq_zero
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v w : D)
    {y : M} (hy : y ∈ Φ.target) :
    VectorField.mlieBracket I (coordinateVectorField Φ v) (coordinateVectorField Φ w) y = 0 := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hΦ : ContMDiffAt I 𝓘(ℝ, D) ∞ Φ.symm y :=
    (Φ.symm.contMDiffOn y hy).contMDiffAt (Φ.open_target.mem_nhds hy)
  have h := VectorField.mpullback_mlieBracket
    ((constantModelVectorField_smooth v).mdifferentiableAt (by simp))
    ((constantModelVectorField_smooth w).mdifferentiableAt (by simp)) hΦ (by simp)
  have hz : VectorField.mlieBracket 𝓘(ℝ, D)
      (constantModelVectorField (𝕜 := ℝ) v) (constantModelVectorField w) = 0 := by
    funext z
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : D => v) (fun _ : D => w) univ z = 0
    simp [VectorField.lieBracketWithin]
  simpa only [hz, VectorField.mpullback_zero, Pi.zero_apply, coordinateVectorField] using h.symm

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- The actual coordinate-axis velocity equals the constructed tangent field. -/
theorem coordinateVectorField_axis_velocity
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    {t : ℝ} (ht : t • v ∈ Φ.source) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ (s • v)) t
      ((NormedSpace.fromTangentSpace t).symm 1) = coordinateVectorField Φ v (Φ (t • v)) := by
  rw [coordinateVectorField_apply Φ v ht]
  let L : ℝ →L[ℝ] D := ContinuousLinearMap.toSpanSingleton ℝ v
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, D) L t :=
    L.contMDiff.mdifferentiableAt one_ne_zero
  change (mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ L) t) (1 : ℝ) =
    (mfderiv 𝓘(ℝ, D) I Φ (t • v)) v
  rw [mfderiv_comp t (Φ.mdifferentiableAt (by simp) ht) hL, L.mfderiv_eq]
  change (mfderiv 𝓘(ℝ, D) I Φ (t • v)) (L 1) = _
  rw [show L 1 = v by simp [L]]

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable [FiniteDimensional ℝ E] [T2Space M]

omit [CompleteSpace E] in
/-- An actual geodesic velocity extension has zero diagonal Levi-Civita derivative. -/
theorem leviCivita_self_eq_zero_of_geodesic_extension
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (X : ∀ y : M, TangentSpace I y)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% X) (γ t))
    (hint : I.IsInteriorPoint (γ t)) (hgeo : HasGeodesicEquationAt g γ t)
    (hvel : ∀ᶠ s in 𝓝 t, X (γ s) =
      mfderiv 𝓘(ℝ, ℝ) I γ s ((NormedSpace.fromTangentSpace s).symm 1)) :
    LeviCivita g X (γ t) (X (γ t)) = 0 := by
  have hzero := derivAlongWithin_velocity_eq_zero_of_hasGeodesicEquationAt
    g γ (J := univ) univ_mem hγ hint hgeo
  have hsame : (LeviCivita g).derivAlongWithin γ (fun s => X (γ s)) univ t =
      (LeviCivita g).derivAlongWithin γ
        (fun s => mfderivWithin 𝓘(ℝ, ℝ) I γ univ s
          ((NormedSpace.fromTangentSpace s).symm 1)) univ t := by
    apply (LeviCivita g).derivAlongWithin_congr_of_eventuallyEq
    · simpa only [nhdsWithin_univ, mfderivWithin_univ] using hvel
    · simpa only [mfderivWithin_univ] using hvel.self_of_nhds
  have hsec := (LeviCivita g).derivAlongWithin_section (J := univ)
    (hγ.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt hX
  rw [mfderivWithin_univ, ← hvel.self_of_nhds] at hsec
  exact hsec.symm.trans (hsame.trans hzero)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem coordinate_axis_smooth
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    {t : ℝ} (ht : t • v ∈ Φ.source) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun s : ℝ => Φ (s • v)) t := by
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, D) ∞ (fun s : ℝ => s • v) :=
    (contDiff_id.smul contDiff_const).contMDiff
  have hΦ : ContMDiffAt 𝓘(ℝ, D) I ∞ Φ (t • v) :=
    (Φ.contMDiffOn _ ht).contMDiffAt (Φ.open_source.mem_nhds ht)
  exact (hΦ.comp t hlin.contMDiffAt).of_le (by norm_num)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem coordinate_axis_velocity_germ
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    {t : ℝ} (ht : t • v ∈ Φ.source) :
    ∀ᶠ s in 𝓝 t, coordinateVectorField Φ v (Φ (s • v)) =
      mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Φ (r • v)) s
        ((NormedSpace.fromTangentSpace s).symm 1) := by
  have hlin : Continuous (fun s : ℝ => s • v) := continuous_id.smul continuous_const
  have hsrc : ∀ᶠ s in 𝓝 t, s • v ∈ Φ.source :=
    hlin.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds ht)
  filter_upwards [hsrc] with s hs
  exact (coordinateVectorField_axis_velocity Φ v hs).symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem coordinate_image_isInteriorPoint
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) {z : D} (hz : z ∈ Φ.source) :
    I.IsInteriorPoint (Φ z) :=
  (Φ.mdifferentiableAt (by simp) hz).isInteriorPoint_of_surjective_mfderiv
    ((partialDiffeomorph_mdifferentiable Φ).mfderiv_surjective hz)
    BoundarylessManifold.isInteriorPoint

omit [CompleteSpace E] in
/-- An actual geodesic axis gives the diagonal correction for the coordinate field. -/
theorem coordinateVectorField_leviCivita_self_eq_zero
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    {t : ℝ} (ht : t • v ∈ Φ.source)
    (hgeo : HasGeodesicEquationAt g (fun s : ℝ => Φ (s • v)) t) :
    LeviCivita g (coordinateVectorField Φ v) (Φ (t • v))
      (coordinateVectorField Φ v (Φ (t • v))) = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (coordinateVectorField Φ v)) (Φ (t • v)) :=
    ((coordinateVectorField_contMDiffOn Φ v).contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source ht))).mdifferentiableAt (by simp)
  exact leviCivita_self_eq_zero_of_geodesic_extension (I := I) g
    (γ := fun s : ℝ => Φ (s • v)) (t := t) (coordinateVectorField Φ v)
    (coordinate_axis_smooth Φ v ht) hX (coordinate_image_isInteriorPoint Φ ht)
    hgeo (coordinate_axis_velocity_germ Φ v ht)

omit [CompleteSpace E] in
/-- Zero-parameter specialization without unfolding a constructed chart. -/
theorem coordinateVectorField_leviCivita_self_eq_zero_at_zero
    (g : SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (v : D)
    (h₀ : (0 : D) ∈ Φ.source)
    (hgeo : HasGeodesicEquationAt g (fun s : ℝ => Φ (s • v)) 0) :
    LeviCivita g (coordinateVectorField Φ v) (Φ 0)
      (coordinateVectorField Φ v (Φ 0)) = 0 := by
  have ht : (0 : ℝ) • v ∈ Φ.source := by simpa only [zero_smul] using h₀
  have h := coordinateVectorField_leviCivita_self_eq_zero g Φ v ht hgeo
  exact Eq.mp (congrArg (fun z : D =>
    LeviCivita g (coordinateVectorField Φ v) (Φ z)
      (coordinateVectorField Φ v (Φ z)) = 0) (zero_smul ℝ v)) h

end IndexTheory.SpinCIndex
