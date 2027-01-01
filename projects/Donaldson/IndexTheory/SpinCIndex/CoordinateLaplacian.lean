import IndexTheory.SpinCIndex.CoordinateCalculus
import IndexTheory.SpinCIndex.CoordinateConnectionJet
import IndexTheory.SpinCIndex.ConnectionColumnLaplacian

/-!
# The original bundle Laplacian in a radial normal frame

Radial gauge and the actual half-curvature jet imply vanishing of every
diagonal first connection derivative at the center. The same original bundle
Laplacian then becomes the second derivatives of its actual column pullback.
The chart's orthonormal center differential and diagonal geodesic correction
remain geometric inputs here; the prescribed exponential-frame factory supplies
them. No coordinate operator formula is assumed.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I 1 F V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V] in
private theorem coordinate_coframe_germ
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    {u : E} (hu : u ∈ Φ.source)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target) :
    ∀ᶠ y in 𝓝 (Φ u), ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) y := by
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hu)] with y hy
  intro ξ
  exact ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds hy)).of_le (by norm_num)

omit [T2Space M] in
private theorem coordinate_field_germ
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) {u : E} (hu : u ∈ Φ.source) (v : E) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (coordinateVectorField Φ v)) (Φ u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ((coordinateVectorField_contMDiffOn Φ v).contMDiffAt
    (Φ.open_target.mem_nhds (Φ.map_source hu))).of_le (by simp)

/-- Radial gauge makes the actual diagonal first connection derivative zero.
The curvature term vanishes by its same-vector commutator, not by assuming flatness. -/
theorem coordinate_radial_columnConnection_diagonal_derivative_zero
    (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (h₀ : (0 : E) ∈ Φ.source)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target)
    (ha : ContDiffAt ℝ 2 (pulledColumnConnectionForm cov q Φ) 0)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0) (v : E) :
    mvfderiv I (fun y => columnConnectionForm cov q y (coordinateVectorField Φ v y))
      (Φ 0) (coordinateVectorField Φ v (Φ 0)) = 0 := by
  have hfield := coordinate_field_germ Φ h₀ v
  have hcoeff := (contMDiffAt_columnConnectionForm_vectorField cov q
    (coordinate_coframe_germ q Φ h₀ hq) (coordinateVectorField Φ v) hfield).mdifferentiableAt (by simp)
  have heq : (fun z => pulledColumnConnectionForm cov q Φ z v) =ᶠ[𝓝 (0 : E)]
      (fun z => columnConnectionForm cov q (Φ z) (coordinateVectorField Φ v (Φ z))) := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with z hz
    simp only [pulledColumnConnectionForm, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, coordinateVectorField_apply Φ v hz]
  have hd := congrArg (fun L : E →L[ℝ] (F →L[ℝ] F) => L v) heq.fderiv_eq
  rw [fderiv_clm_apply (ha.differentiableAt (by norm_num)) (differentiableAt_const v)] at hd
  change pulledColumnConnectionForm cov q Φ 0 (fderiv ℝ (fun _ : E => v) 0 v) +
    fderiv ℝ (pulledColumnConnectionForm cov q Φ) 0 v v = _ at hd
  rw [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, zero_add] at hd
  have hz : fderiv ℝ (pulledColumnConnectionForm cov q Φ) 0 v v = 0 := by
    ext ξ
    simpa only [sub_self, map_zero, smul_zero, zero_apply] using
      coordinate_radial_columnConnection_first_jet cov q Φ h₀ hq ha hrad v v ξ
  exact (mvfderiv_coordinateVectorField Φ h₀ hcoeff v).trans (hd.symm.trans hz)

/-- The same original bundle Laplacian is the ordinary diagonal second
derivative in an actual radial coframe and normal chart. All connection and
directional-derivative side conditions are derived from local smoothness. -/
theorem coordinate_radial_rawBundleConnLap_pullback
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (h₀ : (0 : E) ∈ Φ.source)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun v : TotalSpace F V => (v.proj, q v.proj v.2)) (TotalSpace.proj ⁻¹' Φ.target))
    (ha : ContDiffAt ℝ 2 (pulledColumnConnectionForm cov q Φ) 0)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (Φ 0))
    (v : Fin (Module.finrank ℝ E) → E)
    (he : ∀ i j, g.inner (Φ 0) (coordinateVectorField Φ (v i) (Φ 0))
      (coordinateVectorField Φ (v j) (Φ 0)) = if i = j then 1 else 0)
    (hLC : ∀ i, LeviCivita g (coordinateVectorField Φ (v i)) (Φ 0)
      (coordinateVectorField Φ (v i) (Φ 0)) = 0) :
    q (Φ 0) (rawBundleConnLap g cov σ (Φ 0)) =
      ∑ i, fderiv ℝ (fderiv ℝ (fun z => q (Φ z) (σ (Φ z)))) 0 (v i) (v i) := by
  have hqg := coordinate_coframe_germ q Φ h₀ hq
  have hfield (i : Fin (Module.finrank ℝ E)) := coordinate_field_germ Φ h₀ (v i)
  have hcoeff (i : Fin (Module.finrank ℝ E)) :=
    (contMDiffAt_columnConnectionForm_vectorField cov q hqg
      (coordinateVectorField Φ (v i)) (hfield i)).mdifferentiableAt (by simp)
  have hW : ContMDiffAt I 𝓘(ℝ, F) 2 (fun y => q y (σ y)) (Φ 0) := by
    have hx : (⟨Φ 0, σ (Φ 0)⟩ : TotalSpace F V) ∈ TotalSpace.proj ⁻¹' Φ.target := Φ.map_source h₀
    have hforward := hf.contMDiffAt ((Φ.open_target.preimage
      (FiberBundle.continuous_proj F V : Continuous (TotalSpace.proj : TotalSpace F V → M))).mem_nhds
      hx)
    exact ((hforward.of_le (by norm_num)).comp (Φ 0) hσ).snd
  have hzero := coordinate_radial_columnConnection_zero cov q Φ h₀
    (ha.differentiableAt (by norm_num)) hrad
  apply column_rawBundleConnLap_pullback g cov q
    (hqg.mono (fun _ hy ξ => (hy ξ).of_le (by norm_num))) hσ
    (fun i => coordinateVectorField Φ (v i)) he
    (fun i => (hfield i).mdifferentiableAt (by simp)) hW hcoeff
    (fun i => (contMDiffAt_mvfderiv_coordinateVectorField Φ h₀ hW (v i)).mdifferentiableAt (by simp))
    (fun i => by rw [hzero]; rfl) ?_ hLC v
    (((Φ.contMDiffOn _ h₀).contMDiffAt (Φ.open_source.mem_nhds h₀)).of_le (by norm_num))
  · intro i
    filter_upwards [Φ.open_source.mem_nhds h₀] with z hz
    exact (coordinateVectorField_apply Φ (v i) hz).symm
  · exact Finset.sum_eq_zero (fun i _ =>
      coordinate_radial_columnConnection_diagonal_derivative_zero cov q Φ h₀ hq ha hrad (v i))

end IndexTheory.SpinCIndex
