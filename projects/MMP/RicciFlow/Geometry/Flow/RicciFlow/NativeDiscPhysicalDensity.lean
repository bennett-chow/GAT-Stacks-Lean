/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisDensity

/-! # Transfer from coordinate volume to physical volume -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Use the actual inverse chart and the actual physical volume.
The coordinate volume may have a different normalization. -/
def nativeDiscPhysicalDensityContract (g : SmoothRiemannianMetric II M) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (F : M → ℝ) (D : Set M), Measurable F → MeasurableSet D →
    ∀ (q : ℝ≥0∞) (n : ℕ), Module.finrank ℂ E = n →
    ∀ (p : M) (χ : OpenPartialHomeomorph M (Model n)),
    p ∈ χ.source → χ p = 0 →
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model n) ∞ χ χ.source →
    ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ χ.symm χ.target →
    let ψ := fun z : Fin n → ℂ => χ.symm (WithLp.toLp 2 z)
    ∀ K : Set (Fin n → ℂ), IsCompact K → K ∈ 𝓝 0 →
    K ⊆ WithLp.toLp 2 ⁻¹' χ.target →
    volume.restrict K (ψ ⁻¹' D) = 0 → MemLp (F ∘ ψ) q (volume.restrict K) →
    ψ '' K ∈ 𝓝 p ∧ μ.restrict (ψ '' K) D = 0 ∧ MemLp F q (μ.restrict (ψ '' K))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private lemma physical_change_model {n : ℕ} (e : (Fin n → ℂ) ≃L[ℝ] E)
    (K : Set (Fin n → ℂ)) (D : Set E) (F : E → ℝ) (q : ℝ≥0∞)
    (hD : volume.restrict K (e ⁻¹' D) = 0) (hF : MemLp (F ∘ e) q (volume.restrict K)) :
    (modelHaar (E := E)).restrict (e '' K) D = 0 ∧
    MemLp F q ((modelHaar (E := E)).restrict (e '' K)) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let ν := (volume : Measure (Fin n → ℂ)).map e
  let : Measure.IsAddHaarMeasure ν := e.isAddHaarMeasure_map _
  have hm := Measure.isAddLeftInvariant_eq_smul (modelHaar (E := E)) ν
  rw [← Measure.coe_nnreal_smul] at hm
  have hr : ν.restrict (e '' K) = (volume.restrict K).map e := by
    unfold ν
    rw [he.restrict_map, Set.preimage_image_eq _ e.injective]
  rw [hm, Measure.restrict_smul, hr]
  constructor
  · rw [Measure.smul_apply, he.map_apply, hD, smul_zero]
  exact (he.memLp_map_measure_iff.mpr hF).smul_measure ENNReal.coe_ne_top

private lemma physical_parameter (g : SmoothRiemannianMetric II M)
    (F : M → ℝ) (D : Set M) (hF : Measurable F) (hD : MeasurableSet D)
    (q : ℝ≥0∞) (φ : E → M) (U K : Set E) (ho : IsOpen U) (hk : IsCompact K) (hi : K ⊆ U)
    (hc : ContMDiffOn II II 1 φ U) (hj : InjOn φ K)
    (hz : (modelHaar (E := E)).restrict K (φ ⁻¹' D) = 0)
    (hl : MemLp (F ∘ φ) q ((modelHaar (E := E)).restrict K)) :
    let μ := riemannianVolumeMeasure II M g
    μ.restrict (φ '' K) D = 0 ∧ MemLp F q (μ.restrict (φ '' K)) := by
  intro μ
  let ρ := (modelHaar (E := E)).restrict K
  let v := fun w => ENNReal.ofReal (paramDensity g φ w)
  have hm : AEMeasurable φ (ρ.withDensity v) :=
    ((hc.continuousOn.mono hi).aemeasurable hk.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have ht : Measure.map φ (ρ.withDensity v) = μ.restrict (φ '' K) :=
    map_withDensity_paramDensity g ho hk.measurableSet hi hc hj
  rw [← ht]
  constructor
  · rw [Measure.map_apply_of_aemeasurable hm hD]
    exact withDensity_absolutelyContinuous ρ v hz
  apply (memLp_map_measure_iff hF.aestronglyMeasurable hm).mpr
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn ((continuousOn_paramDensity g ho hc).mono hi)
  apply hl.of_measure_le_smul (ENNReal.ofReal_ne_top (r := C))
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := modelHaar (E := E)) hk.measurableSet] with w hw
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hC w hw))

open private inverse_axes from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart

/-- The chart Jacobian is bounded on the compact parameter set.
Only an upper bound is needed for this direction of transport. -/
theorem native_disc_physical_density (g : SmoothRiemannianMetric II M) :
    nativeDiscPhysicalDensityContract g := by
  unfold nativeDiscPhysicalDensityContract
  intro μ F D hF hD q n hn p χ hp h0 hc hd ψ K hk hnK hi hz hl
  let e : (Fin n → ℂ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ), ← Module.finrank_mul_finrank ℝ ℂ E,
        hn, Module.finrank_fin_fun])
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm
  let B := e.symm.trans L
  let φ := χ.symm ∘ B
  have he : φ ∘ e = ψ := by
    funext z
    change χ.symm (L (e.symm (e z))) = χ.symm (L z)
    rw [e.symm_apply_apply]
  have ht : (0 : Model n) ∈ χ.target := by rw [← h0]; exact χ.map_source hp
  have hsub : e '' K ⊆ B ⁻¹' χ.target := by
    rintro _ ⟨z, h, rfl⟩
    change L (e.symm (e z)) ∈ χ.target
    rw [e.symm_apply_apply]
    exact hi h
  have hc' : ContMDiffOn II II 1 φ (B ⁻¹' χ.target) := by
    intro w hw
    have hb : ContMDiffAt II 𝓘(ℝ, Model n) ∞ B w :=
      contMDiffAt_iff_contDiffAt.mpr B.contDiff.contDiffAt
    exact (((inverse_axes χ hc hd _ hw).1.comp w hb).of_le (by simp)).contMDiffWithinAt
  have hj : InjOn φ (e '' K) :=
    fun _ hx _ hy h => B.injective (χ.symm.injOn (hsub hx) (hsub hy) h)
  have hvol := physical_change_model e K (φ ⁻¹' D) (F ∘ φ) q
    (by rw [← Set.preimage_comp, he]; exact hz)
    (by rw [Function.comp_assoc, he]; exact hl)
  have hres := physical_parameter g F D hF hD q φ _ _
    (χ.open_target.preimage B.continuous) (hk.image e.continuous) hsub hc' hj hvol.1 hvol.2
  rw [Set.image_image, show (fun z => φ (e z)) = ψ from he] at hres
  refine ⟨?_, hres⟩
  have hL : L '' K ∈ 𝓝 (0 : Model n) := by
    have hh : L '' K ∈ 𝓝 (L 0) := L.toHomeomorph.isOpenMap.image_mem_nhds hnK
    rwa [_root_.map_zero] at hh
  have hu := χ.symm.image_mem_nhds ht hL
  rw [show χ.symm 0 = p by rw [← h0, χ.left_inv hp], Set.image_image] at hu
  exact hu

end DifferentialGeometry.PDE.RicciFlow
end
