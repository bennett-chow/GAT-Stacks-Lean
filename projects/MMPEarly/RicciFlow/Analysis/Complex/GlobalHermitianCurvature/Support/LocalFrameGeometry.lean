/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureConstruction
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.FrameDescent
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci

/-! Actual local frame coordinates and metric weights along arbitrary holomorphic maps. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV
section Coordinates
variable {M : Type uM} [TopologicalSpace M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

/-- A genuine rank-one fibre coordinate, extended only algebraically off the frame domain. -/
def extendedFrameCoordinate (qF : F ≃L[ℂ] ℂ)
    (e : Trivialization F (π F V)) [e.IsLinear ℂ] (y : M) : V y ≃ₗ[ℂ] ℂ := by
  classical
  exact (if hy : y ∈ e.baseSet then e.linearEquivAt ℂ y hy
    else (VectorBundle.continuousLinearEquivAt ℂ F V y).toLinearEquiv).trans qF.toLinearEquiv

/-- On the actual domain no extension enters the coordinate. -/
theorem extendedFrameCoordinate_apply (qF : F ≃L[ℂ] ℂ)
    (e : Trivialization F (π F V)) [e.IsLinear ℂ] {y : M} (hy : y ∈ e.baseSet)
    (v : V y) : extendedFrameCoordinate qF e y v = qF (e ⟨y, v⟩).2 := by
  simp only [extendedFrameCoordinate, dite_eq_left hy, LinearEquiv.trans_apply,
    Trivialization.linearEquivAt_apply, ContinuousLinearEquiv.coe_toLinearEquiv]

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- Coordinates of a dependent holomorphic section remain holomorphic even for
noninjective or ramified base maps. -/
theorem frameCoordinate_contDiffOn {n : ℕ} {U : Set (Model n)}
    (qF : F ≃L[ℂ] ℂ) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (a : Model n → M) (ha : MapsTo a U e.baseSet) (s : ∀ z, V (a z))
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U) :
    ContDiffOn ℂ ∞ (fun z => extendedFrameCoordinate qF e (a z) (s z)) U := by
  have hc := (e.contMDiffOn_iff (fun z hz => e.mem_source.mpr (ha hz))).mp hs
  have hq := qF.contDiff.contMDiff.comp_contMDiffOn hc.2
  apply contMDiffOn_iff_contDiffOn.mp
  apply hq.congr
  intro z hz
  exact extendedFrameCoordinate_apply qF e (ha hz) (s z)
end Coordinates

section Weights
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Restriction of a dependent holomorphic section to real scalars preserves its
original total-space topology and arbitrary base map. -/
theorem pulledSection_contMDiffOn_real {n : ℕ} {U : Set (Model n)}
    (a : Model n → M) (s : ∀ z, V (a z))
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U) :
    ContMDiffOn 𝓘(ℝ, Model n) ((𝓘(ℝ, E)).prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U := by
  intro z hz
  have h := hs z hz
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

/-- Smoothness of the actual physical squared metric norm on the source model. -/
theorem pulledMetricNorm_contDiffOn {n : ℕ} {U : Set (Model n)}
    (h : Metric (E := E) (F := F) (V := V)) (a : Model n → M)
    (ha : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ a U) (s : ∀ z, V (a z))
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U) :
    ContDiffOn ℝ ∞ (fun z => h.inner (a z) (s z) (s z)) U := by
  let := native_contMDiffVectorBundle_real (E := E) (F := F) V
  have har := contMDiffOn_restrict_scalars ha
  have hsr := pulledSection_contMDiffOn_real a s hs
  have hg := h.contMDiff.comp_contMDiffOn har
  have hh := ContMDiffOn.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
    (E₁ := V) (E₂ := V) (E₃ := fun _ : M => ℝ) (b := a)
    (ψ := fun z => h.inner (a z)) (v := s) (w := s) hg hsr hsr
  apply contMDiffOn_iff_contDiffOn.mp
  intro z hz
  exact (contMDiffWithinAt_totalSpace.mp (hh z hz)).2

variable [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- Frame independence along any holomorphic base map is derived from native
metric positivity, Hermitian symmetry, and holomorphic coordinate quotients. -/
theorem pulledFrames_ddC_eq {n : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    (h : Metric (E := E) (F := F) (V := V)) (hh : Hermitian h)
    (qF : F ≃L[ℂ] ℂ) (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (a : Model n → M) (ha : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E) ∞ a U)
    (hmap : MapsTo a U e.baseSet) (s t : ∀ z, V (a z))
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U)
    (ht : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (t z)) U)
    (hsn : ∀ z ∈ U, s z ≠ 0) (htn : ∀ z ∈ U, t z ≠ 0)
    {z : Model n} (hz : z ∈ U) :
    ddC (fun y => -Real.log (h.inner (a y) (t y) (t y))) z =
      ddC (fun y => -Real.log (h.inner (a y) (s y) (s y))) z := by
  apply local_frame_weight_descent hU (fun y => h.inner (a y))
    (fun y => h.symm (a y)) (fun y => hh (a y)) (fun y => h.pos (a y))
    (fun y => extendedFrameCoordinate qF e (a y)) s t hsn htn
  · exact frameCoordinate_contDiffOn qF e a hmap s hs
  · exact frameCoordinate_contDiffOn qF e a hmap t ht
  · exact pulledMetricNorm_contDiffOn h a ha s hs
  · exact hz
end Weights
end HermitianCurvatureCandidates
