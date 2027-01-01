/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.SmoothCurvature

/-! Curvature of the genuine binary Hermitian metric. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW
/-- The binary local weight is an actual product of positive fibre norms. -/
theorem binary_weight {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    -Real.log (r * s) = -Real.log r + -Real.log s := by
  rw [Real.log_mul hr.ne' hs.ne']
  ring

/-- Binary curvature sum on local native frame norms. -/
theorem binary_weight_ddC {n : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    {r s : Model n → ℝ} (hr : ContDiffOn ℝ ∞ r U) (hs : ContDiffOn ℝ ∞ s U)
    (hrp : ∀ z ∈ U, 0 < r z) (hsp : ∀ z ∈ U, 0 < s z)
    {z : Model n} (hz : z ∈ U) :
    ddC (fun y => -Real.log (r y * s y)) z =
      ddC (fun y => -Real.log (r y)) z + ddC (fun y => -Real.log (s y)) z := by
  have he : (fun y => -Real.log (r y * s y)) =ᶠ[𝓝 z]
      (fun y => -Real.log (r y) + -Real.log (s y)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact binary_weight (hrp y hy) (hsp y hy)
  rw [ddC_congr he]
  exact ddC_add hU (hr.log (fun y hy => (hrp y hy).ne')).neg
    (hs.log (fun y hy => (hsp y hy).ne')).neg hz

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

/-- The binary curvature identity is derived on actual local pure-tensor frames. -/
theorem binary_contract_restricted :
    HermitianLineCurvatureOriginal.BinaryContract (E := E) (V := V) (W := W) := by
  intro h hh k hk
  let : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  let : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  let (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  let : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  let : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  let : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  let : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)
  let rb := binaryRealBundle (V := V) (W := W)
  let := rb
  let g := canonicalBinaryMetric h hh k hk
  have hg : Hermitian g := canonicalBinaryMetric_hermitian h hh k hk
  obtain ⟨Rh, hRh, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := V)
    (by simp) h hh
  obtain ⟨Rk, hRk, _⟩ := canonical_contract_restricted (E := E) (F := ℂ) (V := W)
    (by simp) k hk
  obtain ⟨Rg, hRg, _⟩ := canonical_contract_restricted (E := E) (F := ℂ ⊗[ℂ] ℂ)
    (V := fun x => V x ⊗[ℂ] W x) (by simp) g hg
  refine ⟨rb, g, Rh, Rk, Rg, hRh, hRk, hRg, hg, ?_,
    canonicalBinaryMetric_pair_tmul h hh k hk, canonicalBinaryMetric_norm h hh k hk⟩
  apply ContMDiffSection.ext
  intro x
  let qE := modelIso E
  let e := linearChart qE x
  let bV := trivializationAt ℂ V x
  let bW := trivializationAt ℂ W x
  let D := bV.baseSet ∩ bW.baseSet
  let U := e.target ∩ e.symm ⁻¹' D
  let s := chartFrame (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  let t := chartFrame (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hD : IsOpen D := bV.open_baseSet.inter bW.open_baseSet
  have hU : IsOpen U := e.isOpen_inter_preimage_symm hD
  have hx := mem_linearChart_source qE x
  have hz : e x ∈ U := ⟨e.map_source hx, by
    simpa only [mem_preimage, e.left_inv hx, D, bV, bW, mem_inter_iff] using
      And.intro (mem_baseSet_trivializationAt ℂ V x) (mem_baseSet_trivializationAt ℂ W x)⟩
  have ha := (linearChart_symm_complex qE x).mono (inter_subset_left : U ⊆ e.target)
  have hs0 := chartFrame_contMDiffOn (E := E) (V := V) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have ht0 := chartFrame_contMDiffOn (E := E) (V := W) (ContinuousLinearEquiv.refl ℂ ℂ) x
  have hs := hs0.comp ha (fun y hy => hy.2.1)
  have ht := ht0.comp ha (fun y hy => hy.2.2)
  have hsn : ∀ y ∈ U, s (e.symm y) ≠ 0 := fun y hy =>
    chartFrame_ne_zero _ x _ hy.2.1
  have htn : ∀ y ∈ U, t (e.symm y) ≠ 0 := fun y hy =>
    chartFrame_ne_zero _ x _ hy.2.2
  have hst0 : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun y => TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) y (s y ⊗ₜ[ℂ] t y)) D := by
    intro y hy
    exact (contMDiffAt_tensor_section
      (hs0.contMDiffAt (bV.open_baseSet.mem_nhds hy.1))
      (ht0.contMDiffAt (bW.open_baseSet.mem_nhds hy.2))).contMDiffWithinAt
  have hst := hst0.comp ha (fun y hy => hy.2)
  have hstn : ∀ y ∈ U, s (e.symm y) ⊗ₜ[ℂ] t (e.symm y) ≠ 0 := by
    intro y hy
    exact fun he => (binary_zero_iff _ _ _).mp he |>.elim (hsn y hy) (htn y hy)
  have hr := hRh.1 _ U hU e.symm ha (fun y => s (e.symm y)) hs hsn (e x) hz
  have hk' := hRk.1 _ U hU e.symm ha (fun y => t (e.symm y)) ht htn (e x) hz
  have hg' := hRg.1 _ U hU e.symm ha
    (fun y => s (e.symm y) ⊗ₜ[ℂ] t (e.symm y)) hst hstn (e x) hz
  have hnorm : (fun y => g.inner (e.symm y)
      (s (e.symm y) ⊗ₜ[ℂ] t (e.symm y)) (s (e.symm y) ⊗ₜ[ℂ] t (e.symm y))) =
      (fun y => h.inner (e.symm y) (s (e.symm y)) (s (e.symm y)) *
        k.inner (e.symm y) (t (e.symm y)) (t (e.symm y))) := by
    funext y
    exact canonicalBinaryMetric_norm h hh k hk _ _ _
  have hadd := binary_weight_ddC hU
    (pulledMetricNorm_contDiffOn h e.symm ha (fun y => s (e.symm y)) hs)
    (pulledMetricNorm_contDiffOn k e.symm ha (fun y => t (e.symm y)) ht)
    (fun y hy => h.pos _ _ (hsn y hy)) (fun y hy => k.pos _ _ (htn y hy)) hz
  have hnormlog := congrArg (fun f => ddC (fun y => -Real.log (f y)) (e x)) hnorm
  have heq := hg'.trans (hnormlog.trans hadd)
  rw [← hr, ← hk', e.left_inv hx] at heq
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) :=
    ⟨(isStandardChartFor_linearChart qE x).1.mdifferentiableOn (by simp),
      (isStandardChartFor_linearChart qE x).2.1.mdifferentiableOn (by simp)⟩
  have hinv := hd.symm_comp_deriv hx
  apply ContinuousAlternatingMap.ext
  intro v
  have hval := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
    T (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (v i))) heq
  have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E)) 𝓘(ℝ, E) e.symm (e x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (v i))) = v := by
    funext i
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => A (v i)) hinv
  have hgg := congrArg (Rg x) hv
  have hhh := congrArg (Rh x) hv
  have hkk := congrArg (Rk x) hv
  exact hgg.symm.trans (hval.trans (congrArg₂ (· + ·) hhh hkk))
end HermitianCurvatureCandidates
