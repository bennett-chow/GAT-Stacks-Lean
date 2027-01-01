/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianSectionCapacity
import DifferentialGeometry.Tensor.Product.Section
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorPower.Basic

/-! Hermitian tensor metrics and native tensor-power geometry on complex line bundles. -/
noncomputable section
open Bundle Set Manifold Topology
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace GlobalHermitianTensorPower
universe uE uM uV
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- The original algebraic tensor-power fibre, including degree zero. -/
abbrev PowerFiber (m : ℕ) (x : M) := TensorPower ℂ m (V x)

/-- Only native geometric structures, to be CONSTRUCTED, on the actual power fibre.
No metric, norm-product law, overlap equality or target smoothness is a premise. -/
structure PowerGeometry (m : ℕ) where
  /-- The topology on each actual tensor-power fibre. -/
  fiberTop : ∀ x, TopologicalSpace (PowerFiber (V := V) m x)
  /-- The topology on the actual total space. -/
  totalTop : TopologicalSpace (TotalSpace ℂ (PowerFiber (V := V) m))
  /-- Continuity of addition for the chosen fibre topology. -/
  addTop : letI (x : M) := fiberTop x
    ∀ x, IsTopologicalAddGroup (PowerFiber (V := V) m x)
  /-- Continuity of complex scalar multiplication. -/
  complexScalar : letI (x : M) := fiberTop x
    ∀ x, ContinuousSMul ℂ (PowerFiber (V := V) m x)
  /-- Continuity of constant real scalar multiplication. -/
  realScalar : letI (x : M) := fiberTop x
    ∀ x, ContinuousConstSMul ℝ (PowerFiber (V := V) m x)
  /-- The Hausdorff property of each chosen fibre topology. -/
  t2 : letI (x : M) := fiberTop x
    ∀ x, T2Space (PowerFiber (V := V) m x)
  /-- The native locally trivial bundle structure. -/
  fiberBundle : letI (x : M) := fiberTop x
    letI := totalTop
    FiberBundle ℂ (PowerFiber (V := V) m)
  /-- The complex linear bundle structure. -/
  complexBundle : letI (x : M) := fiberTop x
    letI := totalTop
    letI := fiberBundle
    VectorBundle ℂ ℂ (PowerFiber (V := V) m)
  /-- The real linear bundle structure on the same fibres. -/
  realBundle : letI (x : M) := fiberTop x
    letI := totalTop
    letI := fiberBundle
    VectorBundle ℝ ℂ (PowerFiber (V := V) m)
  /-- The smooth complex bundle structure. -/
  complexSmooth : letI (x : M) := fiberTop x
    letI := totalTop
    letI := fiberBundle
    letI := complexBundle
    ContMDiffVectorBundle ∞ ℂ (PowerFiber (V := V) m) 𝓘(ℂ, E)
  /-- The smooth real bundle structure. -/
  realSmooth : letI (x : M) := fiberTop x
    letI := totalTop
    letI := fiberBundle
    letI := realBundle
    ContMDiffVectorBundle ∞ ℂ (PowerFiber (V := V) m) 𝓘(ℝ, E)

end GlobalHermitianTensorPower

namespace GlobalHermitianTensorMetric
universe uV
variable {V : Type uV} [TopologicalSpace V] [AddCommGroup V]
  [Module ℂ V] [Module ℝ V]

/-- The exact skew identity needed for the positive complex tensor metric. -/
theorem metric_I_skew (b : V →L[ℝ] V →L[ℝ] ℝ)
    (hJ : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w)
    (v w : V) : b (Complex.I • v) w = -b v (Complex.I • w) := by
  have hh := hJ v (Complex.I • w)
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at hh
  linarith

/-- Diagonal imaginary part vanishes; positivity is the original real metric positivity. -/
theorem metric_I_self (b : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, b v w = b w v)
    (hJ : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w)
    (v : V) : b (Complex.I • v) v = 0 := by
  have hh := metric_I_skew b hJ v v
  rw [hs v (Complex.I • v)] at hh
  linarith

/-- Fixed model convention check: conjugate-linear first slot. -/
theorem model_convention (v w : ℂ) :
    (⟨(star v * w).re, (star (Complex.I * v) * w).re⟩ : ℂ) = star v * w := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uV
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Coordinates in a genuine nonzero local line frame, on the original TensorPower. -/
def coordinate (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) : TensorPower ℂ m V ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr (fun _ : Fin m => e)).trans
    (PiTensorProduct.constantBaseRingEquiv (Fin m) ℂ).toLinearEquiv

/-- The power coordinate evaluates the literal pure tensor as a product. -/
@[simp] theorem coordinate_tprod (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) (v : Fin m → V) :
    coordinate m e (PiTensorProduct.tprod ℂ v) = ∏ i, e (v i) := by
  simp [coordinate]

/-- This frame-free comparison proves the actual powered transition function.
The premise concerns ONLY the original LINE coordinate change. -/
theorem coordinate_change (m : ℕ) (e f : V ≃ₗ[ℂ] ℂ) (a : ℂ)
    (ha : ∀ v, f v = a * e v) (v : Fin m → V) :
    coordinate m f (PiTensorProduct.tprod ℂ v) =
      a ^ m * coordinate m e (PiTensorProduct.tprod ℂ v) := by
  simp only [coordinate_tprod, ha]
  rw [Finset.prod_mul_distrib]
  simp

end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uV
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- No Hilbert tensor norm is imposed. The topology is transported through
an actual power coordinate; comparison of frames gives the same topology. -/
@[instance_reducible] def fiberTopology (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    TopologicalSpace (TensorPower ℂ m V) :=
  TopologicalSpace.induced (coordinate m e) inferInstance

/-- Addition is continuous in the descended power fibre topology. -/
theorem fiberTopology_add (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    @IsTopologicalAddGroup (TensorPower ℂ m V) (fiberTopology m e) _ := by
  exact isTopologicalAddGroup_induced (coordinate m e).toLinearMap

/-- Complex scalar multiplication is continuous in the descended power topology. -/
theorem fiberTopology_smul (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    @ContinuousSMul ℂ (TensorPower ℂ m V) _ _ (fiberTopology m e) := by
  exact continuousSMul_induced (coordinate m e).toLinearMap

/-- The descended tensor-power fibre topology is Hausdorff. -/
theorem fiberTopology_t2 (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    @T2Space (TensorPower ℂ m V) (fiberTopology m e) := by
  let := fiberTopology m e
  exact T2Space.of_injective_continuous (coordinate m e).injective continuous_induced_dom

/-- The original tensor-power scalar module is used; its coordinate inverse is continuous. -/
def coordinateContinuous (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    letI := fiberTopology m e
    TensorPower ℂ m V ≃L[ℂ] ℂ := by
  letI := fiberTopology m e
  letI := fiberTopology_add m e
  letI := fiberTopology_smul m e
  letI := fiberTopology_t2 m e
  letI : FiniteDimensional ℂ (TensorPower ℂ m V) := (coordinate m e).symm.finiteDimensional
  exact ⟨coordinate m e, continuous_induced_dom,
    LinearMap.continuous_of_finiteDimensional (coordinate m e).symm.toLinearMap⟩

/-- The same coordinate equivalence restricted to the real scalar structure. -/
def coordinateContinuousReal (m : ℕ) (e : V ≃ₗ[ℂ] ℂ) :
    letI := fiberTopology m e
    TensorPower ℂ m V ≃L[ℝ] ℂ := by
  letI := fiberTopology m e
  exact { toLinearEquiv := (coordinate m e).restrictScalars ℝ
          continuous_toFun := (coordinateContinuous m e).continuous
          continuous_invFun := (coordinateContinuous m e).symm.continuous }

/-- Degree zero uses the actual universe-preserving native fibre. -/
theorem zero_power_unit (v : Fin 0 → V) :
    PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V) (Fin 0)
      (PiTensorProduct.tprod ℂ v) = 1 := by
  exact PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) v

/-- No manufactured rank-zero line bundle: only the tensor degree is one here. -/
theorem first_power_section (v : V) :
    PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V) 0
      (PiTensorProduct.tprod ℂ (fun _ => v)) = v := by
  exact PiTensorProduct.subsingletonEquiv_apply_tprod (0 : Fin 1) (fun _ => v)

end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uE uM uV
section NativeLine
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- Smooth positive scaling of the native metric on the unchanged original bundle. -/
def smoothScaledLineMetric (c : M → ℝ)
    (hc : ∀ x, 0 < c x) (hcSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c)
    (h : LineMetric (E := E) (V := V)) : LineMetric (E := E) (V := V) := by
  letI : ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, E) := contMDiffVectorBundle_real V
  letI (x : M) : TopologicalSpace (V x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpace
  letI (x : M) : IsTopologicalAddGroup (V x →L[ℝ] ℝ) :=
    ContinuousLinearMap.isTopologicalAddGroup
  letI (x : M) : TopologicalSpace (V x →L[ℝ] V x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpace
  refine {
    inner := fun x => c x • h.inner x
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x v w
    simpa only [smul_apply, smul_eq_mul] using
      congrArg (fun z : ℝ => (c x) * z) (h.symm x v w)
  · intro x v hv
    simpa only [smul_apply, smul_eq_mul] using
      mul_pos (hc x) (h.pos x v hv)
  · intro x
    by_cases hlarge : 1 ≤ (c x)
    · refine (h.isVonNBounded x).subset ?_
      intro v hv
      change (c x) * h.inner x v v < 1 at hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hp := h.pos x v hv0
        change h.inner x v v < 1
        nlinarith
    · have hsmall : (c x) < 1 := lt_of_not_ge hlarge
      let A : V x →L[ℝ] V x := (c x)⁻¹ • (1 : V x →L[ℝ] V x)
      refine ((h.isVonNBounded x).image A).subset ?_
      intro v hv
      change (c x) * h.inner x v v < 1 at hv
      refine ⟨(c x) • v, ?_, ?_⟩
      · change h.inner x ((c x) • v) ((c x) • v) < 1
        have hs : h.inner x ((c x) • v) ((c x) • v) = (c x) * ((c x) * h.inner x v v) := by
          simp [smul_eq_mul]
        rw [hs]
        have hcx := hc x
        nlinarith
      · simp [A, smul_smul, ne_of_gt (hc x)]
  · simpa only [Pi.smul_apply'] using
      (hcSmooth.smul_section
        (I := 𝓘(ℝ, E)) (F := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (V := fun x => V x →L[ℝ] V x →L[ℝ] ℝ) h.contMDiff)

/-- Exact positive root; no differentiability or desired metric is assumed here. -/
def positiveRoot (m : ℕ) (r : ℝ) : ℝ := Real.exp (Real.log r / (m : ℝ))

/-- The prescribed smooth exponential root is strictly positive. -/
theorem positiveRoot_pos (m : ℕ) (r : ℝ) : 0 < positiveRoot m r := Real.exp_pos _

/-- The positive root has exactly the prescribed positive natural power. -/
theorem positiveRoot_pow (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) :
    positiveRoot m r ^ m = r := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [positiveRoot, ← Real.exp_nat_mul]
  have he : (m : ℝ) * (Real.log r / (m : ℝ)) = Real.log r := by field_simp
  rw [he, Real.exp_log hr]

/-- Frame factors cancel in the ratio; this is the algebra used to glue local ratios.
The positive weights are the diagonal evaluations of the ACTUAL input metrics. -/
theorem ratio_frame_change (a H K : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    (a * K) / (a * H) = K / H := by field_simp

/-- Variable metric root gives the original logarithmic factor law. -/
theorem positive_root_log (m : ℕ) (r q : ℝ) (hq : 0 < q) :
    1 - Real.log (positiveRoot m r * q) =
      (1 - Real.log q) - Real.log r / (m : ℝ) := by
  rw [Real.log_mul (ne_of_gt (positiveRoot_pos m r)) (ne_of_gt hq),
    positiveRoot, Real.log_exp]
  ring

end NativeLine
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uB uV
section PowerAtlas
variable {B : Type uB} [TopologicalSpace B]
  {V : B → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

/-- A line chart extended algebraically outside its domain. The extension is used
only to define a total pretrivialization; all transition laws use the original domain. -/
def extendedLineCoordinate (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ]
    (x : B) : V x ≃ₗ[ℂ] ℂ := by
  classical
  exact if hx : x ∈ e.baseSet then e.linearEquivAt ℂ x hx
    else (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).toLinearEquiv

/-- On the original chart domain the extended coordinate is the original chart. -/
theorem extendedLineCoordinate_of_mem (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ]
    {x : B} (hx : x ∈ e.baseSet) :
    extendedLineCoordinate e x = e.linearEquivAt ℂ x hx := by
  simp [extendedLineCoordinate, hx]

/-- The extended preferred chart agrees with the existing native fibre equivalence. -/
theorem extendedLineCoordinate_preferred (x : B) :
    extendedLineCoordinate (trivializationAt ℂ V x) x =
      (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).toLinearEquiv := by
  rw [extendedLineCoordinate_of_mem _ (mem_baseSet_trivializationAt ℂ V x)]
  rfl

/-- Original chart lifted to the actual algebraic tensor power, with the same domain. -/
def powerPretrivialization (m : ℕ) (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ] :
    Pretrivialization ℂ (π ℂ (fun x => TensorPower ℂ m (V x))) where
  toFun p := (p.1, coordinate m (extendedLineCoordinate e p.1) p.2)
  invFun p := ⟨p.1, (coordinate m (extendedLineCoordinate e p.1)).symm p.2⟩
  source := TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' := fun _ h => ⟨h, mem_univ _⟩
  map_target' := fun _ h => h.1
  left_inv' := by intro ⟨x, v⟩ _; simp
  right_inv' := by intro ⟨x, z⟩ _; simp
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The actual power pretrivialization is complex linear on every fibre. -/
instance powerPretrivialization_isLinear (m : ℕ)
    (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ] :
    (powerPretrivialization m e).IsLinear ℂ where
  linear x _ := (coordinate m (extendedLineCoordinate e x)).toLinearMap.isLinear

/-- Actual inverse of the lifted chart on its domain. -/
theorem powerPretrivialization_symm (m : ℕ)
    (e : Trivialization ℂ (π ℂ V)) [e.IsLinear ℂ] {x : B}
    (hx : x ∈ e.baseSet) (z : ℂ) :
    (powerPretrivialization m e).symm x z =
      (coordinate m (extendedLineCoordinate e x)).symm z := by
  rw [Pretrivialization.symm_apply _ hx]
  rfl

/-- The scalar transition of a line is its value at one. -/
theorem lineCoordinate_transition (e f : Trivialization ℂ (π ℂ V))
    [e.IsLinear ℂ] [f.IsLinear ℂ] {x : B} (hx : x ∈ e.baseSet ∩ f.baseSet)
    (v : V x) :
    extendedLineCoordinate f x v =
      e.coordChangeL ℂ f x 1 * extendedLineCoordinate e x v := by
  rw [extendedLineCoordinate_of_mem e hx.1, extendedLineCoordinate_of_mem f hx.2]
  have hmap := congrArg (fun L : ℂ ≃L[ℂ] ℂ => L (e.linearEquivAt ℂ x hx.1 v))
    (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R := ℂ) e f hx)
  calc
    f.linearEquivAt ℂ x hx.2 v =
        e.coordChangeL ℂ f x (e.linearEquivAt ℂ x hx.1 v) := by
      simpa only [ContinuousLinearEquiv.trans_apply,
        Trivialization.continuousLinearEquivAt_apply,
        Trivialization.continuousLinearEquivAt_symm_apply,
        Trivialization.linearEquivAt_apply, Trivialization.symm_apply_apply_mk e hx.1]
        using hmap
    _ = e.coordChangeL ℂ f x 1 * e.linearEquivAt ℂ x hx.1 v := by
      simpa only [smul_eq_mul, mul_one, one_mul, mul_comm] using
        (e.coordChangeL ℂ f x).map_smul (e.linearEquivAt ℂ x hx.1 v) 1


/-- The full powered linear transition follows by tensor induction, not just on diagonals. -/
theorem powerCoordinate_transition (m : ℕ) (e f : Trivialization ℂ (π ℂ V))
    [e.IsLinear ℂ] [f.IsLinear ℂ] {x : B} (hx : x ∈ e.baseSet ∩ f.baseSet)
    (v : TensorPower ℂ m (V x)) :
    coordinate m (extendedLineCoordinate f x) v =
      (e.coordChangeL ℂ f x 1) ^ m * coordinate m (extendedLineCoordinate e x) v := by
  have hh : (coordinate m (extendedLineCoordinate f x)).toLinearMap =
      (e.coordChangeL ℂ f x 1) ^ m •
        (coordinate m (extendedLineCoordinate e x)).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    exact coordinate_change m _ _ _ (lineCoordinate_transition e f hx) w
  exact DFunLike.congr_fun hh v

/-- Native complex-linear transition for the power chart. -/
def powerCoordChange (m : ℕ) (e f : Trivialization ℂ (π ℂ V))
    [e.IsLinear ℂ] [f.IsLinear ℂ] (x : B) : ℂ →L[ℂ] ℂ :=
  (e.coordChangeL ℂ f x 1) ^ m • ContinuousLinearMap.id ℂ ℂ

/-- The produced transition is exactly the lifted chart composition. -/
theorem powerCoordChange_apply (m : ℕ) (e f : Trivialization ℂ (π ℂ V))
    [e.IsLinear ℂ] [f.IsLinear ℂ] {x : B} (hx : x ∈ e.baseSet ∩ f.baseSet) (z : ℂ) :
    powerCoordChange m e f x z =
      (powerPretrivialization m f ⟨x, (powerPretrivialization m e).symm x z⟩).2 := by
  rw [powerPretrivialization_symm m e hx.1]
  change (e.coordChangeL ℂ f x 1) ^ m * z =
    coordinate m (extendedLineCoordinate f x)
      ((coordinate m (extendedLineCoordinate e x)).symm z)
  rw [powerCoordinate_transition m e f hx, LinearEquiv.apply_symm_apply]

/-- The topology on each genuine power fibre comes from its preferred original line chart. -/
@[instance_reducible] def powerFiberTopology (m : ℕ) (x : B) :
    TopologicalSpace (TensorPower ℂ m (V x)) :=
  fiberTopology m (extendedLineCoordinate (trivializationAt ℂ V x) x)

/-- Topological power atlas on the original tensor-power fibres. -/
def powerVectorPrebundle (m : ℕ) :
    letI (x : B) := powerFiberTopology (V := V) m x
    VectorPrebundle ℂ ℂ (fun x => TensorPower ℂ m (V x)) := by
  letI (x : B) := powerFiberTopology (V := V) m x
  refine {
    pretrivializationAtlas := {p | ∃ e : Trivialization ℂ (π ℂ V),
      ∃ _ : MemTrivializationAtlas e, p = powerPretrivialization m e}
    pretrivialization_linear' := ?_
    pretrivializationAt := fun x => powerPretrivialization m (trivializationAt ℂ V x)
    mem_base_pretrivializationAt := fun x => mem_baseSet_trivializationAt ℂ V x
    pretrivialization_mem_atlas := fun x => ⟨trivializationAt ℂ V x, inferInstance, rfl⟩
    exists_coordChange := ?_
    totalSpaceMk_isInducing := ?_ }
  · rintro _ ⟨e, he, rfl⟩
    infer_instance
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    refine ⟨powerCoordChange m e f, ?_, fun x hx z => powerCoordChange_apply m e f hx z⟩
    exact ((continuousOn_coordChange ℂ e f).clm_apply continuousOn_const).pow m
      |>.smul continuousOn_const
  · intro x
    exact isInducing_const_prod.mpr ⟨rfl⟩

end PowerAtlas
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section SmoothPowerAtlas
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℝ ℂ V] in
/-- The actual powered coordinate changes are smooth on their original overlaps. -/
theorem powerVectorPrebundle_smooth (m : ℕ) :
    letI (x : M) := powerFiberTopology (V := V) m x
    (powerVectorPrebundle (V := V) m).IsContMDiff 𝓘(ℂ, E) ∞ := by
  let (x : M) := powerFiberTopology (V := V) m x
  constructor
  rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
  refine ⟨powerCoordChange m e f, ?_, fun x hx z => powerCoordChange_apply m e f hx z⟩
  exact ((contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) e f).clm_apply
    contMDiffOn_const).pow m |>.smul contMDiffOn_const

/-- One smooth native power geometry, constructed before every metric and section. -/
@[instance_reducible] def sharedPowerGeometry (m : ℕ) :
    GlobalHermitianTensorPower.PowerGeometry (E := E) (V := V) m := by
  letI (x : M) := powerFiberTopology (V := V) m x
  letI (x : M) := fiberTopology_add m (extendedLineCoordinate (trivializationAt ℂ V x) x)
  letI (x : M) := fiberTopology_smul m (extendedLineCoordinate (trivializationAt ℂ V x) x)
  letI (x : M) := fiberTopology_t2 m (extendedLineCoordinate (trivializationAt ℂ V x) x)
  let a := powerVectorPrebundle (V := V) m
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := powerVectorPrebundle_smooth (E := E) (V := V) m
  letI := a.contMDiffVectorBundle (n := ∞) 𝓘(ℂ, E)
  letI := vectorBundle_real M (fun x => TensorPower ℂ m (V x))
  letI := contMDiffVectorBundle_real (E := E) (fun x => TensorPower ℂ m (V x))
  exact {
    fiberTop := powerFiberTopology (V := V) m
    totalTop := a.totalSpaceTopology
    addTop := fun x => inferInstance
    complexScalar := fun x => inferInstance
    realScalar := fun x => by
      let : ContinuousSMul ℝ (TensorPower ℂ m (V x)) :=
        continuousSMul_induced ((coordinate m
          (extendedLineCoordinate (trivializationAt ℂ V x) x)).toLinearMap.restrictScalars ℝ)
      infer_instance
    t2 := fun x => inferInstance
    fiberBundle := a.toFiberBundle
    complexBundle := a.toVectorBundle
    realBundle := inferInstance
    complexSmooth := inferInstance
    realSmooth := inferInstance }

end SmoothPowerAtlas
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section MetricRatio
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Every native Hermitian diagonal is its actual line-coordinate norm times its frame value. -/
theorem inner_coordinate_diagonal (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (e : V x ≃ₗ[ℂ] ℂ) (v : V x) :
    h.inner x v v = Complex.normSq (e v) * h.inner x (e.symm 1) (e.symm 1) := by
  have he : e v • e.symm 1 = v := by
    apply e.injective
    simp
  rw [← inner_complex_smul h hh x (e v) (e.symm 1), he]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] [VectorBundle ℂ ℂ V] in
/-- Polarization on the same real fibre turns the diagonal comparison into the full metric. -/
theorem metric_proportional (h k : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (hk : IsHermitian k) (x : M) (e : V x ≃ₗ[ℂ] ℂ)
    (v w : V x) :
    k.inner x v w =
      (k.inner x (e.symm 1) (e.symm 1) / h.inner x (e.symm 1) (e.symm 1)) *
        h.inner x v w := by
  have he : e.symm 1 ≠ 0 := by simp
  have hp := h.pos x (e.symm 1) he
  have diag (u : V x) : k.inner x u u =
      (k.inner x (e.symm 1) (e.symm 1) / h.inner x (e.symm 1) (e.symm 1)) *
        h.inner x u u := by
    rw [inner_coordinate_diagonal h hh x e u, inner_coordinate_diagonal k hk x e u]
    field_simp
  have hsum := diag (v + w)
  have hv := diag v
  have hw := diag w
  simp only [map_add, add_apply, h.symm x w v, k.symm x w v] at hsum
  linarith

/-- The global ratio uses the actual preferred frame; its frame independence is proved below. -/
def metricRatio (h k : LineMetric (E := E) (V := V)) (x : M) : ℝ :=
  let v := (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm 1
  k.inner x v v / h.inner x v v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The ratio is positive by the original positive metric fields. -/
theorem metricRatio_pos (h k : LineMetric (E := E) (V := V)) (x : M) :
    0 < metricRatio h k x := by
  have hn : (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm 1 ≠ 0 :=
    (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm.map_ne_zero_iff.mpr one_ne_zero
  exact div_pos (k.pos x _ hn) (h.pos x _ hn)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The chosen ratio scales the full real bilinear metric, not only its diagonal. -/
theorem metricRatio_inner (h k : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (hk : IsHermitian k) (x : M) (v w : V x) :
    k.inner x v w = metricRatio h k x * h.inner x v w :=
  metric_proportional h k hh hk x
    (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).toLinearEquiv v w

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Every nonzero vector gives the same ratio. -/
theorem metricRatio_eq_div (h k : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (hk : IsHermitian k) (x : M) (v : V x) (hv : v ≠ 0) :
    metricRatio h k x = k.inner x v v / h.inner x v v := by
  rw [eq_div_iff (ne_of_gt (h.pos x v hv))]
  exact (metricRatio_inner h k hh hk x v v).symm


omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The frame-independent ratio is smooth; local frame norms supply the actual smooth data. -/
theorem metricRatio_smooth (h k : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (hk : IsHermitian k) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (metricRatio h k) := by
  intro x
  let e := trivializationAt ℂ V x
  let b := Module.Basis.singleton (Fin 1) ℂ
  let s := e.localFrame b 0
  have he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => s) e.baseSet := by
    apply (e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b).congr
    intro i y _
    exact congrArg (fun j => e.localFrame b j y) (Subsingleton.elim i 0)
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ℂ V x
  have hs := (contMDiffOn_frame_norm k he).div₀
    (contMDiffOn_frame_norm h he) (fun y hy => (h.pos y _ (frame_ne_zero he hy)).ne')
  apply (hs.contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact metricRatio_eq_div h k hh hk y (s y) (frame_ne_zero he hy)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- No alternative scalar function can give the same pair of native positive metrics. -/
theorem metricRatio_unique (h k : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (hk : IsHermitian k) (r : M → ℝ)
    (hr : ∀ x v w, k.inner x v w = r x * h.inner x v w) : r = metricRatio h k := by
  funext x
  let v := (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm 1
  have hn : v ≠ 0 :=
    (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm.map_ne_zero_iff.mpr one_ne_zero
  have hp := h.pos x v hn
  have h1 := hr x v v
  have h2 := metricRatio_inner h k hh hk x v v
  nlinarith


omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Full real pairing in any genuine line coordinate, derived from the native diagonal law. -/
theorem inner_coordinate_pair (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (e : V x ≃ₗ[ℂ] ℂ) (v w : V x) :
    h.inner x v w = h.inner x (e.symm 1) (e.symm 1) * inner ℝ (e v) (e w) := by
  have hv := inner_coordinate_diagonal h hh x e v
  have hw := inner_coordinate_diagonal h hh x e w
  have hs := inner_coordinate_diagonal h hh x e (v + w)
  simp only [map_add, add_apply, h.symm x w v] at hs
  simp only [Complex.normSq_eq_norm_sq] at hv hw hs
  have hc := congrArg (fun r : ℝ => h.inner x (e.symm 1) (e.symm 1) * r)
    (real_inner_add_add_self (e v) (e w))
  simp only [real_inner_self_eq_norm_sq] at hc
  nlinarith

end MetricRatio
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uV
section CoordinateMetric
variable {V : Type uV} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]

/-- Real bilinear metric transported along an actual continuous line coordinate. -/
def coordinateBilinear (e : V ≃L[ℝ] ℂ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).symm (innerSL ℝ)

omit [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] in
/-- Literal coordinate formula for the native continuous bilinear form. -/
@[simp] theorem coordinateBilinear_apply (e : V ≃L[ℝ] ℂ) (v w : V) :
    coordinateBilinear e v w = inner ℝ (e v) (e w) := rfl

omit [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] in
/-- Positive scaling of the coordinate form has a bounded native unit ball. -/
theorem coordinateBilinear_bounded (e : V ≃L[ℝ] ℂ) (c : ℝ) (hc : 0 < c) :
    Bornology.IsVonNBounded ℝ {v : V | (c • coordinateBilinear e) v v < 1} := by
  refine ((NormedSpace.isVonNBounded_closedBall ℝ ℂ (1 + c⁻¹)).image
    e.symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change c * inner ℝ (e v) (e v) < 1 at hv
  rw [real_inner_self_eq_norm_sq] at hv
  have hs : ‖e v‖ ^ 2 < c⁻¹ := by
    rw [← one_div, lt_div_iff₀ hc]
    nlinarith [hv]
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  nlinarith [sq_nonneg (‖e v‖ - 1)]

omit [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] in
/-- The coordinate metric is positive on the original nonzero vectors. -/
theorem coordinateBilinear_positive (e : V ≃L[ℝ] ℂ) (c : ℝ) (hc : 0 < c)
    (v : V) (hv : v ≠ 0) : 0 < (c • coordinateBilinear e) v v := by
  change 0 < c * inner ℝ (e v) (e v)
  exact mul_pos hc (real_inner_self_pos.mpr (e.map_ne_zero_iff.mpr hv))

end CoordinateMetric
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV uW uA

/-- Mathlib convention: conjugate-linear first argument, linear second argument. -/
def complexPair {V : Type uV} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : ℂ :=
  ⟨b v w, b (Complex.I • v) w⟩

section OriginalBundles
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

/-- Native topology is fixed FIRST; the real bundle and positive smooth metric are outputs.
All topology/instance obligations in this source expression remain unelaborated. -/
def BinaryContract : Prop :=
  ∀ (h : LineMetric (E := E) (V := V)) (_hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (_hk : IsHermitian k),
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  letI : TopologicalSpace
      (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x)) :=
    Bundle.TensorProduct.tensorTotalSpaceTop
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.fiberBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x) :=
    Bundle.TensorProduct.vectorBundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI : ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x : M => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
    (Bundle.TensorProduct.vectorPrebundle
      (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
      (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)
  ∃ realBundle : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
  letI := realBundle
  ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞
      (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
    (∀ x (v v' : V x) (w w' : W x),
      g.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        h.inner x v v' * k.inner x w w' -
          h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') ∧
    (∀ x (a b : V x ⊗[ℂ] W x),
      g.inner x (Complex.I • a) (Complex.I • b) = g.inner x a b) ∧
    (∀ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞
        (ℂ ⊗[ℂ] ℂ) (fun x : M => V x ⊗[ℂ] W x),
      (∀ x (v v' : V x) (w w' : W x),
        g'.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
          h.inner x v v' * k.inner x w w' -
            h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') → g' = g) ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ σ τ
      (∀ x, s x = σ x ⊗ₜ[ℂ] τ x) ∧
      (∀ x, g.inner x (s x) (s x) = normSquare h σ x * normSquare k τ x) ∧
      ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
      (∀ x, σ x ≠ 0 → τ x ≠ 0 →
        1 - Real.log (g.inner x (s x) (s x)) =
          (1 - Real.log (normSquare h σ x)) +
            (1 - Real.log (normSquare k τ x)) - 1)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (f : HolSection (E := E) (V := W)),
      let s := ContMDiffSection.tensorProduct 𝓘(ℂ, E) ∞ e f
      (∀ x, e x ≠ 0 → f x ≠ 0 →
        -Real.log (g.inner x (s x) (s x)) = frameWeight h e x + frameWeight k f x) ∧
      (∀ (n : ℕ) (U : Set (Model n)), IsOpen U →
        ∀ a : Model n → M,
        ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
        (∀ z ∈ U, e (a z) ≠ 0 ∧ f (a z) ≠ 0) →
        ∀ z ∈ U,
          ddC (fun y => -Real.log (g.inner (a y) (s (a y)) (s (a y)))) z =
            ddC (fun y => frameWeight h e (a y)) z +
              ddC (fun y => frameWeight k f (a y)) z))


/-- The logarithm of the same actual norm function; zero points are excluded in its laws. -/
def sectionLog {X : Type*} (q : X → ℝ) (x : X) : ℝ := 1 - Real.log (q x)

/-- Smooth scaling on the ORIGINAL bundle; the metric and all native fields are produced. -/
def SmoothScaleContract : Prop :=
  ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ (c : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c → (∀ x, 0 < c x) →
  ∃ h' : LineMetric (E := E) (V := V), IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x,
      normSquare h' σ x = c x * normSquare h σ x) ∧
    (∀ (σ : HolSection (E := E) (V := V)) x, σ x ≠ 0 →
      sectionLog (normSquare h' σ) x = sectionLog (normSquare h σ) x - Real.log (c x)) ∧
    (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
      IsOpen U → ∀ a : Model n → M,
      ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
      (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
      ddC (fun y => frameWeight h' e (a y)) z =
        ddC (fun y => frameWeight h e (a y)) z - ddC (fun y => Real.log (c (a y))) z)

/-- The transition-invariant ratio is produced from the two actual metrics. -/
def RatioContract : Prop :=
  ∀ (h k : LineMetric (E := E) (V := V)), IsHermitian h → IsHermitian k →
  ∃ r : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧
    (∀ x v w, k.inner x v w = r x * h.inner x v w) ∧
    (∀ x (v : V x), v ≠ 0 → r x = k.inner x v v / h.inner x v v) ∧
    (∀ r' : M → ℝ, (∀ x v w, k.inner x v w = r' x * h.inner x v w) → r' = r)

/-- This is the native algebraic power, including its universe-preserving degree zero. -/
abbrev PowerFiber (m : ℕ) (x : M) := TensorPower ℂ m (V x)

/-- The literal pointwise pure tensor power of the given section. -/
def powerSection (m : ℕ) (σ : ∀ x, V x) (x : M) : PowerFiber (V := V) m x :=
  PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x)

/-- The actual algebraic tensor-power multiplication map. -/
def powerMul {l m : ℕ} {x : M} (a : PowerFiber (V := V) l x)
    (b : PowerFiber (V := V) m x) : PowerFiber (V := V) (l + m) x :=
  TensorPower.mulEquiv (R := ℂ) (M := V x) (a ⊗ₜ[ℂ] b)

/-- Shared native output type; original/native contracts use the very same structure. -/
abbrev PowerGeometry (m : ℕ) := GlobalHermitianTensorPower.PowerGeometry (E := E) (V := V) m

/-- The metric type is the existing native smooth positive real bilinear metric. -/
def PowerMetric {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Type _ :=
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ ℂ (PowerFiber (V := V) m)

/-- The real inner product of the produced native power metric. -/
def powerInner {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℝ :=
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  g.inner x a b

/-- The Hermitian pairing determined by the produced real power metric. -/
def powerPair {m : ℕ} {G : PowerGeometry (E := E) (V := V) m}
    (g : PowerMetric G) (x : M) (a b : PowerFiber (V := V) m x) : ℂ :=
  ⟨powerInner g x a b, powerInner g x (Complex.I • a) b⟩

/-- Smoothness of the actual power section in the produced total-space geometry. -/
def PowerSectionSmooth {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (s : ∀ x, PowerFiber (V := V) m x) : Prop :=
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  ContMDiff 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun x => TotalSpace.mk' ℂ x (s x))

/-- Literal original chart coordinates determine the produced tensor-power atlas. -/
def PowerAtlasLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m) : Prop :=
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  (∀ y : M, (trivializationAt ℂ (PowerFiber (V := V) m) y).baseSet =
      (trivializationAt ℂ V y).baseSet) ∧
  (∀ y x, x ∈ (trivializationAt ℂ V y).baseSet → ∀ v : Fin m → V x,
    (trivializationAt ℂ (PowerFiber (V := V) m) y
      (TotalSpace.mk' ℂ x (PiTensorProduct.tprod ℂ v))).2 =
      ∏ i, (trivializationAt ℂ V y (TotalSpace.mk' ℂ x (v i))).2)

/-- The complete metric, uniqueness, section, zero-set, logarithm and curvature laws. -/
def PowerMetricLaw {m : ℕ} (G : PowerGeometry (E := E) (V := V) m)
    (h : LineMetric (E := E) (V := V)) (g : PowerMetric G) : Prop :=
  (∀ x (v w : Fin m → V x),
    powerPair g x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
  (∀ x (a b : PowerFiber (V := V) m x),
    powerInner g x (Complex.I • a) (Complex.I • b) = powerInner g x a b) ∧
  (∀ g' : PowerMetric G,
    (∀ x a b, powerInner g' x (Complex.I • a) (Complex.I • b) = powerInner g' x a b) →
    (∀ x (v w : Fin m → V x),
      powerPair g' x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i)) → g' = g) ∧
  (∀ σ : HolSection (E := E) (V := V),
    PowerSectionSmooth G (powerSection m σ) ∧
    (∀ x, powerInner g x (powerSection m σ x) (powerSection m σ x) =
      normSquare h σ x ^ m) ∧
    ({x | powerSection m σ x = 0} = if m = 0 then ∅ else {x | σ x = 0}) ∧
    (∀ x, σ x ≠ 0 →
      1 - Real.log (powerInner g x (powerSection m σ x) (powerSection m σ x)) =
        (m : ℝ) * sectionLog (normSquare h σ) x - ((m : ℝ) - 1))) ∧
  (∀ (e : HolSection (E := E) (V := V)) (n : ℕ) (U : Set (Model n)),
    IsOpen U → ∀ a : Model n → M,
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
    (∀ z ∈ U, e (a z) ≠ 0) → ∀ z ∈ U,
    ddC (fun y => -Real.log (powerInner g (a y)
      (powerSection m e (a y)) (powerSection m e (a y)))) z =
      (m : ℝ) • ddC (fun y => frameWeight h e (a y)) z)

/-- Degree zero and one are the actual native algebraic equivalences, upgraded
continuously and smoothly on the original total spaces, not replaced carriers. -/
def UnitFirstLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m) : Prop :=
  letI (x : M) := (G 0).fiberTop x
  letI := (G 0).totalTop
  letI (x : M) := (G 0).addTop x
  letI (x : M) := (G 0).complexScalar x
  letI (x : M) := (G 0).realScalar x
  letI (x : M) := (G 0).t2 x
  letI := (G 0).fiberBundle
  letI := (G 0).complexBundle
  letI := (G 0).realBundle
  letI := (G 0).complexSmooth
  letI := (G 0).realSmooth
  letI (x : M) := (G 1).fiberTop x
  letI := (G 1).totalTop
  letI (x : M) := (G 1).addTop x
  letI (x : M) := (G 1).complexScalar x
  letI (x : M) := (G 1).realScalar x
  letI (x : M) := (G 1).t2 x
  letI := (G 1).fiberBundle
  letI := (G 1).complexBundle
  letI := (G 1).realBundle
  letI := (G 1).complexSmooth
  letI := (G 1).realSmooth
  (∃ e : ∀ x, PowerFiber (V := V) 0 x ≃L[ℂ] ℂ,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V x) (Fin 0)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 0) => (p.proj, e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : M × ℂ => TotalSpace.mk' ℂ p.1 ((e p.1).symm p.2))) ∧
  (∃ e : ∀ x, PowerFiber (V := V) 1 x ≃L[ℂ] V x,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 1) =>
        TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ V => TotalSpace.mk' ℂ p.proj ((e p.proj).symm p.2)))

/-- Compatibility with the PINNED DG binary topology, rather than a Hilbert tensor norm. -/
def MultiplicationLaw (G : ∀ m, PowerGeometry (E := E) (V := V) m)
    (g : ∀ m, PowerMetric (G m)) (l m : ℕ) : Prop :=
  letI (x : M) := (G l).fiberTop x
  letI := (G l).totalTop
  letI (x : M) := (G l).addTop x
  letI (x : M) := (G l).complexScalar x
  letI (x : M) := (G l).realScalar x
  letI (x : M) := (G l).t2 x
  letI := (G l).fiberBundle
  letI := (G l).complexBundle
  letI := (G l).realBundle
  letI := (G l).complexSmooth
  letI := (G l).realSmooth
  letI (x : M) := (G m).fiberTop x
  letI := (G m).totalTop
  letI (x : M) := (G m).addTop x
  letI (x : M) := (G m).complexScalar x
  letI (x : M) := (G m).realScalar x
  letI (x : M) := (G m).t2 x
  letI := (G m).fiberBundle
  letI := (G m).complexBundle
  letI := (G m).realBundle
  letI := (G m).complexSmooth
  letI := (G m).realSmooth
  letI (x : M) := (G (l + m)).fiberTop x
  letI := (G (l + m)).totalTop
  letI (x : M) := (G (l + m)).addTop x
  letI (x : M) := (G (l + m)).complexScalar x
  letI (x : M) := (G (l + m)).realScalar x
  letI (x : M) := (G (l + m)).t2 x
  letI := (G (l + m)).fiberBundle
  letI := (G (l + m)).complexBundle
  letI := (G (l + m)).realBundle
  letI := (G (l + m)).complexSmooth
  letI := (G (l + m)).realSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  ∃ e : ∀ x, (PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      ≃L[ℂ] PowerFiber (V := V) (l + m) x,
    (∀ x, (e x).toLinearEquiv = TensorPower.mulEquiv (R := ℂ) (M := V x)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
        (fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x) =>
          TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) (l + m)) =>
        TotalSpace.mk' (E := fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
          (ℂ ⊗[ℂ] ℂ) p.proj ((e p.proj).symm p.2)) ∧
    (∀ x a a' b b',
      powerPair (g (l + m)) x (powerMul a b) (powerMul a' b') =
        powerPair (g l) x a a' * powerPair (g m) x b b')

/-- Geometry is chosen ONCE before every metric and section. -/
def PowerSystemContract : Prop :=
  ∃ G : ∀ m, PowerGeometry (E := E) (V := V) m,
    (∀ m, PowerAtlasLaw (G m)) ∧ UnitFirstLaw G ∧
    (∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
      ∃ g : ∀ m, PowerMetric (G m),
        (∀ m, PowerMetricLaw (G m) h (g m)) ∧
        (∀ l m, MultiplicationLaw G g l m) ∧
        (∀ l m n x (a : PowerFiber (V := V) l x)
          (b : PowerFiber (V := V) m x) (c : PowerFiber (V := V) n x),
          TensorPower.cast ℂ (V x) (Nat.add_assoc l m n)
            (powerMul (powerMul a b) c) = powerMul a (powerMul b c)) ∧
        (∀ (σ : HolSection (E := E) (V := V)) m x,
          powerSection (m + 1) σ x = powerMul (powerSection m σ x) (powerSection 1 σ x)) ∧
        (∀ m x (a : PowerFiber (V := V) m x),
          TensorPower.cast ℂ (V x) (Nat.zero_add m)
            (powerMul (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i)) a) = a ∧
          TensorPower.cast ℂ (V x) (Nat.add_zero m)
            (powerMul a (PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i))) = a) ∧
        (∀ (h' : LineMetric (E := E) (V := V)) (c : M → ℝ),
          IsHermitian h' → (∀ x, 0 < c x) →
          (∀ x v w, h'.inner x v w = c x * h.inner x v w) →
          ∀ g' : ∀ m, PowerMetric (G m),
          (∀ m, PowerMetricLaw (G m) h' (g' m)) →
          ∀ m x (a b : PowerFiber (V := V) m x),
            powerInner (g' m) x a b = c x ^ m * powerInner (g m) x a b))

/-- Any produced power geometry with its literal atlas supports the prescribed metric root.
The target metric is chosen geometric DATA; realization by a metric on V is the conclusion. -/
def PrescribedPowerRootContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G → ∀ (h : LineMetric (E := E) (V := V)), IsHermitian h →
  ∀ target : PowerMetric G,
  (∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) = powerInner target x a b) →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x),
      powerPair target x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        (r x : ℂ) * ∏ i, complexPair (h.inner x) (v i) (w i)) ∧
    PowerMetricLaw G h' target

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

/-- The actual main12 one-factor adjustment. Phi is the given holomorphic bundle
factorization V^m tensor W = A, NOT a metric identity. The selected metric on A is
preserved exactly; its realization by an adjusted factor metric is produced. -/
def FactorAdjustmentContract : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ G : PowerGeometry (E := E) (V := V) m,
  PowerAtlasLaw G →
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) m) W x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) m) (E₂ := W)
  ∀ φ : ∀ x, (PowerFiber (V := V) m x ⊗[ℂ] W x) ≃L[ℂ] A x,
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
    (fun p : TotalSpace (ℂ ⊗[ℂ] ℂ)
      (fun x => PowerFiber (V := V) m x ⊗[ℂ] W x) =>
        TotalSpace.mk' ℂ p.proj (φ p.proj p.2)) →
  ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
    ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
    (fun p : TotalSpace ℂ A =>
      TotalSpace.mk' (E := fun x => PowerFiber (V := V) m x ⊗[ℂ] W x)
        (ℂ ⊗[ℂ] ℂ) p.proj ((φ p.proj).symm p.2)) →
  ∀ (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
    (target : LineMetric (E := E) (V := A)),
  IsHermitian h → IsHermitian k → IsHermitian target →
  ∃ (r c : M → ℝ) (h' : LineMetric (E := E) (V := V)),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c ∧
    (∀ x, 0 < r x ∧ 0 < c x ∧ c x = Real.exp (Real.log (r x) / (m : ℝ)) ∧
      c x ^ m = r x) ∧ IsHermitian h' ∧
    (∀ x v w, h'.inner x v w = c x * h.inner x v w) ∧
    (∀ x (v w : Fin m → V x) (b b' : W x),
      complexPair (target.inner x)
        (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
        (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) =
        (∏ i, complexPair (h'.inner x) (v i) (w i)) * complexPair (k.inner x) b b') ∧
    (∀ (σ : HolSection (E := E) (V := V)) (τ : HolSection (E := E) (V := W)),
      ∃ s : HolSection (E := E) (V := A),
        (∀ x, s x = φ x (powerSection m σ x ⊗ₜ[ℂ] τ x)) ∧
        (∀ x, normSquare target s x = normSquare h' σ x ^ m * normSquare k τ x) ∧
        ({x | s x = 0} = {x | σ x = 0} ∪ {x | τ x = 0}) ∧
        (∀ x, σ x ≠ 0 → τ x ≠ 0 →
          sectionLog (normSquare target s) x =
            (m : ℝ) * sectionLog (normSquare h' σ) x +
              sectionLog (normSquare k τ) x - (m : ℝ)) ∧
        (∀ (n : ℕ) (U : Set (Model n)), IsOpen U → ∀ a : Model n → M,
          ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, E) ∞ a U →
          (∀ z ∈ U, σ (a z) ≠ 0 ∧ τ (a z) ≠ 0) → ∀ z ∈ U,
          ddC (fun y => frameWeight target s (a y)) z =
            (m : ℝ) • ddC (fun y => frameWeight h' σ (a y)) z +
              ddC (fun y => frameWeight k τ (a y)) z))

end OriginalBundles

/-- All six geometric producers, with independent model/base/fibre universes.
This is a proposed proposition, not a checked theorem or a declaration of instances. -/
def WholeGeometricFamily : Prop :=
  ∀ {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)],
  BinaryContract (E := E) (V := V) (W := W) ∧
  SmoothScaleContract (E := E) (V := V) ∧
  RatioContract (E := E) (V := V) ∧
  PowerSystemContract (E := E) (V := V) ∧
  PrescribedPowerRootContract (E := E) (V := V) ∧
  FactorAdjustmentContract (E := E) (V := V) (W := W) (A := A)

end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section FirstProducers
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The complete ratio producer, including smoothness, positivity and frame independence. -/
theorem metric_ratio : RatioContract (E := E) (V := V) := by
  intro h k hh hk
  exact ⟨metricRatio h k, metricRatio_smooth h k hh hk, metricRatio_pos h k,
    metricRatio_inner h k hh hk, metricRatio_eq_div h k hh hk,
    metricRatio_unique h k hh hk⟩

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℝ ℂ V] in
/-- The constructed power geometry has precisely the original chart domains and powered values. -/
theorem sharedPowerGeometry_atlas (m : ℕ) :
    PowerAtlasLaw (sharedPowerGeometry (E := E) (V := V) m) := by
  constructor
  · intro y
    rfl
  · intro y x hx v
    change coordinate m (extendedLineCoordinate (trivializationAt ℂ V y) x)
      (PiTensorProduct.tprod ℂ v) = _
    rw [coordinate_tprod, extendedLineCoordinate_of_mem _ hx]
    rfl


/-- Local subtraction law for the same actual exterior complex Hessian. -/
theorem ddC_difference {n : ℕ} {U : Set (Model n)} {f g : Model n → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : Model n} (hx : x ∈ U) : ddC (f - g) x = ddC f x - ddC g x := by
  have he : f - g = f + (-1 : ℝ) • g := by ext y; simp [sub_eq_add_neg]
  have hg' : ContDiffOn ℝ ∞ ((-1 : ℝ) • g) U := hg.const_smul (-1 : ℝ)
  rw [he, ddC_add hU hf hg' hx, ddC_smul]
  simp [sub_eq_add_neg]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] in
/-- Full smooth rescaling, with the same norm, log and local curvature identities. -/
theorem smooth_scale : SmoothScaleContract (E := E) (V := V) := by
  intro h hh c hc hp
  let h' := smoothScaledLineMetric c hp hc h
  have hi (x : M) (v w : V x) : h'.inner x v w = c x * h.inner x v w := rfl
  refine ⟨h', ?_, hi, fun _ _ => rfl, ?_, ?_⟩
  · intro x v w
    simp only [hi, hh x v w]
  · intro σ x hx
    change 1 - Real.log (c x * normSquare h σ x) =
      (1 - Real.log (normSquare h σ x)) - Real.log (c x)
    have hn : normSquare h σ x ≠ 0 := (h.pos x (σ x) hx).ne'
    rw [Real.log_mul (hp x).ne' hn]
    ring
  · intro e n U hU a ha he x hx
    have hnorm : ContDiffOn ℝ ∞ (fun y => normSquare h e (a y)) U :=
      ((contMDiff_normSquare h e).comp_contMDiffOn ha).contDiffOn
    have hlog : ContDiffOn ℝ ∞ (fun y => Real.log (c (a y))) U :=
      ((hc.comp_contMDiffOn ha).contDiffOn).log (fun y _ => (hp (a y)).ne')
    have hw : ContDiffOn ℝ ∞ (fun y => frameWeight h e (a y)) U :=
      (hnorm.log (fun y hy => (h.pos (a y) (e (a y)) (he y hy)).ne')).neg
    have heq : (fun y => frameWeight h' e (a y)) =ᶠ[𝓝 x]
        (fun y => frameWeight h e (a y)) - (fun y => Real.log (c (a y))) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change -Real.log (c (a y) * h.inner (a y) (e (a y)) (e (a y))) = _
      rw [Real.log_mul (hp (a y)).ne' (h.pos (a y) (e (a y)) (he y hy)).ne']
      change -(Real.log (c (a y)) + _) = -_ - _
      ring
    rw [ddC_congr heq, ddC_difference hU hw hlog hx]

end FirstProducers
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uV
section CoordinateAlgebra
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Scalar transition between arbitrary line coordinates on the same fibre. -/
theorem linear_coordinate_transition (e f : V ≃ₗ[ℂ] ℂ) (v : V) :
    f v = f (e.symm 1) * e v := by
  have he : e v • e.symm 1 = v := by apply e.injective; simp
  calc
    f v = f (e v • e.symm 1) := congrArg f he.symm
    _ = f (e.symm 1) * e v := by simp [mul_comm]

/-- Arbitrary power vectors transform by the m-th power of the actual line transition. -/
theorem coordinate_change_all (m : ℕ) (e f : V ≃ₗ[ℂ] ℂ) (v : TensorPower ℂ m V) :
    coordinate m f v = f (e.symm 1) ^ m * coordinate m e v := by
  have hh : (coordinate m f).toLinearMap =
      f (e.symm 1) ^ m • (coordinate m e).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    exact coordinate_change m e f _ (linear_coordinate_transition e f)
  exact DFunLike.congr_fun hh v

/-- Complex scaling of the real model metric, including its exact normalization. -/
theorem complex_inner_mul (a z w : ℂ) :
    inner ℝ (a * z) (a * w) = Complex.normSq a * inner ℝ z w := by
  change ((a * w) * star (a * z)).re = Complex.normSq a * (w * star z).re
  simp only [Complex.mul_re, Complex.mul_im, map_mul,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- The zero-degree coordinate is exactly the native unit equivalence in every frame. -/
theorem coordinate_zero (e : V ≃ₗ[ℂ] ℂ) : coordinate 0 e =
    PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V) (Fin 0) := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp

/-- Degree one uses the native singleton equivalence followed by the original line chart. -/
theorem coordinate_one (e : V ≃ₗ[ℂ] ℂ) : coordinate 1 e =
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V) 0).trans e := by
  apply LinearEquiv.toLinearMap_injective
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp

end CoordinateAlgebra
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section PowerMetricDescent
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The pointwise power metric expression is independent of all local frame choices. -/
theorem power_metric_frame_independent (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (e f : V x ≃ₗ[ℂ] ℂ)
    (v w : TensorPower ℂ m (V x)) :
    h.inner x (e.symm 1) (e.symm 1) ^ m * inner ℝ (coordinate m e v) (coordinate m e w) =
      h.inner x (f.symm 1) (f.symm 1) ^ m * inner ℝ (coordinate m f v) (coordinate m f w) := by
  have he := inner_coordinate_diagonal h hh x f (e.symm 1)
  rw [coordinate_change_all m e f v, coordinate_change_all m e f w, complex_inner_mul]
  rw [he, mul_pow, map_pow]
  ring

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The preferred original chart frame has a smooth physical norm on its actual domain. -/
theorem smooth_line_frame_norm (h : LineMetric (E := E) (V := V))
    (e : Trivialization ℂ (π ℂ V)) [MemTrivializationAtlas e] :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x => h.inner x (e.symm x 1) (e.symm x 1)) e.baseSet := by
  let b := Module.Basis.singleton (Fin 1) ℂ
  let s := e.localFrame b 0
  have he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => s) e.baseSet := by
    apply (e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b).congr
    intro i y _
    exact congrArg (fun j => e.localFrame b j y) (Subsingleton.elim i 0)
  apply (contMDiffOn_frame_norm h he).congr
  intro x hx
  simp only [s, Trivialization.localFrame_apply_of_mem_baseSet e b hx,
    Trivialization.basisAt, Module.Basis.map_apply, b, Module.Basis.singleton_apply,
    Trivialization.linearEquivAt_symm_apply]

/-- Pointwise continuous metric on the native power topology, before smooth descent. -/
def rawPowerBilinear (m : ℕ) (h : LineMetric (E := E) (V := V)) (x : M) :
    letI := powerFiberTopology (V := V) m x
    TensorPower ℂ m (V x) →L[ℝ] TensorPower ℂ m (V x) →L[ℝ] ℝ := by
  letI := powerFiberTopology (V := V) m x
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let eR := coordinateContinuousReal m e
  exact (h.inner x (e.symm 1) (e.symm 1) ^ m) •
    coordinateBilinear (V := TensorPower ℂ m (V x)) eR

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Every original line frame computes the same power bilinear form. -/
theorem rawPowerBilinear_frame (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (e : V x ≃ₗ[ℂ] ℂ)
    (v w : TensorPower ℂ m (V x)) :
    rawPowerBilinear m h x v w = h.inner x (e.symm 1) (e.symm 1) ^ m *
      inner ℝ (coordinate m e v) (coordinate m e w) :=
  power_metric_frame_independent m h hh x _ e v w

/-- The descended metric is positive, native-topology compatible and smooth in all charts. -/
def canonicalPowerMetric (m : ℕ) (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) :
    PowerMetric (sharedPowerGeometry (E := E) (V := V) m) := by
  let G := sharedPowerGeometry (E := E) (V := V) m
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  letI (x : M) : TopologicalSpace (PowerFiber (V := V) m x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpace
  letI (x : M) : IsTopologicalAddGroup (PowerFiber (V := V) m x →L[ℝ] ℝ) :=
    ContinuousLinearMap.isTopologicalAddGroup
  letI (x : M) : TopologicalSpace
      (PowerFiber (V := V) m x →L[ℝ] PowerFiber (V := V) m x →L[ℝ] ℝ) :=
    ContinuousLinearMap.topologicalSpace
  refine {
    inner := rawPowerBilinear m h
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x v w
    let e := extendedLineCoordinate (trivializationAt ℂ V x) x
    change (h.inner x (e.symm 1) (e.symm 1) ^ m) *
        inner ℝ (coordinate m e v) (coordinate m e w) =
      (h.inner x (e.symm 1) (e.symm 1) ^ m) *
        inner ℝ (coordinate m e w) (coordinate m e v)
    rw [real_inner_comm]
  · intro x v hv
    unfold rawPowerBilinear
    apply coordinateBilinear_positive _ _ _ v hv
    exact pow_pos (h.pos x _ (by simp)) m
  · intro x
    unfold rawPowerBilinear
    apply coordinateBilinear_bounded
    exact pow_pos (h.pos x _ (by simp)) m
  · intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let e := trivializationAt ℂ V x₀
    have hdom : e.baseSet ∈ nhds x₀ := e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ V x₀)
    have hs := ((smooth_line_frame_norm h e).contMDiffAt hdom).pow m
    let b : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
    have hb : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞
        (fun _ : M => b) x₀ := contMDiffAt_const
    apply (hs.smul hb).congr_of_eventuallyEq
    filter_upwards [hdom] with x hx
    ext z w
    rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
      (E₁ := PowerFiber (V := V) m) (E₂ := PowerFiber (V := V) m)
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    change rawPowerBilinear m h x
        ((powerPretrivialization m e).symm x z)
        ((powerPretrivialization m e).symm x w) =
      h.inner x (e.symm x 1) (e.symm x 1) ^ m * inner ℝ z w
    rw [rawPowerBilinear_frame m h hh x (extendedLineCoordinate e x),
      powerPretrivialization_symm m e hx z, powerPretrivialization_symm m e hx w,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      extendedLineCoordinate_of_mem e hx]
    rfl

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The produced metric has the same frame-independent physical formula. -/
theorem canonicalPowerMetric_frame (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (e : V x ≃ₗ[ℂ] ℂ)
    (v w : TensorPower ℂ m (V x)) :
    powerInner (canonicalPowerMetric m h hh) x v w =
      h.inner x (e.symm 1) (e.symm 1) ^ m *
        inner ℝ (coordinate m e v) (coordinate m e w) :=
  rawPowerBilinear_frame m h hh x e v w

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V] in
/-- Actual power sections are smooth in the constructed original bundle topology. -/
theorem powerSection_smooth (m : ℕ) (σ : HolSection (E := E) (V := V)) :
    PowerSectionSmooth (sharedPowerGeometry (E := E) (V := V) m) (powerSection m σ) := by
  let G := sharedPowerGeometry (E := E) (V := V) m
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  intro x₀
  rw [contMDiffAt_section]
  have hs := (contMDiffAt_section x₀).mp (σ.contMDiff x₀)
  let e := trivializationAt ℂ V x₀
  have hdom : e.baseSet ∈ nhds x₀ := e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ V x₀)
  apply (hs.pow m).congr_of_eventuallyEq
  filter_upwards [hdom] with x hx
  change coordinate m (extendedLineCoordinate e x)
      (PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x)) = _
  rw [coordinate_tprod, extendedLineCoordinate_of_mem e hx]
  simp [e]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Physical squared norm of the actual repeated tensor, including degree zero. -/
theorem canonicalPowerMetric_norm (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := E) (V := V)) (x : M) :
    powerInner (canonicalPowerMetric m h hh) x (powerSection m σ x) (powerSection m σ x) =
      normSquare h σ x ^ m := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [canonicalPowerMetric_frame m h hh x e]
  change _ * inner ℝ (coordinate m e (PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x)))
      (coordinate m e (PiTensorProduct.tprod ℂ (fun _ : Fin m => σ x))) =
    h.inner x (σ x) (σ x) ^ m
  simp only [coordinate_tprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [inner_coordinate_diagonal h hh x e (σ x), mul_pow]
  rw [real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, map_pow]
  ring

/-- The actual real model metric recovers the conjugate-first complex inner product. -/
theorem complexPair_model (z w : ℂ) :
    complexPair (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) z w = star z * w := by
  change (⟨(w * star z).re, (w * star (Complex.I * z)).re⟩ : ℂ) = _
  simpa only [mul_comm w] using model_convention z w

/-- Real part of the complex model pairing. -/
theorem model_real_inner (z w : ℂ) : inner ℝ z w = (star z * w).re := by
  change (w * star z).re = _
  rw [mul_comm]

/-- The plus-i real slot is the imaginary part for the conjugate-first convention. -/
theorem model_imaginary_inner (z w : ℂ) : inner ℝ (Complex.I * z) w =
    (star z * w).im := by
  rw [model_real_inner]
  exact congrArg Complex.im (model_convention z w)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The Hermitian pairing in any original line frame has its actual physical coefficient. -/
theorem complexPair_coordinate (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (e : V x ≃ₗ[ℂ] ℂ) (v w : V x) :
    complexPair (h.inner x) v w =
      (h.inner x (e.symm 1) (e.symm 1) : ℂ) * (star (e v) * e w) := by
  apply Complex.ext
  · simp only [complexPair, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [inner_coordinate_pair h hh x e, model_real_inner, Complex.mul_re]
  · simp only [complexPair, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [inner_coordinate_pair h hh x e, map_smul, smul_eq_mul, model_imaginary_inner,
      Complex.mul_im]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Full power pairing, rather than only diagonal norms, in any original frame. -/
theorem canonicalPowerMetric_pair (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (e : V x ≃ₗ[ℂ] ℂ)
    (v w : TensorPower ℂ m (V x)) :
    powerPair (canonicalPowerMetric m h hh) x v w =
      (h.inner x (e.symm 1) (e.symm 1) : ℂ) ^ m *
        (star (coordinate m e v) * coordinate m e w) := by
  rw [← Complex.ofReal_pow]
  apply Complex.ext
  · simp only [powerPair, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [canonicalPowerMetric_frame m h hh x e, model_real_inner, Complex.mul_re]
  · simp only [powerPair, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [canonicalPowerMetric_frame m h hh x e, map_smul, smul_eq_mul,
      model_imaginary_inner, Complex.mul_im]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Exact Hermitian product on all pure tensors, also when the product has no factors. -/
theorem canonicalPowerMetric_tprod (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (v w : Fin m → V x) :
    powerPair (canonicalPowerMetric m h hh) x
      (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i) := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [canonicalPowerMetric_pair m h hh x e]
  simp only [coordinate_tprod, complexPair_coordinate h hh x e, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, star_prod]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Complex structure invariance holds on all vectors, including the degree-zero fibre. -/
theorem canonicalPowerMetric_hermitian (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (v w : TensorPower ℂ m (V x)) :
    powerInner (canonicalPowerMetric m h hh) x (Complex.I • v) (Complex.I • w) =
      powerInner (canonicalPowerMetric m h hh) x v w := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [canonicalPowerMetric_frame m h hh x e, canonicalPowerMetric_frame m h hh x e]
  simp [map_smul, smul_eq_mul]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The empty tensor is never zero; positive tensor degree preserves the actual zero set. -/
theorem powerSection_zeroSet (m : ℕ) (σ : HolSection (E := E) (V := V)) :
    {x | powerSection m σ x = 0} = if m = 0 then ∅ else {x | σ x = 0} := by
  ext x
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [mem_ofPred_eq, ← (coordinate m e).map_eq_zero_iff]
  simp only [powerSection, coordinate_tprod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Literal logarithmic power identity for the original section. -/
theorem canonicalPowerMetric_log (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := E) (V := V)) (x : M) :
    1 - Real.log (powerInner (canonicalPowerMetric m h hh) x
      (powerSection m σ x) (powerSection m σ x)) =
        (m : ℝ) * sectionLog (normSquare h σ) x - ((m : ℝ) - 1) := by
  rw [canonicalPowerMetric_norm, Real.log_pow, sectionLog]
  ring

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The actual exterior complex Hessian obeys the tensor power weight identity. -/
theorem canonicalPowerMetric_ddC (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (σ : HolSection (E := E) (V := V)) {n : ℕ}
    (a : Model n → M) (z : Model n) :
    ddC (fun y => -Real.log (powerInner (canonicalPowerMetric m h hh) (a y)
      (powerSection m σ (a y)) (powerSection m σ (a y)))) z =
        (m : ℝ) • ddC (fun y => frameWeight h σ (a y)) z := by
  have he : (fun y => -Real.log (powerInner (canonicalPowerMetric m h hh) (a y)
      (powerSection m σ (a y)) (powerSection m σ (a y)))) =
      (m : ℝ) • (fun y => frameWeight h σ (a y)) := by
    funext y
    rw [canonicalPowerMetric_norm, Real.log_pow]
    change -((m : ℝ) * Real.log (normSquare h σ (a y))) =
      (m : ℝ) * -Real.log (normSquare h σ (a y))
    ring
  rw [he, ddC_smul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Equality of full native bilinear fields determines the smooth metric. -/
theorem lineMetric_ext (h k : LineMetric (E := E) (V := V))
    (he : ∀ x v w, h.inner x v w = k.inner x v w) : h = k := by
  have hi : h.inner = k.inner := by
    funext x
    ext v w
    exact he x v w
  cases h
  cases k
  cases hi
  rfl

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Pure tensor pairing and Hermitian invariance determine the metric even in degree zero. -/
theorem canonicalPowerMetric_unique (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (g' : PowerMetric (sharedPowerGeometry (E := E) (V := V) m))
    (hJ : ∀ x v w, powerInner g' x (Complex.I • v) (Complex.I • w) = powerInner g' x v w)
    (hp : ∀ x (v w : Fin m → V x),
      powerPair g' x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i)) :
    g' = canonicalPowerMetric m h hh := by
  let G := sharedPowerGeometry (E := E) (V := V) m
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let g : LineMetric (E := E) (V := PowerFiber (V := V) m) := canonicalPowerMetric m h hh
  have hgJ : IsHermitian g := canonicalPowerMetric_hermitian m h hh
  apply lineMetric_ext (V := PowerFiber (V := V) m) g' g
  intro x v w
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let c := coordinate m e
  have he : c.symm 1 = PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) := by
    apply c.injective
    simp [c]
  have hv := congrArg Complex.re ((hp x (fun _ => e.symm 1) (fun _ => e.symm 1)).trans
    (canonicalPowerMetric_tprod m h hh x (fun _ => e.symm 1) (fun _ => e.symm 1)).symm)
  change g'.inner x _ _ = g.inner x _ _ at hv
  rw [inner_coordinate_pair g' hJ x c v w, inner_coordinate_pair g hgJ x c v w, he, hv]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- All metric, section, zero-set, logarithm and curvature conclusions hold for this one metric. -/
theorem canonicalPowerMetric_law (m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) : PowerMetricLaw (sharedPowerGeometry (E := E) (V := V) m) h
      (canonicalPowerMetric m h hh) := by
  refine ⟨canonicalPowerMetric_tprod m h hh, canonicalPowerMetric_hermitian m h hh,
    canonicalPowerMetric_unique m h hh, ?_, ?_⟩
  · intro σ
    exact ⟨powerSection_smooth m σ, canonicalPowerMetric_norm m h hh σ,
      powerSection_zeroSet m σ, fun x _ => canonicalPowerMetric_log m h hh σ x⟩
  · intro σ n U _ a _ _ z _
    exact canonicalPowerMetric_ddC m h hh σ a z

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V] in
/-- Degree zero has the actual native unit equivalence, smooth in both directions. -/
theorem native_power_unit :
  letI G := sharedPowerGeometry (E := E) (V := V) 0
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  ∃ e : ∀ x, PowerFiber (V := V) 0 x ≃L[ℂ] ℂ,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun _ : Fin 0 => V x) (Fin 0)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 0) => (p.proj, e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : M × ℂ => TotalSpace.mk' ℂ p.1 ((e p.1).symm p.2)) := by
  let G := sharedPowerGeometry (E := E) (V := V) 0
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let e (x : M) := coordinateContinuous 0
    (extendedLineCoordinate (trivializationAt ℂ V x) x)
  refine ⟨e, fun x => coordinate_zero _, ?_, ?_⟩
  · intro p
    have hi := (contMDiffAt_totalSpace).mp
      (show ContMDiffAt ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
        ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
        (id : TotalSpace ℂ (PowerFiber (V := V) 0) → _) p from contMDiffAt_id)
    refine hi.1.prodMk (hi.2.congr_of_eventuallyEq ?_)
    apply Filter.Eventually.of_forall
    intro q
    change coordinate 0 _ q.2 = coordinate 0 _ q.2
    rw [coordinate_zero, coordinate_zero]
  · intro p
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_fst, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
    apply Filter.Eventually.of_forall
    intro q
    change coordinate 0 _ ((coordinate 0 _).symm q.2) = q.2
    rw [coordinate_zero, coordinate_zero, LinearEquiv.apply_symm_apply]

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V] in
/-- Degree one is the original singleton equivalence with its original smooth total spaces. -/
theorem native_power_first :
  letI G := sharedPowerGeometry (E := E) (V := V) 1
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  ∃ e : ∀ x, PowerFiber (V := V) 1 x ≃L[ℂ] V x,
    (∀ x, (e x).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ (PowerFiber (V := V) 1) =>
        TotalSpace.mk' ℂ p.proj (e p.proj p.2)) ∧
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun p : TotalSpace ℂ V => TotalSpace.mk' ℂ p.proj ((e p.proj).symm p.2)) := by
  let G := sharedPowerGeometry (E := E) (V := V) 1
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let e (x : M) := (coordinateContinuous 1
    (extendedLineCoordinate (trivializationAt ℂ V x) x)).trans
      (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).symm
  have he (x : M) : (e x).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0 := by
    change (coordinate 1 (extendedLineCoordinate (trivializationAt ℂ V x) x)).trans
      (VectorBundle.continuousLinearEquivAt ℂ ℂ V x).toLinearEquiv.symm = _
    rw [extendedLineCoordinate_preferred, coordinate_one]
    exact LinearEquiv.trans_symm_cancel_right _ _
  have hev (x : M) (v : PowerFiber (V := V) 1 x) : e x v =
      PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => V x) 0 v :=
    DFunLike.congr_fun (he x) v
  refine ⟨e, he, ?_, ?_⟩
  · intro p
    rw [contMDiffAt_totalSpace]
    have hi := (contMDiffAt_totalSpace).mp
      (show ContMDiffAt ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
        ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
        (id : TotalSpace ℂ (PowerFiber (V := V) 1) → _) p from contMDiffAt_id)
    refine ⟨hi.1, hi.2.congr_of_eventuallyEq ?_⟩
    have hd := (FiberBundle.continuous_proj ℂ (PowerFiber (V := V) 1)).continuousAt
      ((trivializationAt ℂ V p.proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ V p.proj))
    filter_upwards [hd] with q hq
    change (trivializationAt ℂ V p.proj ⟨q.proj, e q.proj q.2⟩).2 =
      coordinate 1 (extendedLineCoordinate (trivializationAt ℂ V p.proj) q.proj) q.2
    rw [coordinate_one, LinearEquiv.trans_apply, extendedLineCoordinate_of_mem _ hq, hev]
    rfl
  · intro p
    rw [contMDiffAt_totalSpace]
    have hi := (contMDiffAt_totalSpace).mp
      (show ContMDiffAt ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ))
        ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞ (id : TotalSpace ℂ V → _) p from contMDiffAt_id)
    refine ⟨hi.1, hi.2.congr_of_eventuallyEq ?_⟩
    have hd := (FiberBundle.continuous_proj ℂ V).continuousAt
      ((trivializationAt ℂ V p.proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ V p.proj))
    filter_upwards [hd] with q hq
    change coordinate 1 (extendedLineCoordinate (trivializationAt ℂ V p.proj) q.proj)
      ((e q.proj).symm q.2) = (trivializationAt ℂ V p.proj ⟨q.proj, q.2⟩).2
    rw [coordinate_one, LinearEquiv.trans_apply, ← hev,
      ContinuousLinearEquiv.apply_symm_apply, extendedLineCoordinate_of_mem _ hq]
    rfl

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V] in
/-- One power geometry has both native unit and first-power identifications. -/
theorem sharedPowerGeometry_unit_first :
    UnitFirstLaw (fun m => sharedPowerGeometry (E := E) (V := V) m) :=
  ⟨native_power_unit, native_power_first⟩

/-- Native tensor-power multiplication becomes actual scalar multiplication in each line chart. -/
theorem coordinate_mul {A : Type*} [AddCommGroup A] [Module ℂ A]
    (l m : ℕ) (e : A ≃ₗ[ℂ] ℂ) (a : TensorPower ℂ l A) (b : TensorPower ℂ m A) :
    coordinate (l + m) e (TensorPower.mulEquiv (R := ℂ) (M := A) (a ⊗ₜ[ℂ] b)) =
      coordinate l e a * coordinate m e b := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod s w =>
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_eq_mul]
      rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, coordinate_tprod,
        coordinate_tprod, coordinate_tprod, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      ring
    | add b c hb hc =>
      simp only [TensorProduct.tmul_add, map_add, hb, hc, mul_add]
  | add a c ha hc =>
    simp only [TensorProduct.add_tmul, map_add, ha, hc, add_mul]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The produced metric multiplies on arbitrary power vectors, with the actual complex pairing. -/
theorem canonicalPowerMetric_mul_pair (l m : ℕ) (h : LineMetric (E := E) (V := V))
    (hh : IsHermitian h) (x : M) (a a' : PowerFiber (V := V) l x)
    (b b' : PowerFiber (V := V) m x) :
    powerPair (canonicalPowerMetric (l + m) h hh) x (powerMul a b) (powerMul a' b') =
      powerPair (canonicalPowerMetric l h hh) x a a' *
        powerPair (canonicalPowerMetric m h hh) x b b' := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  rw [canonicalPowerMetric_pair (l + m) h hh x e,
    canonicalPowerMetric_pair l h hh x e, canonicalPowerMetric_pair m h hh x e]
  simp only [powerMul, coordinate_mul, star_mul, pow_add]
  ring

end PowerMetricDescent
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uF uG uX uY
section LocalBundleMaps
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {X : M → Type uX} [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace F X)] [FiberBundle F X]
  {Y : M → Type uY} [∀ x, TopologicalSpace (Y x)]
  [TopologicalSpace (TotalSpace G Y)] [FiberBundle G Y]

/-- A fibre map with actual fixed smooth linear model in every local chart is smooth. -/
theorem smooth_bundle_map_of_local_linear (f : ∀ x, X x → Y x)
    (hf : ∀ x₀, ∃ U : Set M, U ∈ nhds x₀ ∧ ∃ A : F →L[ℂ] G,
      ∀ x ∈ U, ∀ v : X x,
        (trivializationAt G Y x₀ (TotalSpace.mk' G x (f x v))).2 =
          A ((trivializationAt F X x₀ (TotalSpace.mk' F x v)).2)) :
    ContMDiff ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ((𝓘(ℂ, E)).prod 𝓘(ℂ, G)) ∞
      (fun p : TotalSpace F X => TotalSpace.mk' G p.proj (f p.proj p.2)) := by
  intro p
  rw [contMDiffAt_totalSpace]
  have hi := (contMDiffAt_totalSpace).mp
    (show ContMDiffAt ((𝓘(ℂ, E)).prod 𝓘(ℂ, F))
      ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞ (id : TotalSpace F X → _) p from contMDiffAt_id)
  obtain ⟨U, hU, A, hA⟩ := hf p.proj
  refine ⟨hi.1, ((A.contMDiff.contMDiffAt).comp p hi.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [hi.1.continuousAt hU] with q hq
  exact hA q.proj hq q.2

end LocalBundleMaps
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section NativeMultiplication
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- The coordinate identity for the entire native tensor product, beyond pure tensors. -/
theorem coordinate_mul_linear {A : Type*} [AddCommGroup A] [Module ℂ A]
    (l m : ℕ) (e : A ≃ₗ[ℂ] ℂ) :
    (coordinate (l + m) e).toLinearMap.comp
        (TensorPower.mulEquiv (R := ℂ) (M := A)).toLinearMap =
      (TensorProduct.lid ℂ ℂ).toLinearMap.comp
        (TensorProduct.map (coordinate l e).toLinearMap (coordinate m e).toLinearMap) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  exact coordinate_mul l m e a b

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Native tensor multiplication is a smooth bundle isomorphism with multiplicative metric. -/
theorem canonicalPowerMetric_multiplication (l m : ℕ)
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) :
    MultiplicationLaw (fun k => sharedPowerGeometry (E := E) (V := V) k)
      (fun k => canonicalPowerMetric k h hh) l m := by
  let G := fun k => sharedPowerGeometry (E := E) (V := V) k
  let (x : M) := (G l).fiberTop x
  let := (G l).totalTop
  let (x : M) := (G l).addTop x
  let (x : M) := (G l).complexScalar x
  let (x : M) := (G l).realScalar x
  let (x : M) := (G l).t2 x
  let := (G l).fiberBundle
  let := (G l).complexBundle
  let := (G l).realBundle
  let := (G l).complexSmooth
  let := (G l).realSmooth
  let (x : M) := (G m).fiberTop x
  let := (G m).totalTop
  let (x : M) := (G m).addTop x
  let (x : M) := (G m).complexScalar x
  let (x : M) := (G m).realScalar x
  let (x : M) := (G m).t2 x
  let := (G m).fiberBundle
  let := (G m).complexBundle
  let := (G m).realBundle
  let := (G m).complexSmooth
  let := (G m).realSmooth
  let (x : M) := (G (l + m)).fiberTop x
  let := (G (l + m)).totalTop
  let (x : M) := (G (l + m)).addTop x
  let (x : M) := (G (l + m)).complexScalar x
  let (x : M) := (G (l + m)).realScalar x
  let (x : M) := (G (l + m)).t2 x
  let := (G (l + m)).fiberBundle
  let := (G (l + m)).complexBundle
  let := (G (l + m)).realBundle
  let := (G (l + m)).complexSmooth
  let := (G (l + m)).realSmooth
  let : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  let : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  let := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  let := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  let := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := PowerFiber (V := V) l) (E₂ := PowerFiber (V := V) m)
  let (k : ℕ) (x : M) := (G k).fiberTop x
  let (k : ℕ) := (G k).totalTop
  let (k : ℕ) := (G k).fiberBundle
  let (k : ℕ) := (G k).complexBundle
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology_isTopologicalAddGroup
    ℂ ℂ ℂ (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology_continuousSMul
    ℂ ℂ ℂ (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology_t2Space
    ℂ ℂ ℂ (PowerFiber (V := V) l) (PowerFiber (V := V) m) x
  let (x : M) (k : ℕ) : FiniteDimensional ℂ (PowerFiber (V := V) k x) :=
    (coordinate k (extendedLineCoordinate (trivializationAt ℂ V x) x)).symm.finiteDimensional
  let e (x : M) : (PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      ≃L[ℂ] PowerFiber (V := V) (l + m) x :=
    { toLinearEquiv := TensorPower.mulEquiv
      continuous_toFun :=
        (TensorPower.mulEquiv (R := ℂ) (M := V x)).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun :=
        LinearMap.continuous_of_finiteDimensional
          (TensorPower.mulEquiv (R := ℂ) (M := V x)).symm.toLinearMap }
  let A : (ℂ ⊗[ℂ] ℂ) ≃L[ℂ] ℂ :=
    { toLinearEquiv := TensorProduct.lid ℂ ℂ
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have he (y x : M) (hx : x ∈ (trivializationAt ℂ V y).baseSet)
      (v : PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x) :
      (trivializationAt ℂ (PowerFiber (V := V) (l + m)) y
          (TotalSpace.mk' ℂ x (e x v))).2 =
        A ((trivializationAt (ℂ ⊗[ℂ] ℂ)
          (fun z => PowerFiber (V := V) l z ⊗[ℂ] PowerFiber (V := V) m z) y
          (TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) x v)).2) := by
    have hc (k : ℕ) :
        ((trivializationAt ℂ (PowerFiber (V := V) k) y).continuousLinearMapAt ℂ x).toLinearMap =
          (coordinate k (extendedLineCoordinate (trivializationAt ℂ V y) x)).toLinearMap := by
      apply LinearMap.ext
      intro a
      change ((trivializationAt ℂ (PowerFiber (V := V) k) y).continuousLinearMapAt ℂ x) a =
        coordinate k (extendedLineCoordinate (trivializationAt ℂ V y) x) a
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ
        (trivializationAt ℂ (PowerFiber (V := V) k) y) hx]
      rfl
    change coordinate (l + m) (extendedLineCoordinate (trivializationAt ℂ V y) x)
      ((TensorPower.mulEquiv (R := ℂ) (M := V x)) v) =
      (TensorProduct.lid ℂ ℂ) (TensorProduct.map _ _ v)
    rw [hc l, hc m]
    exact DFunLike.congr_fun
      (coordinate_mul_linear l m (extendedLineCoordinate (trivializationAt ℂ V y) x)) v
  refine ⟨e, fun _ => rfl, ?_, ?_, canonicalPowerMetric_mul_pair l m h hh⟩
  · refine smooth_bundle_map_of_local_linear (E := E) (F := ℂ ⊗[ℂ] ℂ) (G := ℂ)
      (X := fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      (Y := PowerFiber (V := V) (l + m)) (fun x v => e x v) ?_
    intro y
    exact ⟨(trivializationAt ℂ V y).baseSet,
      (trivializationAt ℂ V y).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ V y),
      A.toContinuousLinearMap, he y⟩
  · refine smooth_bundle_map_of_local_linear (E := E) (F := ℂ) (G := ℂ ⊗[ℂ] ℂ)
      (X := PowerFiber (V := V) (l + m))
      (Y := fun x => PowerFiber (V := V) l x ⊗[ℂ] PowerFiber (V := V) m x)
      (fun x v => (e x).symm v) ?_
    intro y
    refine ⟨(trivializationAt ℂ V y).baseSet,
      (trivializationAt ℂ V y).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ V y),
      A.symm.toContinuousLinearMap, ?_⟩
    intro x hx v
    apply A.injective
    change A _ = A (A.symm _)
    rw [A.apply_symm_apply, ← he y x hx, (e x).apply_symm_apply]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Every metric uses the same native tensor-power geometry, with all coherence laws. -/
theorem power_system : PowerSystemContract (E := E) (V := V) := by
  refine ⟨fun k => sharedPowerGeometry (E := E) (V := V) k,
    fun k => sharedPowerGeometry_atlas k, sharedPowerGeometry_unit_first, ?_⟩
  intro h hh
  refine ⟨fun k => canonicalPowerMetric k h hh, fun k => canonicalPowerMetric_law k h hh,
    fun l m => canonicalPowerMetric_multiplication l m h hh, ?_, ?_, ?_, ?_⟩
  · intro l m n x a b c
    exact TensorPower.mul_assoc a b c
  · intro σ m x
    change PiTensorProduct.tprod ℂ (fun _ : Fin (m + 1) => σ x) = _
    rw [powerMul, powerSection, powerSection, ← TensorPower.gMul_def,
      TensorPower.tprod_mul_tprod]
    congr 1
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  · intro m x a
    exact ⟨TensorPower.one_mul a, TensorPower.mul_one a⟩
  · intro h' c hh' _hc hi g' hg' m x a b
    have heq := canonicalPowerMetric_unique m h' hh' (g' m) (hg' m).2.1 (hg' m).1
    rw [heq]
    let e := extendedLineCoordinate (trivializationAt ℂ V x) x
    change rawPowerBilinear m h' x a b = c x ^ m * rawPowerBilinear m h x a b
    rw [rawPowerBilinear_frame m h' hh' x e, rawPowerBilinear_frame m h hh x e,
      hi, mul_pow]
    ring

end NativeMultiplication
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uB uF uX
section RealBundleRestriction
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {B : Type uB} [TopologicalSpace B] (X : B → Type uX)
  [TopologicalSpace (TotalSpace F X)] [∀ x, TopologicalSpace (X x)]
  [∀ x, AddCommGroup (X x)] [∀ x, Module ℂ (X x)]
  [∀ x, Module ℝ (X x)] [∀ x, IsScalarTower ℝ ℂ (X x)]
  [FiberBundle F X] [VectorBundle ℂ F X]

/-- Scalar restriction preserves the actual atlas for arbitrary complex fibre models. -/
theorem native_vectorBundle_real : VectorBundle ℝ F X := by
  let lin (e : Trivialization F (π F X)) [MemTrivializationAtlas e] : e.IsLinear ℝ :=
    ⟨fun x hx => ((e.linearEquivAt ℂ x hx).toLinearMap.restrictScalars ℝ).isLinear⟩
  refine ⟨fun e _ => lin e, ?_⟩
  intro e e' _ _
  have h := (ContinuousLinearMap.continuous_restrictScalars (𝕜 := ℂ) (E := F)
    (F := F) ℝ).comp_continuousOn (continuousOn_coordChange (R := ℂ) e e')
  apply h.congr
  intro x hx
  ext v
  change e.coordChangeL ℝ e' x v = e.coordChangeL ℂ e' x v
  rw [e.coordChangeL_apply' e' hx, e.coordChangeL_apply' e' hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [ChartedSpace E B]
  [VectorBundle ℝ F X] [ContMDiffVectorBundle ∞ F X 𝓘(ℂ, E)]

omit [∀ x, IsScalarTower ℝ ℂ (X x)] in
/-- Real smoothness follows from the original complex transition functions. -/
theorem native_contMDiffVectorBundle_real : ContMDiffVectorBundle ∞ F X 𝓘(ℝ, E) := by
  constructor
  intro e e' _ _
  have h := contMDiffOn_restrict_scalars
    (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) e e')
  have ht := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff (n := ∞)
  apply (ht.comp_contMDiffOn h).congr
  intro x hx
  ext v
  change e.coordChangeL ℝ e' x v = e.coordChangeL ℂ e' x v
  rw [e.coordChangeL_apply' e' hx, e.coordChangeL_apply' e' hx]
end RealBundleRestriction

section BinaryCoordinates
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The native binary tensor line coordinate is scalar multiplication after the two charts. -/
def binaryCoordinate (e : V ≃ₗ[ℂ] ℂ) (f : W ≃ₗ[ℂ] ℂ) : V ⊗[ℂ] W ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr e f).trans (TensorProduct.lid ℂ ℂ)

/-- The actual binary line coordinate multiplies the two original coordinates. -/
@[simp]
theorem binaryCoordinate_tmul (e : V ≃ₗ[ℂ] ℂ) (f : W ≃ₗ[ℂ] ℂ) (v : V) (w : W) :
    binaryCoordinate e f (v ⊗ₜ[ℂ] w) = e v * f w := rfl

/-- Every tensor transforms by the actual product of the two line transitions. -/
theorem binaryCoordinate_change (e e' : V ≃ₗ[ℂ] ℂ) (f f' : W ≃ₗ[ℂ] ℂ)
    (a : V ⊗[ℂ] W) :
    binaryCoordinate e' f' a = e' (e.symm 1) * f' (f.symm 1) * binaryCoordinate e f a := by
  have hm : (binaryCoordinate e' f').toLinearMap =
      (e' (e.symm 1) * f' (f.symm 1)) • (binaryCoordinate e f).toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change e' v * f' w = (e' (e.symm 1) * f' (f.symm 1)) * (e v * f w)
    rw [linear_coordinate_transition e e' v, linear_coordinate_transition f f' w]
    ring
  exact DFunLike.congr_fun hm a
/-- Every vector in a tensor product of lines is an actual pure tensor. -/
theorem binary_pure_representation (e : V ≃ₗ[ℂ] ℂ) (f : W ≃ₗ[ℂ] ℂ)
    (a : V ⊗[ℂ] W) :
    a = (binaryCoordinate e f a • e.symm 1) ⊗ₜ[ℂ] f.symm 1 := by
  apply (binaryCoordinate e f).injective
  simp

end BinaryCoordinates
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV uW
section BinaryMetricDescent
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

/-- Native binary tensor model norm instance for the actual bundle. -/
local instance binaryModelNorm : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
  DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
/-- Native binary tensor model space instance for the actual bundle. -/
local instance binaryModelSpace : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
  DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
/-- Native binary tensor model real space instance for the actual bundle. -/
local instance binaryModelRealSpace : NormedSpace ℝ (ℂ ⊗[ℂ] ℂ) :=
  NormedSpace.complexToReal
/-- Native binary tensor fiber topology instance for the actual bundle. -/
local instance binaryFiberTopology (x : M) : TopologicalSpace (V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
/-- Native binary tensor total topology instance for the actual bundle. -/
local instance binaryTotalTopology :
    TopologicalSpace (TotalSpace (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x)) :=
  Bundle.TensorProduct.tensorTotalSpaceTop (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native binary tensor fiber bundle instance for the actual bundle. -/
local instance binaryFiberBundle : FiberBundle (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.fiberBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native binary tensor complex bundle instance for the actual bundle. -/
local instance binaryComplexBundle :
    VectorBundle ℂ (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.vectorBundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
/-- Native binary tensor complex smooth instance for the actual bundle. -/
local instance binaryComplexSmooth :
    ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) 𝓘(ℂ, E) :=
  (Bundle.TensorProduct.vectorPrebundle (𝕜 := ℂ) (F₁ := ℂ) (F₂ := ℂ)
    (E₁ := V) (E₂ := W)).contMDiffVectorBundle 𝓘(ℂ, E)
/-- Native binary tensor add instance for the actual bundle. -/
local instance binaryAdd (x : M) : IsTopologicalAddGroup (V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.tensorFiberTopology_isTopologicalAddGroup ℂ ℂ ℂ V W x
/-- Native binary tensor complex s mul instance for the actual bundle. -/
local instance binaryComplexSMul (x : M) : ContinuousSMul ℂ (V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.tensorFiberTopology_continuousSMul ℂ ℂ ℂ V W x
/-- Native binary tensor t2 instance for the actual bundle. -/
local instance binaryT2 (x : M) : T2Space (V x ⊗[ℂ] W x) :=
  Bundle.TensorProduct.tensorFiberTopology_t2Space ℂ ℂ ℂ V W x
/-- Native binary tensor real s mul instance for the actual bundle. -/
local instance binaryRealSMul (x : M) : ContinuousConstSMul ℝ (V x ⊗[ℂ] W x) :=
  ⟨fun r => by
    have he (v : V x ⊗[ℂ] W x) : (r : ℂ) • v = r • v :=
      IsScalarTower.algebraMap_smul ℂ r v
    exact (continuous_const_smul (r : ℂ)).congr he⟩
/-- Native binary tensor real bundle instance for the actual bundle. -/
local instance binaryRealBundle : VectorBundle ℝ (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) :=
  native_vectorBundle_real (fun x => V x ⊗[ℂ] W x)
/-- Native binary tensor real smooth instance for the actual bundle. -/
local instance binaryRealSmooth :
    ContMDiffVectorBundle ∞ (ℂ ⊗[ℂ] ℂ) (fun x => V x ⊗[ℂ] W x) 𝓘(ℝ, E) :=
  native_contMDiffVectorBundle_real (fun x => V x ⊗[ℂ] W x)

/-- Scalar multiplication is continuous for the pinned DG binary model norm. -/
def binaryModelCoordinate : (ℂ ⊗[ℂ] ℂ) ≃L[ℂ] ℂ :=
  { toLinearEquiv := TensorProduct.lid ℂ ℂ
    continuous_toFun := (TensorProduct.lid ℂ ℂ).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := (TensorProduct.lid ℂ ℂ).symm.toLinearMap.continuous_of_finiteDimensional }

/-- A line chart induces a continuous binary coordinate in the actual tensor topology. -/
def binaryCoordinateContinuous (x : M) (e : V x ≃ₗ[ℂ] ℂ) (f : W x ≃ₗ[ℂ] ℂ) :
    (V x ⊗[ℂ] W x) ≃L[ℂ] ℂ := by
  let : FiniteDimensional ℂ (V x) := e.symm.finiteDimensional
  let : FiniteDimensional ℂ (W x) := f.symm.finiteDimensional
  exact { toLinearEquiv := binaryCoordinate e f
          continuous_toFun := (binaryCoordinate e f).toLinearMap.continuous_of_finiteDimensional
          continuous_invFun :=
            (binaryCoordinate e f).symm.toLinearMap.continuous_of_finiteDimensional }

/-- The same binary coordinate with real scalars and unchanged topology. -/
def binaryCoordinateReal (x : M) (e : V x ≃ₗ[ℂ] ℂ) (f : W x ≃ₗ[ℂ] ℂ) :
    (V x ⊗[ℂ] W x) ≃L[ℝ] ℂ :=
  { toLinearEquiv := (binaryCoordinate e f).restrictScalars ℝ
    continuous_toFun := (binaryCoordinateContinuous x e f).continuous
    continuous_invFun := (binaryCoordinateContinuous x e f).symm.continuous }

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] [VectorBundle ℂ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)] in
/-- Product frame norms and the actual tensor transition cancel exactly. -/
theorem binary_metric_frame_independent
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (e e' : V x ≃ₗ[ℂ] ℂ) (f f' : W x ≃ₗ[ℂ] ℂ) (v w : V x ⊗[ℂ] W x) :
    (h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1)) *
        inner ℝ (binaryCoordinate e f v) (binaryCoordinate e f w) =
      (h.inner x (e'.symm 1) (e'.symm 1) * k.inner x (f'.symm 1) (f'.symm 1)) *
        inner ℝ (binaryCoordinate e' f' v) (binaryCoordinate e' f' w) := by
  have he := inner_coordinate_diagonal h hh x e' (e.symm 1)
  have hf := inner_coordinate_diagonal k hk x f' (f.symm 1)
  rw [binaryCoordinate_change e e' f f' v, binaryCoordinate_change e e' f f' w,
    complex_inner_mul, map_mul, he, hf]
  ring

/-- The global binary bilinear form is computed in the original preferred frames. -/
def rawBinaryBilinear (h : LineMetric (E := E) (V := V))
    (k : LineMetric (E := E) (V := W)) (x : M) :
    (V x ⊗[ℂ] W x) →L[ℝ] (V x ⊗[ℂ] W x) →L[ℝ] ℝ :=
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  (h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1)) •
    coordinateBilinear (binaryCoordinateReal x e f)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)] in
/-- Any pair of actual line frames computes the descended bilinear form. -/
theorem rawBinaryBilinear_frame
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (e : V x ≃ₗ[ℂ] ℂ) (f : W x ≃ₗ[ℂ] ℂ) (v w : V x ⊗[ℂ] W x) :
    rawBinaryBilinear h k x v w =
      (h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1)) *
        inner ℝ (binaryCoordinate e f v) (binaryCoordinate e f w) :=
  binary_metric_frame_independent h hh k hk x _ e _ f v w

omit [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousConstSMul ℝ (W x)] [VectorBundle ℝ ℂ W] in
/-- Local binary coordinates agree with the literal pinned tensor trivialization. -/
theorem binary_trivialization_coordinate (y x : M)
    (hx : x ∈ (trivializationAt ℂ V y).baseSet ∩ (trivializationAt ℂ W y).baseSet)
    (a : V x ⊗[ℂ] W x) :
    binaryCoordinate (extendedLineCoordinate (trivializationAt ℂ V y) x)
        (extendedLineCoordinate (trivializationAt ℂ W y) x) a =
      binaryModelCoordinate ((trivializationAt (ℂ ⊗[ℂ] ℂ)
        (fun z => V z ⊗[ℂ] W z) y (TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) x a)).2) := by
  have he : ((trivializationAt ℂ V y).continuousLinearMapAt ℂ x).toLinearMap =
      (extendedLineCoordinate (trivializationAt ℂ V y) x).toLinearMap := by
    apply LinearMap.ext
    intro v
    change ((trivializationAt ℂ V y).continuousLinearMapAt ℂ x) v = _
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hx.1,
      extendedLineCoordinate_of_mem _ hx.1]
    rfl
  have hf : ((trivializationAt ℂ W y).continuousLinearMapAt ℂ x).toLinearMap =
      (extendedLineCoordinate (trivializationAt ℂ W y) x).toLinearMap := by
    apply LinearMap.ext
    intro v
    change ((trivializationAt ℂ W y).continuousLinearMapAt ℂ x) v = _
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hx.2,
      extendedLineCoordinate_of_mem _ hx.2]
    rfl
  change binaryCoordinate _ _ a = (TensorProduct.lid ℂ ℂ) (TensorProduct.map _ _ a)
  rw [he, hf]
  rfl

omit [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousConstSMul ℝ (W x)] [VectorBundle ℝ ℂ W] in
/-- The inverse tensor chart has exactly the model scalar coordinate. -/
theorem binary_trivialization_inverse_coordinate (y x : M)
    (hx : x ∈ (trivializationAt ℂ V y).baseSet ∩ (trivializationAt ℂ W y).baseSet)
    (z : ℂ ⊗[ℂ] ℂ) :
    binaryCoordinate (extendedLineCoordinate (trivializationAt ℂ V y) x)
        (extendedLineCoordinate (trivializationAt ℂ W y) x)
        ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => V z ⊗[ℂ] W z) y).symm x z) =
      binaryModelCoordinate z := by
  rw [binary_trivialization_coordinate y x hx,
    Trivialization.apply_mk_symm _ hx]

/-- A smooth positive Hermitian tensor metric descends in the original DG topology. -/
def canonicalBinaryMetric (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x => V x ⊗[ℂ] W x) := by
  refine {
    inner := rawBinaryBilinear h k
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x v w
    let e := extendedLineCoordinate (trivializationAt ℂ V x) x
    let f := extendedLineCoordinate (trivializationAt ℂ W x) x
    change _ * inner ℝ (binaryCoordinate e f v) (binaryCoordinate e f w) =
      _ * inner ℝ (binaryCoordinate e f w) (binaryCoordinate e f v)
    rw [real_inner_comm]
  · intro x v hv
    unfold rawBinaryBilinear
    apply coordinateBilinear_positive _ _ _ v hv
    exact mul_pos (h.pos x _ (by simp)) (k.pos x _ (by simp))
  · intro x
    unfold rawBinaryBilinear
    apply coordinateBilinear_bounded
    exact mul_pos (h.pos x _ (by simp)) (k.pos x _ (by simp))
  · intro y
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let e := trivializationAt ℂ V y
    let f := trivializationAt ℂ W y
    have he : e.baseSet ∈ nhds y := e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ V y)
    have hf : f.baseSet ∈ nhds y := f.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ W y)
    have hs := ((smooth_line_frame_norm h e).contMDiffAt he).mul
      ((smooth_line_frame_norm k f).contMDiffAt hf)
    let : Module ℝ (ℂ ⊗[ℂ] ℂ) := binaryModelRealSpace.toModule
    let A : (ℂ ⊗[ℂ] ℂ) ≃L[ℝ] ℂ :=
      { toLinearEquiv := binaryModelCoordinate.toLinearEquiv.restrictScalars ℝ
        continuous_toFun := binaryModelCoordinate.continuous
        continuous_invFun := binaryModelCoordinate.symm.continuous }
    let : NormedAddCommGroup ((ℂ ⊗[ℂ] ℂ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedSpace ℝ ((ℂ ⊗[ℂ] ℂ) →L[ℝ] ℝ) := inferInstance
    let : NormedAddCommGroup ((ℂ ⊗[ℂ] ℂ) →L[ℝ] (ℂ ⊗[ℂ] ℂ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let b := coordinateBilinear A
    have hb : ContMDiffAt 𝓘(ℝ, E)
        𝓘(ℝ, (ℂ ⊗[ℂ] ℂ) →L[ℝ] (ℂ ⊗[ℂ] ℂ) →L[ℝ] ℝ) ∞ (fun _ : M => b) y :=
      contMDiffAt_const
    apply (hs.smul hb).congr_of_eventuallyEq
    filter_upwards [he, hf] with x hxe hxf
    ext z w
    have hx : x ∈ (trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => V z ⊗[ℂ] W z) y).baseSet :=
      ⟨hxe, hxf⟩
    rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) (x₀ := y) (x := x)
      (F₁ := ℂ ⊗[ℂ] ℂ) (F₂ := ℂ ⊗[ℂ] ℂ) (F₃ := ℝ)
      (E₁ := fun x => V x ⊗[ℂ] W x) (E₂ := fun x => V x ⊗[ℂ] W x)
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    change rawBinaryBilinear h k x
      ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => V z ⊗[ℂ] W z) y).symm x z)
      ((trivializationAt (ℂ ⊗[ℂ] ℂ) (fun z => V z ⊗[ℂ] W z) y).symm x w) =
      (h.inner x (e.symm x 1) (e.symm x 1) * k.inner x (f.symm x 1) (f.symm x 1)) *
        inner ℝ (binaryModelCoordinate z) (binaryModelCoordinate w)
    rw [rawBinaryBilinear_frame h hh k hk x (extendedLineCoordinate e x)
      (extendedLineCoordinate f x), binary_trivialization_inverse_coordinate y x ⟨hxe, hxf⟩ z,
      binary_trivialization_inverse_coordinate y x ⟨hxe, hxf⟩ w,
      extendedLineCoordinate_of_mem e hxe, extendedLineCoordinate_of_mem f hxf]
    rfl

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- Full binary complex pairing in any pair of original line coordinates. -/
theorem canonicalBinaryMetric_pair (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (e : V x ≃ₗ[ℂ] ℂ) (f : W x ≃ₗ[ℂ] ℂ) (v w : V x ⊗[ℂ] W x) :
    complexPair ((canonicalBinaryMetric h hh k hk).inner x) v w =
      ((h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1) : ℝ) : ℂ) *
        (star (binaryCoordinate e f v) * binaryCoordinate e f w) := by
  change complexPair (rawBinaryBilinear h k x) v w = _
  apply Complex.ext
  · simp only [complexPair, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [rawBinaryBilinear_frame h hh k hk x e f, model_real_inner, Complex.mul_re]
  · simp only [complexPair, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [rawBinaryBilinear_frame h hh k hk x e f, map_smul, smul_eq_mul,
      model_imaginary_inner, Complex.mul_im]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The complex pairing multiplies on actual tensor vectors. -/
theorem canonicalBinaryMetric_pair_tmul
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (v v' : V x) (w w' : W x) :
    complexPair ((canonicalBinaryMetric h hh k hk).inner x) (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      complexPair (h.inner x) v v' * complexPair (k.inner x) w w' := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  rw [canonicalBinaryMetric_pair h hh k hk x e f,
    complexPair_coordinate h hh x e, complexPair_coordinate k hk x f]
  simp only [binaryCoordinate_tmul, Complex.ofReal_mul, star_mul]
  ring

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The real part has the exact minus sign from the two plus-i slots. -/
theorem canonicalBinaryMetric_tmul
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (v v' : V x) (w w' : W x) :
    (canonicalBinaryMetric h hh k hk).inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      h.inner x v v' * k.inner x w w' -
        h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w' :=
  congrArg Complex.re (canonicalBinaryMetric_pair_tmul h hh k hk x v v' w w')

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The descended binary metric is Hermitian on all vectors. -/
theorem canonicalBinaryMetric_hermitian
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (a b : V x ⊗[ℂ] W x) :
    (canonicalBinaryMetric h hh k hk).inner x (Complex.I • a) (Complex.I • b) =
      (canonicalBinaryMetric h hh k hk).inner x a b := by
  change rawBinaryBilinear h k x _ _ = rawBinaryBilinear h k x _ _
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  rw [rawBinaryBilinear_frame h hh k hk x e f, rawBinaryBilinear_frame h hh k hk x e f]
  simp [map_smul, smul_eq_mul]


omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The full pure-tensor real formula determines the native binary metric uniquely. -/
theorem canonicalBinaryMetric_unique
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x => V x ⊗[ℂ] W x))
    (hp : ∀ x (v v' : V x) (w w' : W x),
      g'.inner x (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        h.inner x v v' * k.inner x w w' -
          h.inner x (Complex.I • v) v' * k.inner x (Complex.I • w) w') :
    g' = canonicalBinaryMetric h hh k hk := by
  have he : g'.inner = (canonicalBinaryMetric h hh k hk).inner := by
    funext x
    ext a b
    let e := extendedLineCoordinate (trivializationAt ℂ V x) x
    let f := extendedLineCoordinate (trivializationAt ℂ W x) x
    rw [binary_pure_representation e f a, binary_pure_representation e f b,
      hp, canonicalBinaryMetric_tmul]
  have extMetric (g₁ g₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ (ℂ ⊗[ℂ] ℂ)
      (fun x => V x ⊗[ℂ] W x)) (hi : g₁.inner = g₂.inner) : g₁ = g₂ := by
    cases g₁
    cases g₂
    cases hi
    rfl
  exact extMetric g' _ he

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The square norm is the product, with no imaginary diagonal remainder. -/
theorem canonicalBinaryMetric_norm
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (k : LineMetric (E := E) (V := W)) (hk : IsHermitian k)
    (x : M) (v : V x) (w : W x) :
    (canonicalBinaryMetric h hh k hk).inner x (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) =
      h.inner x v v * k.inner x w w := by
  rw [canonicalBinaryMetric_tmul, metric_I_self (h.inner x) (h.symm x) (hh x),
    zero_mul, sub_zero]

omit [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℝ ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousConstSMul ℝ (W x)] [VectorBundle ℝ ℂ W] in
/-- Tensoring two line vectors introduces no new zero set. -/
theorem binary_zero_iff (x : M) (v : V x) (w : W x) :
    v ⊗ₜ[ℂ] w = 0 ↔ v = 0 ∨ w = 0 := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  rw [← (binaryCoordinate e f).map_eq_zero_iff, binaryCoordinate_tmul, mul_eq_zero,
    e.map_eq_zero_iff, f.map_eq_zero_iff]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- The complete binary metric contract, including the actual smooth section and curvature law. -/
theorem binary_metric : BinaryContract (E := E) (V := V) (W := W) := by
  intro h hh k hk
  refine ⟨binaryRealBundle, canonicalBinaryMetric h hh k hk,
    canonicalBinaryMetric_tmul h hh k hk, canonicalBinaryMetric_hermitian h hh k hk,
    canonicalBinaryMetric_unique h hh k hk, ?_, ?_⟩
  · intro σ τ
    refine ⟨fun _ => rfl, fun x => canonicalBinaryMetric_norm h hh k hk x (σ x) (τ x),
      ?_, ?_⟩
    · ext x
      exact binary_zero_iff x (σ x) (τ x)
    · intro x hx hy
      change 1 - Real.log ((canonicalBinaryMetric h hh k hk).inner x
        (σ x ⊗ₜ[ℂ] τ x) (σ x ⊗ₜ[ℂ] τ x)) = _
      rw [canonicalBinaryMetric_norm, Real.log_mul (h.pos x _ hx).ne' (k.pos x _ hy).ne']
      change 1 - (Real.log (normSquare h σ x) + Real.log (normSquare k τ x)) =
        (1 - Real.log (normSquare h σ x)) + (1 - Real.log (normSquare k τ x)) - 1
      ring
  · intro e f
    have hw (x : M) (hx : e x ≠ 0) (hy : f x ≠ 0) :
        -Real.log ((canonicalBinaryMetric h hh k hk).inner x
          (e x ⊗ₜ[ℂ] f x) (e x ⊗ₜ[ℂ] f x)) = frameWeight h e x + frameWeight k f x := by
      rw [canonicalBinaryMetric_norm, Real.log_mul (h.pos x _ hx).ne' (k.pos x _ hy).ne']
      change -(_ + _) = -_ + -_
      ring
    refine ⟨hw, ?_⟩
    intro n U hU a ha he z hz
    have hφ : ContDiffOn ℝ ∞ (fun y => frameWeight h e (a y)) U :=
      (((contMDiff_normSquare h e).comp_contMDiffOn ha).contDiffOn.log
        (fun y hy => (h.pos (a y) _ (he y hy).1).ne')).neg
    have hψ : ContDiffOn ℝ ∞ (fun y => frameWeight k f (a y)) U :=
      (((contMDiff_normSquare k f).comp_contMDiffOn ha).contDiffOn.log
        (fun y hy => (k.pos (a y) _ (he y hy).2).ne')).neg
    have heq : (fun y => -Real.log ((canonicalBinaryMetric h hh k hk).inner (a y)
        (e (a y) ⊗ₜ[ℂ] f (a y)) (e (a y) ⊗ₜ[ℂ] f (a y)))) =ᶠ[𝓝 z]
        (fun y => frameWeight h e (a y)) + (fun y => frameWeight k f (a y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hw (a y) (he y hy).1 (he y hy).2
    change ddC (fun y => -Real.log ((canonicalBinaryMetric h hh k hk).inner (a y)
      (e (a y) ⊗ₜ[ℂ] f (a y)) (e (a y) ⊗ₜ[ℂ] f (a y)))) z = _
    exact (ddC_congr heq).trans (ddC_add hU hφ hψ hz)

end BinaryMetricDescent
end GlobalHermitianTensorMetric


namespace GlobalHermitianTensorMetric
universe uE uM uV
section GeneralPowerAtlas
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

variable (m : ℕ) (G : PowerGeometry (E := E) (V := V) m)
omit [IsScalarTower ℝ ℂ E] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The literal atlas law, without any chosen metric, makes powers of local sections smooth. -/
theorem powerSection_contMDiffAt_atlas (hG : PowerAtlasLaw G) (s : ∀ x, V x) (y : M)
    (hs : ContMDiffAt 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (s x)) y) :
  letI (x : M) := G.fiberTop x
  letI := G.totalTop
  letI (x : M) := G.addTop x
  letI (x : M) := G.complexScalar x
  letI (x : M) := G.realScalar x
  letI (x : M) := G.t2 x
  letI := G.fiberBundle
  letI := G.complexBundle
  letI := G.realBundle
  letI := G.complexSmooth
  letI := G.realSmooth
  ContMDiffAt 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (powerSection m s x)) y := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  rw [contMDiffAt_section] at hs ⊢
  apply (hs.pow m).congr_of_eventuallyEq
  filter_upwards [(trivializationAt ℂ V y).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ V y)] with x hx
  simp only [powerSection]
  rw [hG.2 y x hx]
  simp

omit [IsScalarTower ℝ ℂ E] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Smooth power sections are produced for every native geometry satisfying the original atlas. -/
theorem powerSection_smooth_atlas (hG : PowerAtlasLaw G)
    (s : HolSection (E := E) (V := V)) : PowerSectionSmooth G (powerSection m s) := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  exact fun y => powerSection_contMDiffAt_atlas m G hG s y (s.contMDiff y)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- A Hermitian real metric has the expected real diagonal complex pairing. -/
theorem complexPair_diagonal (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (x : M) (v : V x) : complexPair (h.inner x) v v = (h.inner x v v : ℂ) := by
  apply Complex.ext
  · rfl
  · exact metric_I_self (h.inner x) (h.symm x) (hh x) v

omit [IsScalarTower ℝ ℂ E] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- A pure-pair formula implies the actual diagonal power norm on any native atlas. -/
theorem power_norm_of_pair (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (g : PowerMetric G)
    (hp : ∀ x (v w : Fin m → V x),
      powerPair g x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i))
    (s : ∀ x, V x) (x : M) :
    powerInner g x (powerSection m s x) (powerSection m s x) = h.inner x (s x) (s x) ^ m := by
  have he := hp x (fun _ => s x) (fun _ => s x)
  simp only [complexPair_diagonal h hh, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.ofReal_pow] at he
  exact congrArg Complex.re he

omit [IsScalarTower ℝ ℂ E] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- All metric laws follow from the actual pure-pair formula and literal atlas. -/
theorem power_metric_law_of_pair (hG : PowerAtlasLaw G)
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) (g : PowerMetric G)
    (hJ : ∀ x a b, powerInner g x (Complex.I • a) (Complex.I • b) = powerInner g x a b)
    (hp : ∀ x (v w : Fin m → V x),
      powerPair g x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h.inner x) (v i) (w i)) : PowerMetricLaw G h g := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  refine ⟨hp, hJ, ?_, ?_, ?_⟩
  · intro g' hJ' hp'
    apply lineMetric_ext (V := PowerFiber (V := V) m) g' g
    intro x a b
    let e := extendedLineCoordinate (trivializationAt ℂ V x) x
    let c := coordinate m e
    have he : c.symm 1 = PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) := by
      apply c.injective
      simp [c]
    have hv := congrArg Complex.re ((hp' x (fun _ => e.symm 1) (fun _ => e.symm 1)).trans
      (hp x (fun _ => e.symm 1) (fun _ => e.symm 1)).symm)
    change g'.inner x _ _ = g.inner x _ _ at hv
    rw [inner_coordinate_pair g' hJ' x c a b, inner_coordinate_pair g hJ x c a b, he, hv]
  · intro σ
    refine ⟨powerSection_smooth_atlas m G hG σ, power_norm_of_pair m G h hh g hp σ,
      powerSection_zeroSet m σ, ?_⟩
    intro x _hx
    rw [power_norm_of_pair m G h hh g hp σ, Real.log_pow]
    change 1 - (m : ℝ) * Real.log (normSquare h σ x) =
      (m : ℝ) * (1 - Real.log (normSquare h σ x)) - ((m : ℝ) - 1)
    ring
  · intro σ n U _hU a _ha _he z _hz
    have heq : (fun y => -Real.log (powerInner g (a y)
        (powerSection m σ (a y)) (powerSection m σ (a y)))) =
        (m : ℝ) • (fun y => frameWeight h σ (a y)) := by
      funext y
      rw [power_norm_of_pair m G h hh g hp σ, Real.log_pow]
      change -((m : ℝ) * Real.log (normSquare h σ (a y))) =
        (m : ℝ) * -Real.log (normSquare h σ (a y))
      ring
    rw [heq, ddC_smul]

/-- The prescribed-power ratio is defined using only the original preferred frame. -/
def prescribedPowerRatio (h : LineMetric (E := E) (V := V)) (target : PowerMetric G) (x : M) : ℝ :=
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  powerInner target x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1))
      (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1)) /
    h.inner x (e.symm 1) (e.symm 1) ^ m

omit [IsScalarTower ℝ ℂ E] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Every prescribed-power ratio is strictly positive, including on zero-dimensional bases. -/
theorem prescribedPowerRatio_pos (h : LineMetric (E := E) (V := V))
    (target : PowerMetric G) (x : M) : 0 < prescribedPowerRatio m G h target x := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  have hp : PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ≠ 0 := by
    intro he
    have hc := congrArg (coordinate m e) he
    simp at hc
  exact div_pos (target.pos x _ hp) (pow_pos (h.pos x _ (by simp)) m)

omit [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- The target pairing is the produced ratio times the original physical product pairing. -/
theorem prescribedPowerRatio_pair (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (target : PowerMetric G)
    (hJ : ∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) =
      powerInner target x a b)
    (x : M) (v w : Fin m → V x) :
    powerPair target x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      (prescribedPowerRatio m G h target x : ℂ) *
        ∏ i, complexPair (h.inner x) (v i) (w i) := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let c := coordinate m e
  have he : c.symm 1 = PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) := by
    apply c.injective
    simp [c]
  have hq : h.inner x (e.symm 1) (e.symm 1) ≠ 0 := (h.pos x _ (by simp)).ne'
  have hqC : (h.inner x (e.symm 1) (e.symm 1) : ℂ) ≠ 0 := by exact_mod_cast hq
  change complexPair (target.inner x) _ _ = _
  rw [complexPair_coordinate target hJ x c, he]
  simp only [c, coordinate_tprod, complexPair_coordinate h hh x e,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, star_prod]
  change _ = ((target.inner x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1))
    (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1)) /
      h.inner x (e.symm 1) (e.symm 1) ^ m : ℝ) : ℂ) * _
  rw [Complex.ofReal_div, Complex.ofReal_pow]
  field_simp

omit [IsScalarTower ℝ ℂ E]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
/-- Any nonzero original line vector computes the same target ratio. -/
theorem prescribedPowerRatio_frame (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (target : PowerMetric G)
    (hJ : ∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) =
      powerInner target x a b)
    (x : M) (v : V x) (hv : v ≠ 0) :
    prescribedPowerRatio m G h target x =
      powerInner target x (PiTensorProduct.tprod ℂ (fun _ : Fin m => v))
        (PiTensorProduct.tprod ℂ (fun _ : Fin m => v)) /
        h.inner x v v ^ m := by
  have he := prescribedPowerRatio_pair m G h hh target hJ x (fun _ => v) (fun _ => v)
  simp only [complexPair_diagonal h hh, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at he
  rw [eq_div_iff (pow_pos (h.pos x v hv) m).ne']
  exact (congrArg Complex.re he).symm


omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Local frames of the given power atlas prove smoothness of the actual target ratio. -/
theorem prescribedPowerRatio_smooth (hG : PowerAtlasLaw G)
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h) (target : PowerMetric G)
    (hJ : ∀ x a b, powerInner target x (Complex.I • a) (Complex.I • b) =
      powerInner target x a b) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (prescribedPowerRatio m G h target) := by
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  intro x
  let e := trivializationAt ℂ V x
  let b := Module.Basis.singleton (Fin 1) ℂ
  let s := e.localFrame b 0
  have he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => s) e.baseSet := by
    apply (e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b).congr
    intro i y _
    exact congrArg (fun j => e.localFrame b j y) (Subsingleton.elim i 0)
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ℂ V x
  have hp : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun y => TotalSpace.mk' ℂ y (powerSection m s y)) e.baseSet := by
    intro y hy
    exact (powerSection_contMDiffAt_atlas m G hG s y
      ((he.contMDiffOn 0).contMDiffAt (e.open_baseSet.mem_nhds hy))).contMDiffWithinAt
  have hpr := contMDiffOn_section_real hp
  have hn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => powerInner target y (powerSection m s y) (powerSection m s y)) e.baseSet := by
    intro y hy
    have ht := (target.contMDiff y).contMDiffWithinAt.clm_bundle_apply₂
      (F₁ := ℂ) (F₂ := ℂ) (hpr y hy) (hpr y hy)
    rw [contMDiffWithinAt_totalSpace] at ht
    exact ht.2
  have hs := hn.div₀ ((contMDiffOn_frame_norm h he).pow m)
    (fun y hy => (pow_pos (h.pos y _ (frame_ne_zero he hy)) m).ne')
  apply (hs.contMDiffAt (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact prescribedPowerRatio_frame m G h hh target hJ y (s y) (frame_ne_zero he hy)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
/-- A prescribed Hermitian metric on the literal power bundle has a smooth positive root. -/
theorem prescribed_power_root : PrescribedPowerRootContract (E := E) (V := V) := by
  intro m hm G hG h hh target hJ
  let r := prescribedPowerRatio m G h target
  let c := fun x => positiveRoot m (r x)
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r := prescribedPowerRatio_smooth m G hG h hh target hJ
  have hrpos : ∀ x, 0 < r x := prescribedPowerRatio_pos m G h target
  have hcpos : ∀ x, 0 < c x := fun x => positiveRoot_pos m (r x)
  have hcpow : ∀ x, c x ^ m = r x := fun x => positiveRoot_pow m hm (r x) (hrpos x)
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c := by
    intro x
    apply Real.contDiff_exp.contDiffAt.comp_contMDiffAt
    exact ((Real.contDiffAt_log.mpr (hrpos x).ne').comp_contMDiffAt (hr x)).div_const _
  obtain ⟨h', hh', hi, _hu, _hlog, _hdd⟩ := smooth_scale (E := E) (V := V) h hh c hc hcpos
  have hpair (x : M) (v w : V x) :
      complexPair (h'.inner x) v w = (c x : ℂ) * complexPair (h.inner x) v w := by
    apply Complex.ext <;> simp [complexPair, hi]
  have hp (x : M) (v w : Fin m → V x) :
      powerPair target x (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
        ∏ i, complexPair (h'.inner x) (v i) (w i) := by
    rw [prescribedPowerRatio_pair m G h hh target hJ]
    simp only [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_pow, hcpow]
    rfl
  refine ⟨r, c, h', hr, hc, ?_, hh', hi, ?_,
    power_metric_law_of_pair m G hG h' hh' target hJ hp⟩
  · intro x
    exact ⟨hrpos x, hcpos x, rfl, hcpow x⟩
  · exact prescribedPowerRatio_pair m G h hh target hJ

end GeneralPowerAtlas
end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uE uM uV uW uA
section FactorAlgebra
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)] [∀ x, IsScalarTower ℝ ℂ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℝ ℂ A]
variable (m : ℕ) (φ : ∀ x, (PowerFiber (V := V) m x ⊗[ℂ] W x) ≃ₗ[ℂ] A x)
  (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
  (target : LineMetric (E := E) (V := A))

/-- The factor ratio uses the given factorization and the same selected target metric. -/
def factorRatio (x : M) : ℝ :=
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  let a := φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ⊗ₜ[ℂ] f.symm 1)
  target.inner x a a / (h.inner x (e.symm 1) (e.symm 1) ^ m * k.inner x (f.symm 1) (f.symm 1))

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)] in
/-- The preferred tensor frame remains nonzero through the actual bundle isomorphism. -/
theorem factorRatio_pos (x : M) : 0 < factorRatio m φ h k target x := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  have hn : PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ⊗ₜ[ℂ] f.symm 1 ≠ 0 := by
    intro he
    have hc := congrArg (binaryCoordinate (coordinate m e) f) he
    simp [binaryCoordinate_tmul] at hc
  exact div_pos (target.pos x _ ((φ x).map_ne_zero_iff.mpr hn))
    (mul_pos (pow_pos (h.pos x _ (by simp)) m) (k.pos x _ (by simp)))

/-- The actual factor pairing is the ratio times the original pure product pairing. -/
theorem factorRatio_pair (hh : IsHermitian h) (hk : IsHermitian k) (ht : IsHermitian target)
    (x : M) (v w : Fin m → V x) (b b' : W x) :
    complexPair (target.inner x)
      (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
      (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) =
      (factorRatio m φ h k target x : ℂ) *
        ((∏ i, complexPair (h.inner x) (v i) (w i)) * complexPair (k.inner x) b b') := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  let c := binaryCoordinate (coordinate m e) f
  let d := (φ x).symm.trans c
  have hframe : d.symm 1 =
      φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ⊗ₜ[ℂ] f.symm 1) := by
    apply d.injective
    rw [d.apply_symm_apply]
    change (1 : ℂ) = c ((φ x).symm (φ x _))
    rw [(φ x).symm_apply_apply]
    simp only [c, binaryCoordinate_tmul, coordinate_tprod, e.apply_symm_apply,
      f.apply_symm_apply, Finset.prod_const_one, one_mul]
  have hq : (h.inner x (e.symm 1) (e.symm 1) : ℂ) ≠ 0 := by
    exact_mod_cast (h.pos x _ (by simp)).ne'
  have hkq : (k.inner x (f.symm 1) (f.symm 1) : ℂ) ≠ 0 := by
    exact_mod_cast (k.pos x _ (by simp)).ne'
  rw [complexPair_coordinate target ht x d, hframe]
  simp only [d, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, c,
    binaryCoordinate_tmul, coordinate_tprod, complexPair_coordinate h hh x e,
    complexPair_coordinate k hk x f, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, star_mul, star_prod]
  change _ = ((target.inner x
    (φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ⊗ₜ[ℂ] f.symm 1))
    (φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => e.symm 1) ⊗ₜ[ℂ] f.symm 1)) /
    (h.inner x (e.symm 1) (e.symm 1) ^ m * k.inner x (f.symm 1) (f.symm 1)) : ℝ) : ℂ) * _
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

/-- Any two nonzero local frames compute exactly the same factor ratio. -/
theorem factorRatio_frame (hh : IsHermitian h) (hk : IsHermitian k) (ht : IsHermitian target)
    (x : M) (v : V x) (w : W x) (hv : v ≠ 0) (hw : w ≠ 0) :
    factorRatio m φ h k target x =
      target.inner x (φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => v) ⊗ₜ[ℂ] w))
        (φ x (PiTensorProduct.tprod ℂ (fun _ : Fin m => v) ⊗ₜ[ℂ] w)) /
        (h.inner x v v ^ m * k.inner x w w) := by
  have he := factorRatio_pair m φ h k target hh hk ht x (fun _ => v) (fun _ => v) w w
  simp only [complexPair_diagonal h hh, complexPair_diagonal k hk,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul] at he
  rw [eq_div_iff (mul_pos (pow_pos (h.pos x v hv) m) (k.pos x w hw)).ne']
  exact (congrArg Complex.re he).symm

end FactorAlgebra
end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uE uM uV uW
section LocalTensorSections
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W]

/-- The pinned tensor-section construction is local, so it applies to genuine local frames. -/
theorem contMDiffAt_tensor_section {s : ∀ x, V x} {t : ∀ x, W x} {x₀ : M}
    (hs : ContMDiffAt 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (s x)) x₀)
    (ht : ContMDiffAt 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
      (fun x => TotalSpace.mk' ℂ x (t x)) x₀) :
  letI : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  letI : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  letI (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  letI := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  letI := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  ContMDiffAt 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ ⊗[ℂ] ℂ)) ∞
    (fun x => TotalSpace.mk' (ℂ ⊗[ℂ] ℂ) x (s x ⊗ₜ[ℂ] t x)) x₀ := by
  let : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  let : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ V W x
  let := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  let := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  let := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := V) (E₂ := W)
  rw [contMDiffAt_section] at hs ht ⊢
  apply (hs.tmul ht).congr_of_eventuallyEq
  let e := trivializationAt ℂ V x₀
  let f := trivializationAt ℂ W x₀
  have he := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ V x₀)
  have hf := f.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ W x₀)
  filter_upwards [he, hf] with x hxe hxf
  simp only [Bundle.TensorProduct.tensorProduct_trivializationAt]
  change (Pretrivialization.tensorProduct ℂ e f ⟨x, s x ⊗ₜ[ℂ] t x⟩).2 =
    (e ⟨x, s x⟩).2 ⊗ₜ[ℂ] (f ⟨x, t x⟩).2
  simp only [Pretrivialization.tensorProduct_apply, TensorProduct.map_tmul]
  congr 1 <;> simp [Trivialization.continuousLinearMapAt,
    e.coe_linearMapAt_of_mem hxe, f.coe_linearMapAt_of_mem hxf]

end LocalTensorSections
end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uE uM uV uW uA
section FactorAdjustment
variable {E : Type uE} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)] [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)] [VectorBundle ℂ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- The same selected factor metric is realized by adjusting just the original V metric. -/
theorem factor_adjustment : FactorAdjustmentContract (E := E) (V := V) (W := W) (A := A) := by
  intro m hm G hG
  let (x : M) := G.fiberTop x
  let := G.totalTop
  let (x : M) := G.addTop x
  let (x : M) := G.complexScalar x
  let (x : M) := G.realScalar x
  let (x : M) := G.t2 x
  let := G.fiberBundle
  let := G.complexBundle
  let := G.realBundle
  let := G.complexSmooth
  let := G.realSmooth
  let : NormedAddCommGroup (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedAddCommGroupTensor ℂ ℂ ℂ
  let : NormedSpace ℂ (ℂ ⊗[ℂ] ℂ) :=
    DifferentialGeometry.Tensor.Product.instNormedSpaceTensor ℂ ℂ ℂ
  let (x : M) := Bundle.TensorProduct.tensorFiberTopology ℂ ℂ ℂ
    (PowerFiber (V := V) m) W x
  let := Bundle.TensorProduct.tensorTotalSpaceTop
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := PowerFiber (V := V) m) (E₂ := W)
  let := Bundle.TensorProduct.fiberBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := PowerFiber (V := V) m) (E₂ := W)
  let := Bundle.TensorProduct.vectorBundle
    (𝕜 := ℂ) (B := M) (F₁ := ℂ) (F₂ := ℂ) (E₁ := PowerFiber (V := V) m) (E₂ := W)
  intro φ hφ _hφinv h k target hh hk ht
  let ψ := fun x => (φ x).toLinearEquiv
  let r := factorRatio m ψ h k target
  have hrpos : ∀ x, 0 < r x := factorRatio_pos m ψ h k target
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ r := by
    intro x
    let e := trivializationAt ℂ V x
    let f := trivializationAt ℂ W x
    let b := Module.Basis.singleton (Fin 1) ℂ
    let s := e.localFrame b 0
    let t := f.localFrame b 0
    have he : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => s) e.baseSet := by
      apply (e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b).congr
      intro i y _
      exact congrArg (fun j => e.localFrame b j y) (Subsingleton.elim i 0)
    have hf : IsLocalFrameOn 𝓘(ℂ, E) ℂ ∞ (fun _ : Fin 1 => t) f.baseSet := by
      apply (f.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b).congr
      intro i y _
      exact congrArg (fun j => f.localFrame b j y) (Subsingleton.elim i 0)
    let U := e.baseSet ∩ f.baseSet
    have hU : IsOpen U := e.open_baseSet.inter f.open_baseSet
    have hx : x ∈ U := ⟨mem_baseSet_trivializationAt ℂ V x,
      mem_baseSet_trivializationAt ℂ W x⟩
    let a := fun y => φ y (powerSection m s y ⊗ₜ[ℂ] t y)
    have ha : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, ℂ)) ∞
        (fun y => TotalSpace.mk' ℂ y (a y)) U := by
      intro y hy
      have hs := powerSection_contMDiffAt_atlas m G hG s y
        ((he.contMDiffOn 0).contMDiffAt (e.open_baseSet.mem_nhds hy.1))
      have hts := (hf.contMDiffOn 0).contMDiffAt (f.open_baseSet.mem_nhds hy.2)
      exact (hφ.contMDiffAt.comp y (contMDiffAt_tensor_section hs hts)).contMDiffWithinAt
    have har := contMDiffOn_section_real ha
    have hn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => target.inner y (a y) (a y)) U := by
      intro y hy
      have hp := (target.contMDiff y).contMDiffWithinAt.clm_bundle_apply₂
        (F₁ := ℂ) (F₂ := ℂ) (har y hy) (har y hy)
      rw [contMDiffWithinAt_totalSpace] at hp
      exact hp.2
    have hd := ((contMDiffOn_frame_norm h he).pow m).mono
      (show U ⊆ e.baseSet from inter_subset_left)
    have hkf := (contMDiffOn_frame_norm k hf).mono (show U ⊆ f.baseSet from inter_subset_right)
    have hq := hn.div₀ (hd.mul hkf) (fun y hy =>
      (mul_pos (pow_pos (h.pos y _ (frame_ne_zero he hy.1)) m)
        (k.pos y _ (frame_ne_zero hf hy.2))).ne')
    apply (hq.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact factorRatio_frame m ψ h k target hh hk ht y (s y) (t y)
      (frame_ne_zero he hy.1) (frame_ne_zero hf hy.2)
  let c := fun x => positiveRoot m (r x)
  have hcpos : ∀ x, 0 < c x := fun x => positiveRoot_pos m (r x)
  have hcpow : ∀ x, c x ^ m = r x := fun x => positiveRoot_pow m hm (r x) (hrpos x)
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c := by
    intro x
    apply Real.contDiff_exp.contDiffAt.comp_contMDiffAt
    exact ((Real.contDiffAt_log.mpr (hrpos x).ne').comp_contMDiffAt (hr x)).div_const _
  obtain ⟨h', hh', hi, _hu, _hlog, _hdd⟩ := smooth_scale (E := E) (V := V) h hh c hc hcpos
  have hpair (x : M) (v w : V x) :
      complexPair (h'.inner x) v w = (c x : ℂ) * complexPair (h.inner x) v w := by
    apply Complex.ext <;> simp [complexPair, hi]
  have hp (x : M) (v w : Fin m → V x) (b b' : W x) :
      complexPair (target.inner x) (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
        (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) =
        (∏ i, complexPair (h'.inner x) (v i) (w i)) * complexPair (k.inner x) b b' := by
    have he := factorRatio_pair m ψ h k target hh hk ht x v w b b'
    change complexPair (target.inner x) (φ x (PiTensorProduct.tprod ℂ v ⊗ₜ[ℂ] b))
      (φ x (PiTensorProduct.tprod ℂ w ⊗ₜ[ℂ] b')) = _ at he
    rw [he]
    simp only [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_pow, hcpow]
    change (r x : ℂ) * (_ * _) = (r x : ℂ) * _ * _
    ring
  refine ⟨r, c, h', hr, hc, fun x => ⟨hrpos x, hcpos x, rfl, hcpow x⟩,
    hh', hi, hp, ?_⟩
  intro σ τ
  let s : HolSection (E := E) (V := A) :=
    ⟨fun x => φ x (powerSection m σ x ⊗ₜ[ℂ] τ x), fun x =>
      hφ.contMDiffAt.comp x (contMDiffAt_tensor_section
        (powerSection_contMDiffAt_atlas m G hG σ x (σ.contMDiff x)) (τ.contMDiff x))⟩
  have hn (x : M) : normSquare target s x = normSquare h' σ x ^ m * normSquare k τ x := by
    have he := hp x (fun _ => σ x) (fun _ => σ x) (τ x) (τ x)
    simp only [complexPair_diagonal h' hh', complexPair_diagonal k hk,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul] at he
    exact congrArg Complex.re he
  refine ⟨s, fun _ => rfl, hn, ?_, ?_, ?_⟩
  · ext x
    change φ x (powerSection m σ x ⊗ₜ[ℂ] τ x) = 0 ↔ σ x = 0 ∨ τ x = 0
    rw [(φ x).map_eq_zero_iff, binary_zero_iff]
    have hz := Set.ext_iff.mp (powerSection_zeroSet m σ) x
    simpa only [ite_eq_right (Nat.ne_of_gt hm), mem_ofPred_eq] using or_congr hz Iff.rfl
  · intro x hσ hτ
    change 1 - Real.log (normSquare target s x) = _
    rw [hn]
    change 1 - Real.log (h'.inner x (σ x) (σ x) ^ m * k.inner x (τ x) (τ x)) = _
    rw [Real.log_mul (pow_pos (h'.pos x _ hσ) m).ne' (k.pos x _ hτ).ne', Real.log_pow]
    change 1 - ((m : ℝ) * Real.log (normSquare h' σ x) + Real.log (normSquare k τ x)) =
      (m : ℝ) * (1 - Real.log (normSquare h' σ x)) +
        (1 - Real.log (normSquare k τ x)) - (m : ℝ)
    ring
  · intro n U hU a ha he z hz
    have h₁ : ContDiffOn ℝ ∞ (fun y => frameWeight h' σ (a y)) U :=
      (((contMDiff_normSquare h' σ).comp_contMDiffOn ha).contDiffOn.log
        (fun y hy => (h'.pos (a y) _ (he y hy).1).ne')).neg
    have h₂ : ContDiffOn ℝ ∞ (fun y => frameWeight k τ (a y)) U :=
      (((contMDiff_normSquare k τ).comp_contMDiffOn ha).contDiffOn.log
        (fun y hy => (k.pos (a y) _ (he y hy).2).ne')).neg
    have heq : (fun y => frameWeight target s (a y)) =ᶠ[𝓝 z]
        (m : ℝ) • (fun y => frameWeight h' σ (a y)) + (fun y => frameWeight k τ (a y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      change -Real.log (normSquare target s (a y)) = _
      rw [hn]
      change -Real.log (h'.inner (a y) (σ (a y)) (σ (a y)) ^ m *
        k.inner (a y) (τ (a y)) (τ (a y))) = _
      rw [Real.log_mul (pow_pos (h'.pos (a y) _ (he y hy).1) m).ne'
        (k.pos (a y) _ (he y hy).2).ne', Real.log_pow]
      change -((m : ℝ) * Real.log (normSquare h' σ (a y)) + Real.log (normSquare k τ (a y))) =
        (m : ℝ) * -Real.log (normSquare h' σ (a y)) + -Real.log (normSquare k τ (a y))
      ring
    apply (ddC_congr heq).trans
    have hsum := ddC_add hU (h₁.const_smul (m : ℝ)) h₂ hz
    change ddC ((m : ℝ) • (fun y => frameWeight h' σ (a y)) +
      (fun y => frameWeight k τ (a y))) z =
      ddC ((m : ℝ) • (fun y => frameWeight h' σ (a y))) z +
      ddC (fun y => frameWeight k τ (a y)) z at hsum
    rw [ddC_smul] at hsum
    exact hsum

end FactorAdjustment
end GlobalHermitianTensorMetric

namespace GlobalHermitianTensorMetric
universe uE uM uV uW uA

/-- All six original geometric producers, with independent model, base and fibre universes. -/
theorem geometric_family : WholeGeometricFamily.{uE, uM, uV, uW, uA} := by
  unfold WholeGeometricFamily
  intros
  exact ⟨binary_metric, smooth_scale, metric_ratio, power_system,
    prescribed_power_root, factor_adjustment⟩

section TrivialMetrics
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]

/-- The actual flat metric on the original trivial complex line. -/
def flatLineMetric : LineMetric (E := E) (V := Bundle.Trivial M ℂ) where
  inner := fun _ => innerSL ℝ
  symm := fun _ v w => (real_inner_comm v w).symm
  pos := fun _ v hv => real_inner_self_pos.mpr hv
  isVonNBounded := fun _ => by
    change Bornology.IsVonNBounded ℝ {v : ℂ | inner ℝ v v < 1}
    simpa only [one_smul, coordinateBilinear_apply, ContinuousLinearEquiv.refl_apply] using
      coordinateBilinear_bounded (ContinuousLinearEquiv.refl ℝ ℂ) 1 zero_lt_one
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const (c := innerSL ℝ) using 1
    ext y v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- The flat metric is Hermitian with the original complex scalar structure. -/
theorem flatLineMetric_hermitian : IsHermitian (flatLineMetric (E := E) (M := M)) := by
  intro x v w
  change inner ℝ (Complex.I * v) (Complex.I * w) = inner ℝ v w
  rw [complex_inner_mul]
  simp

/-- A real smooth weight gives the actual smooth positive metric exp(-ψ) times the flat metric. -/
def expWeightedLineMetric (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) :
    LineMetric (E := E) (V := Bundle.Trivial M ℂ) :=
  smoothScaledLineMetric (fun x => Real.exp (-ψ x)) (fun _ => Real.exp_pos _)
    (fun x => Real.contDiff_exp.contDiffAt.comp_contMDiffAt ((hψ x).neg)) flatLineMetric

/-- Exact metric coefficients in the original trivialization. -/
theorem expWeightedLineMetric_inner (ψ : M → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) (x : M) (v w : ℂ) :
    (expWeightedLineMetric ψ hψ).inner x v w = Real.exp (-ψ x) * (star v * w).re := by
  change Real.exp (-ψ x) * inner ℝ v w = _
  rw [model_real_inner]

/-- Smooth exponential weights preserve the native Hermitian condition. -/
theorem expWeightedLineMetric_hermitian (ψ : M → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) : IsHermitian (expWeightedLineMetric ψ hψ) := by
  intro x v w
  change Real.exp (-ψ x) * (flatLineMetric (E := E)).inner x (Complex.I • v) (Complex.I • w) = _
  rw [flatLineMetric_hermitian]
  rfl

end TrivialMetrics
end GlobalHermitianTensorMetric
